import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s36982 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116991672963498036) (lf 936849888703545382) (lf 57349)) (node (lf 10805821584) (lf 1026922976333267002) (lf 10805821584) (lf 10805821584)) (node (lf 48933703852041) (lf 7305577260705321746440) (lf 48933703852041) (lf 48933703852041)) (node (lf 58830449360938) (lf 7453250299084138692628) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1400971) (lf 1026940571136852058) (lf 891809490222497840) (lf 1400971)) (node (lf 24741897609229) (lf 139646433148992) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 8781397851398063046664) (lf 14027448519) (lf 14027448519)) (node (lf 64877763379250) (lf 7453250300183650320406) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 14027071633) (lf 954848888681562140) (lf 8191246189211708604484) (lf 14027071633)) (node (lf 4228177943) (lf 13690912844) (lf 4228177943) (lf 4228177943)) (node (lf 47834326425623) (lf 7305577262904345001996) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260685) (lf 7453340374375221149722) (lf 3260685) (lf 3260685))) (node (node (lf 85232590957989897410068490) (lf 139649520484396) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042086981) (lf 125358956118106) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023779) (lf 7231979437793722482700) (lf 15504023779) (lf 15504023779)) (node (lf 3277151) (lf 8781541979780278698016) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1204359) (lf 119856096297024) (lf 7674755353052736733222) (lf 1204359)) (node (lf 29140078338053) (lf 9150503897146556252218) (lf 29140078338053) (lf 29140078338053)) (node (lf 972891882211819656) (lf 7453160220494521352200) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 62129856897071) (lf 7969876226739257507860) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7526974222789667537028) (lf 16107044875) (lf 999903583229689918) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 1144040757645852736) (lf 4228243495) (lf 4228243495)) (node (lf 12396716465226405969936) (lf 882806691161735176) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7986798679) (lf 7453340372176197894166) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 126454307012636) (lf 8191291226307494019142) (lf 14161240211)) (node (lf 102816351084699) (lf 8855473095452583051340) (lf 102816351084699) (lf 102816351084699)) (node (lf 136903762026697) (lf 5903651734897633214476) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211553) (lf 87967909838880) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236557) (lf 1026919677798383668) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907571875973) (lf 136354743648356) (lf 125907571875973) (lf 125907571875973)) (node (lf 55531914428452) (lf 8191327223218675843084) (lf 55531914428452) (lf 55531914428452)) (node (lf 774704907143184412) (lf 909818389160312868) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 2483134469) (lf 1035937874518523976) (lf 936849888971980842) (lf 2483134469)) (node (lf 101166882275464) (lf 9371972912422530613306) (lf 101166882275464) (lf 101166882275464)) (node (lf 8634058123378647646346) (lf 7674539163777948139528) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140203773485287) (lf 972858890352525332) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1302673) (lf 1144042957541720170) (lf 1071971072872398928) (lf 1302673)) (node (lf 62126769446929) (lf 9371900862525073948744) (lf 62126769446929) (lf 62126769446929)) (node (lf 6107603027) (lf 7453367386077380771848) (lf 6107603027) (lf 6107603027)) (node (lf 136905708208312) (lf 8191264178321450680342) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 810733704834072708) (lf 98967589650476) (lf 8781650096957661364312) (lf 810733704834072708)) (node (lf 139650796044462) (lf 8486529211176512684116) (lf 139650796044462) (lf 139650796044462)) (node (lf 122610245066955) (lf 7231844329804901122060) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260715) (lf 7231916398394055458848) (lf 3260715) (lf 3260715))) (node (node (lf 2214846491) (lf 8486457135990288580660) (lf 2214846491) (lf 2214846491)) (node (lf 98530627489893313900199942) (lf 9150666049822886068324) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526599) (lf 693635708891643924) (lf 131407143526599) (lf 131407143526599)) (node (lf 1080949681804935196) (lf 114361557975076) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 1237127) (lf 14228217940) (lf 972870984980430890) (lf 1237127)) (node (lf 102816082665643) (lf 954875276826345536) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724033677) (lf 765686706262540296) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129454063665) (lf 765694402843934742) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473613) (lf 9150422815860589019164) (lf 7674755366246876266558) (lf 3288473613)) (node (lf 483379) (lf 139651399532616) (lf 483379) (lf 483379)) (node (lf 46734747664404) (lf 7969930263337716285448) (lf 46734747664404) (lf 46734747664404)) (node (lf 3162371) (lf 7453205266386399789082) (lf 3162371) (lf 3162371))) (node (node (lf 1543675913) (lf 9371846803936382615596) (lf 1543675913) (lf 1543675913)) (node (lf 13356277955) (lf 15301640278) (lf 13356277955) (lf 13356277955)) (node (lf 105785658223678075989245982) (lf 7010528436916257636364) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211591) (lf 7453340377673756033056) (lf 3211591) (lf 3211591))) (node (node (lf 14966579355) (lf 136351522422836) (lf 14966579355) (lf 14966579355)) (node (lf 48933166964805) (lf 6272523563778688778248) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642343) (lf 7231844334202947633172) (lf 66528037642343) (lf 66528037642343)) (node (lf 900818886352863239) (lf 108858631045156) (lf 900818886352863239) (lf 900818886352863239))))) (node (node (node (node (lf 548869) (lf 981886982677020730) (lf 1071957877524906022) (lf 548869)) (node (lf 2885984291) (lf 1144016568389730362) (lf 2885984291) (lf 2885984291)) (node (lf 119310502125765) (lf 8191020976244990836744) (lf 119310502125765) (lf 119310502125765)) (node (lf 129207851638955) (lf 7674638249566820237332) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 42333143965709) (lf 1117012563684425818) (lf 8781560002974881234992) (lf 42333143965709)) (node (lf 96768634470540) (lf 15301640256) (lf 96768634470540) (lf 96768634470540)) (node (lf 14966972619) (lf 7305676339897124077576) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 7969786155846221561878) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 8634031075386093895708) (lf 7969930296323065118788) (lf 1812111379)) (node (lf 64875347099670) (lf 1144026463994560588) (lf 64875347099670) (lf 64875347099670)) (node (lf 4353827965996922093590) (lf 8191020978444014092300) (lf 4353827965996922093590) (lf 4353827965996922093590)) (node (lf 3211535) (lf 882790196339834906) (lf 3211535) (lf 3211535))) (node (node (lf 120409073885339) (lf 9150620983040286703660) (lf 120409073885339) (lf 120409073885339)) (node (lf 97926681115941660810297348) (lf 136354072559706) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772475619) (lf 8191210129628363997196) (lf 15772475619) (lf 15772475619)) (node (lf 3211625) (lf 909815092638990368) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1335435) (lf 126453166161984) (lf 8781559997477323096102) (lf 1335435)) (node (lf 10773348923200854310916) (lf 9150539925943575281722) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99739700883462732043010058) (lf 675614717875765256) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110621361578709332567638062) (lf 7969885233938512265236) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 253969) (lf 16643981323) (lf 936856486981271620) (lf 253969)) (node (lf 11879702695) (lf 1144050653250650176) (lf 11879702695) (lf 11879702695)) (node (lf 132505178579145) (lf 972878683709308936) (lf 132505178579145) (lf 132505178579145)) (node (lf 16712130791) (lf 7305793441184017317910) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801122323) (lf 139648446742556) (lf 8781623065464292442182) (lf 46732801122323)) (node (lf 102816283967642) (lf 9372062994310682837068) (lf 102816283967642) (lf 102816283967642)) (node (lf 136354006204616) (lf 7010456379322219577356) (lf 136354006204616) (lf 136354006204616)) (node (lf 3195173) (lf 7305658338692754096160) (lf 3195173) (lf 3195173))) (node (node (lf 15944663597068) (lf 1144013269854847028) (lf 15944663597068) (lf 15944663597068)) (node (lf 125908377182341) (lf 139653412798566) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369781444) (lf 675621310382129172) (lf 15369781444) (lf 15369781444)) (node (lf 900805696709787676) (lf 909820588183601188) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 4630814725) (lf 981896878281670732) (lf 7453340383171314171946) (lf 4630814725)) (node (lf 101166882275464) (lf 9150639005135377612858) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535388921869) (lf 6272613635771236352008) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773485231) (lf 7010456384819777716246) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1433739) (lf 8855211860285916020764) (lf 7453367415764194721854) (lf 1433739)) (node (lf 11879702701) (lf 1053952271081717832) (lf 11879702701) (lf 11879702701)) (node (lf 6107586579) (lf 882780300735184904) (lf 6107586579) (lf 6107586579)) (node (lf 69826908110942) (lf 936831192845123606) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 7822230220957683957892) (lf 9371783753541599313964) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1144019321196232862) (lf 8634112170965712289876) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1794261) (lf 7969714092754625363980) (lf 1794261) (lf 1794261)) (node (lf 3211569) (lf 7969786161343779700768) (lf 3211569) (lf 3211569))) (node (node (lf 2080595991) (lf 12080300084) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 9150666050922397696102) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941351) (lf 7010456383720266088468) (lf 135805726941351) (lf 135805726941351)) (node (lf 94567328825388) (lf 909831583300042788) (lf 94567328825388) (lf 94567328825388)))) (node (node (node (lf 1140924421) (lf 1080980468130512980) (lf 1071957878195994672) (lf 1140924421)) (node (lf 129205167038635) (lf 116554004594752) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695823) (lf 909801896485879816) (lf 1695823) (lf 1695823)) (node (lf 132507191877809) (lf 972859988789985302) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5435957257) (lf 10469507100) (lf 7969930293024530235454) (lf 5435957257)) (node (lf 12550824099) (lf 9371972920119112007752) (lf 12550824099) (lf 12550824099)) (node (lf 14295916693) (lf 972852293282758664) (lf 14295916693) (lf 14295916693)) (node (lf 3252619) (lf 891797393312612378) (lf 3252619) (lf 3252619))) (node (node (lf 5972877321) (lf 116559775957036) (lf 5972877321) (lf 5972877321)) (node (lf 13624729795) (lf 16643981398) (lf 13624729795) (lf 13624729795)) (node (lf 122610177917086) (lf 765688909446594572) (lf 122610177917086) (lf 122610177917086)) (node (lf 3162443) (lf 855771897110446112) (lf 3162443) (lf 3162443))) (node (node (lf 8191210140627843104918) (lf 9150611980239078457396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729796874311) (lf 7305541231908302716936) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454227529) (lf 7969714097152671875092) (lf 62129454227529) (lf 62129454227529)) (node (lf 954862086377865268) (lf 999917870841004068) (lf 954862086377865268) (lf 954862086377865268))))) (node (node (node (node (lf 548899) (lf 1053944576715079738) (lf 8191210143922015158310) (lf 548899)) (node (lf 11476983971) (lf 8043681238323460374586) (lf 11476983971) (lf 11476983971)) (node (lf 119310502125705) (lf 675614713312362504) (lf 119310502125705) (lf 119310502125705)) (node (lf 129207784521898) (lf 936849887495585812) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 81000833945388945089052676) (lf 15301959780) (lf 8191327243009885143088) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 16643981376) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 8781415865796572561416) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 882806692101259286) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 10469687324) (lf 972885278631592004) (lf 10134659219)) (node (lf 34638576050203) (lf 126457528238156) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973401685) (lf 675616912335618060) (lf 5973401685) (lf 5973401685)) (node (lf 3326223) (lf 936833391868379162) (lf 3326223) (lf 3326223))) (node (node (lf 120409073868947) (lf 9372062976718496792620) (lf 120409073868947) (lf 120409073868947)) (node (lf 125907571876035) (lf 8855473103149164445786) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772442787) (lf 7674728317161321299980) (lf 15772442787) (lf 15772442787)) (node (lf 3162479) (lf 8781587015776552484896) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1597603) (lf 139647305891904) (lf 999890383721447462) (lf 1597603)) (node (lf 11745419427) (lf 1116994970223034426) (lf 11745419427) (lf 11745419427)) (node (lf 129206509478091) (lf 6125012661583527231496) (lf 129206509478091) (lf 129206509478091)) (node (lf 140203907735787) (lf 7969903248337021779988) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 647179) (lf 1117018061242564708) (lf 108864000032838) (lf 647179)) (node (lf 12819226795) (lf 9150503904843137646664) (lf 12819226795) (lf 12819226795)) (node (lf 1080978823360118984) (lf 7305766411889671651336) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 66528373178456) (lf 7453376400973216923670) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 46732801187861) (lf 9371972895929856196636) (lf 8191291228506517274698) (lf 46732801187861)) (node (lf 35738356244511) (lf 119860995244116) (lf 35738356244511) (lf 35738356244511)) (node (lf 52232909840411) (lf 7674539165976971395084) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162407) (lf 747685506053357600) (lf 3162407) (lf 3162407))) (node (node (lf 86322065875085) (lf 8486403092794760036404) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670170696942895236) (lf 139654083887216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029942616135) (lf 7231799298206673846292) (lf 61029942616135) (lf 61029942616135)) (node (lf 981870490002604060) (lf 855780690384781348) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 10000375941) (lf 1053954472319729740) (lf 8781505956480817807402) (lf 10000375941)) (node (lf 32438613270563) (lf 954873077803057216) (lf 32438613270563) (lf 32438613270563)) (node (lf 42336164282380) (lf 7231844327605877866504) (lf 42336164282380) (lf 42336164282380)) (node (lf 8855513644349823500462) (lf 7010483406417541988374) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1695879) (lf 8486313007608072929308) (lf 882809987549134910) (lf 1695879)) (node (lf 16174686381) (lf 119860189937736) (lf 16174686381) (lf 16174686381)) (node (lf 14698569923) (lf 8191246156226359771144) (lf 14698569923) (lf 14698569923)) (node (lf 140204310388927) (lf 999881587628425238) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 253975) (lf 1026915279751872556) (lf 253975) (lf 253975)) (node (lf 4362584096) (lf 8855491114249139077204) (lf 4362584096) (lf 4362584096)) (node (lf 1745053) (lf 855760899175383052) (lf 1745053) (lf 1745053)) (node (lf 3211583) (lf 855785095008075808) (lf 3211583) (lf 3211583))) (node (node (lf 6375596055) (lf 1116991671688151092) (lf 6375596055) (lf 6375596055)) (node (lf 127007486173379) (lf 9372063010803357253738) (lf 127007486173379) (lf 127007486173379)) (node (lf 1108016365720846502) (lf 7674539170375017906196) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1035922481624170540) (lf 104460584468516) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 900799099506311300) (lf 1138774) (lf 7305793455477668479024) (lf 900799099506311300)) (node (lf 6862972516324592599178) (lf 1080980466318344256) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449747535) (lf 6494001586253917896712) (lf 7449747535) (lf 7449747535)) (node (lf 132507124760752) (lf 7231871356900223533078) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 9731940489) (lf 109961632350236) (lf 8191327250706466537534) (lf 9731940489)) (node (lf 3557179428) (lf 9371981927318366765128) (lf 3557179428) (lf 3557179428)) (node (lf 119311307415701) (lf 5903624713299868942348) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178761) (lf 7453232287984164061210) (lf 3178761) (lf 3178761))) (node (node (lf 5972959241) (lf 1080958476085805100) (lf 5972959241) (lf 5972959241)) (node (lf 15235375299) (lf 1144039658134208598) (lf 15235375299) (lf 15235375299)) (node (lf 1144036915530023070) (lf 7453277316283856453644) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3342667) (lf 7969876233336327274528) (lf 3342667) (lf 3342667))) (node (node (lf 4362346525) (lf 9371981916323250487348) (lf 4362346525) (lf 4362346525)) (node (lf 57729259986953) (lf 8190984947447971807240) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960349040712) (lf 792714901499183124) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 12080021515) (lf 7010528451209908797478) (lf 12080021515) (lf 12080021515))))) (node (node (node (node (lf 1204357) (lf 1116994971498381370) (lf 7453376409769309945894) (lf 1204357)) (node (lf 15235113123) (lf 9150485882748046737466) (lf 15235113123) (lf 15235113123)) (node (lf 119311039013001) (lf 828744803935240200) (lf 119311039013001) (lf 119311039013001)) (node (lf 69826572574827) (lf 7969849205141493235732) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112711552868493) (lf 15436177510) (lf 891817192172601406) (lf 112711552868493)) (node (lf 7449485359) (lf 1117018059967332416) (lf 7449485359) (lf 7449485359)) (node (lf 62127843418185) (lf 7453277314084833198088) (lf 62127843418185) (lf 62127843418185)) (node (lf 991351) (lf 972878684648833046) (lf 991351) (lf 991351))) (node (node (lf 10403111059) (lf 1116978477548617756) (lf 8191264204709729747014) (lf 10403111059)) (node (lf 32438948806682) (lf 8486529206778466173004) (lf 32438948806682) (lf 32438948806682)) (node (lf 66526426865737) (lf 7453160222693544607756) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277083) (lf 891800691847495712) (lf 3277083) (lf 3277083))) (node (node (lf 8043618171440365453450) (lf 9150422829054728552500) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125907840344261) (lf 9372063002007264231514) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731139264549) (lf 891789699013197836) (lf 57731139264549) (lf 57731139264549)) (node (lf 3342703) (lf 8781650066171335786528) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1409359877) (lf 13422878792) (lf 7453277332776530870314) (lf 1409359877)) (node (lf 12416589991) (lf 139650460008506) (lf 12416589991) (lf 12416589991)) (node (lf 129207314768067) (lf 7010456377123196321800) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192058063) (lf 7969930269934786052116) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 647215) (lf 1117019160754192486) (lf 111063023288394) (lf 647215)) (node (lf 16040583343) (lf 8412670170690432434248) (lf 16040583343) (lf 16040583343)) (node (lf 1080978823360086160) (lf 8191210127429340741640) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 136905775325369) (lf 891795196571336726) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 117110136283283) (lf 9150666010240467468316) (lf 972891875701358672) (lf 117110136283283)) (node (lf 96114251527134608856825886) (lf 128657088397396) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 50033282596890) (lf 6125039685380314759180) (lf 50033282596890) (lf 50033282596890)) (node (lf 3326247) (lf 7453250305681208459296) (lf 3326247) (lf 3326247))) (node (node (lf 10805813389) (lf 112162266251316) (lf 10805813389) (lf 10805813389)) (node (lf 43435608825923) (lf 9150621013826612281444) (lf 43435608825923) (lf 43435608825923)) (node (lf 57731273252903) (lf 7969669061156398088212) (lf 57731273252903) (lf 57731273252903)) (node (lf 1026906486276390940) (lf 96764002959396) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 188423) (lf 116557561380948) (lf 7969903260431649685546) (lf 188423)) (node (lf 90067113590792198824411146) (lf 1053952271081603136) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 7969714090555602108424) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 7674566193072293806102) (lf 1974385) (lf 1974385))) (node (node (lf 7600842271574581133446) (lf 7379535384781250838556) (lf 7969885257028256448574) (lf 7600842271574581133446)) (node (lf 1466419) (lf 126457259802696) (lf 1466419) (lf 1466419)) (node (lf 48933972369429) (lf 7969903241739952013320) (lf 48933972369429) (lf 48933972369429)) (node (lf 140204243271870) (lf 828750302701420570) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 86871553228934) (lf 1144008871808335916) (lf 86871553228934) (lf 86871553228934)) (node (lf 5033730115) (lf 9372026969911710318676) (lf 5033730115) (lf 5033730115)) (node (lf 69825364451415) (lf 76972793561100) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195205) (lf 936849888300892192) (lf 3195205) (lf 3195205))) (node (node (lf 12819112095) (lf 125356405981236) (lf 12819112095) (lf 12819112095)) (node (lf 1035941177416278150) (lf 5682227753418909384712) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9076870067985174806694) (lf 6125039689778361270292) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1080958477897957420) (lf 107759119400996) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 352267) (lf 136348770959446) (lf 7453376415266868084784) (lf 352267)) (node (lf 8633913991695749628042) (lf 704576) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6375989319) (lf 7305658325498614562824) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 8191102048734865047574) (lf 974899) (lf 974899))) (node (node (lf 10805715081) (lf 9150485866255372320796) (lf 8781650082664010203198) (lf 10805715081)) (node (lf 101167217918100) (lf 9372062992111659581512) (lf 101167217918100) (lf 101167217918100)) (node (lf 65427317923927) (lf 6493920523659648335884) (lf 65427317923927) (lf 65427317923927)) (node (lf 3326217) (lf 7453277323980437848090) (lf 3326217) (lf 3326217))) (node (node (lf 50031738740763) (lf 125355869110316) (lf 50031738740763) (lf 50031738740763)) (node (lf 55530505150531) (lf 1117021358502264918) (lf 55530505150531) (lf 55530505150531)) (node (lf 6778806339) (lf 909828289194442764) (lf 6778806339) (lf 6778806339)) (node (lf 3342673) (lf 7674737335355692335136) (lf 3342673) (lf 3342673))) (node (node (lf 88521290514576) (lf 900822184887844922) (lf 88521290514576) (lf 88521290514576)) (node (lf 57730333745221) (lf 6124985639985762959368) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925227) (lf 828753600833699860) (lf 1925227) (lf 1925227)) (node (lf 1053941278180196404) (lf 855785095410728998) (lf 1053941278180196404) (lf 1053941278180196404)))))) (node (node (node (node (node (lf 90117) (lf 102263910039610) (lf 972878685722574886) (lf 90117)) (node (lf 10805805200) (lf 1035930175722225722) (lf 10805805200) (lf 10805805200)) (node (lf 57729796874249) (lf 7453151213295266594824) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407411962059) (lf 7674611227969055965204) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1663115) (lf 1035947770391609434) (lf 7674755358550294872112) (lf 1663115)) (node (lf 26941055082509) (lf 14630469696) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 6494019600652427411464) (lf 14966989007) (lf 14966989007)) (node (lf 2023651) (lf 7010555464011580047382) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 8043735265026314502172) (lf 891820485338775620) (lf 14027202705)) (node (lf 34088216215574) (lf 1035940071327055948) (lf 34088216215574) (lf 34088216215574)) (node (lf 52232641372183) (lf 7453151215494289850380) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293453) (lf 8191210137324945391642) (lf 3293453) (lf 3293453))) (node (node (lf 102815008792731) (lf 8486529189186280128556) (lf 102815008792731) (lf 102815008792731)) (node (lf 46734412128261) (lf 126458467762266) (lf 46734412128261) (lf 46734412128261)) (node (lf 15772459235) (lf 7305766414088694906892) (lf 15772459235) (lf 15772459235)) (node (lf 3318163) (lf 7674755349754201849888) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335431) (lf 1105984) (lf 7969903258232626429990) (lf 1335431)) (node (lf 55528894341157) (lf 954865381355978810) (lf 55528894341157) (lf 55528894341157)) (node (lf 972891882211803272) (lf 7674521149379438624776) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 69826572574799) (lf 882786897804951572) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7527046280383705464964) (lf 16107266160) (lf 104465953521726) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 1117021358502264896) (lf 7449468967) (lf 7449468967)) (node (lf 114912858317001) (lf 891813890416492552) (lf 114912858317001) (lf 114912858317001)) (node (lf 974951) (lf 7969849206241004863510) (lf 974951) (lf 974951))) (node (node (lf 7748434236364146507923) (lf 128653330300956) (lf 936857581124190278) (lf 7748434236364146507923)) (node (lf 104466155454634) (lf 9150621000632472748108) (lf 104466155454634) (lf 104466155454634)) (node (lf 136354006204616) (lf 693631310845132812) (lf 136354006204616) (lf 136354006204616)) (node (lf 3277089) (lf 6272640670563140157472) (lf 3277089) (lf 3277089))) (node (node (lf 15944730714125) (lf 1035926877187342388) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377247941) (lf 139653278580836) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369781444) (lf 972854492306014220) (lf 15369781444) (lf 15369781444)) (node (lf 810733704162213916) (lf 101166478606372) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 4630618117) (lf 1080973871060746312) (lf 1071957877793341482) (lf 4630618117)) (node (lf 12349472934) (lf 8855473085556978401338) (lf 12349472934) (lf 12349472934)) (node (lf 8634058124478159274122) (lf 8191047997842755108872) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411994831) (lf 999880488116797460) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1433745) (lf 1117024658312331376) (lf 999917876880851032) (lf 1433745)) (node (lf 11215908654132681342992) (lf 13422477384) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5704933395) (lf 7674728314962298044424) (lf 5704933395) (lf 5704933395)) (node (lf 16711876792) (lf 909809595080851478) (lf 16711876792) (lf 16711876792))) (node (node (lf 954848892909928580) (lf 9150395803058917769260) (lf 1071975465952804952) (lf 954848892909928580)) (node (lf 139650796044446) (lf 8634103163766457532500) (lf 139650796044446) (lf 139650796044446)) (node (lf 122610245066907) (lf 7305631306099873546252) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309867) (lf 7305703374689027883040) (lf 3309867) (lf 3309867))) (node (node (lf 2214846487) (lf 8634031088580233429044) (lf 2214846487) (lf 2214846487)) (node (lf 98531217785703672605851654) (lf 9372026978707803340900) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526567) (lf 6125012668180596998164) (lf 131407143526567) (lf 131407143526567)) (node (lf 1116978478823964700) (lf 122058139484196) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 1368199) (lf 1026937272601968724) (lf 855785096081817648) (lf 1368199)) (node (lf 129204361732267) (lf 112155958018112) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027432077) (lf 792708304429416456) (lf 14027432077) (lf 14027432077)) (node (lf 62129789796432) (lf 792716001010810902) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 5435957261) (lf 9371783744745506291740) (lf 7969903271426765963326) (lf 5435957261)) (node (lf 12550840499) (lf 8486529204579442917448) (lf 12550840499) (lf 12550840499)) (node (lf 48384216432660) (lf 8191291192222633558024) (lf 48384216432660) (lf 48384216432660)) (node (lf 3187075) (lf 7674566195271317061658) (lf 3187075) (lf 3187075))) (node (node (lf 5972877333) (lf 112161729380396) (lf 5972877333) (lf 5972877333)) (node (lf 13624713411) (lf 15435874390) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612367) (lf 7305676342096147333132) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227975) (lf 7674701306558673305632) (lf 3227975) (lf 3227975))) (node (node (lf 12819095703) (lf 139650057355316) (lf 12819095703) (lf 12819095703)) (node (lf 57729259987013) (lf 6493884492663606050824) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454243913) (lf 7305631310497920057364) (lf 62129454243913) (lf 62129454243913)) (node (lf 900818886352863243) (lf 936859778536783908) (lf 900818886352863243) (lf 900818886352863243))))) (node (node (node (node (lf 286731) (lf 12483387450) (lf 7305766428382346068006) (lf 286731)) (node (lf 3422855203) (lf 7527172404258653405242) (lf 3422855203) (lf 3422855203)) (node (lf 110514274869385) (lf 666607518621007880) (lf 110514274869385) (lf 110514274869385)) (node (lf 130857656139978) (lf 882806691967041556) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 42333143932933) (lf 15301640199) (lf 7969930285327948841008) (lf 42333143932933)) (node (lf 96768634470540) (lf 15435874368) (lf 96768634470540) (lf 96768634470540)) (node (lf 16040714443) (lf 7453250292487068925960) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 8191147084731138834454) (lf 1859763) (lf 1859763))) (node (node (lf 5570207763) (lf 8855392004271011168284) (lf 8191291225207982391364) (lf 5570207763)) (node (lf 16711622837) (lf 119860458373196) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 666609717644263436) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 7453376403172240179226) (lf 3244303) (lf 3244303))) (node (node (lf 102815008776339) (lf 9150638997438796218412) (lf 102815008776339) (lf 102815008776339)) (node (lf 97926681115943860034904068) (lf 139652607492186) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15504007363) (lf 855760901994168332) (lf 15504007363) (lf 15504007363)) (node (lf 3228009) (lf 8781559994178788212768) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1597579) (lf 128652189450304) (lf 8191291208715307974694) (lf 1597579)) (node (lf 10773348927598900822020) (lf 9371900854828492554298) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99740291179273090748661770) (lf 8781325793804024987656) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110621361578709332299202606) (lf 8191246162823429537812) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 385041) (lf 16644137080) (lf 107764488405060) (lf 385041)) (node (lf 12819243183) (lf 8043699260418551283784) (lf 12819243183) (lf 12819243183)) (node (lf 114912724066449) (lf 999900281473581064) (lf 114912724066449) (lf 114912724066449)) (node (lf 17114783975) (lf 7453367393773962166294) (lf 17114783975) (lf 17114783975))) (node (node (lf 3557007381) (lf 8486529180390187106332) (lf 999907975907491910) (lf 3557007381)) (node (lf 855786745484361882) (lf 14227783764) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16644776136) (lf 7231817308207136849932) (lf 16644776136) (lf 16644776136)) (node (lf 3227941) (lf 7453232291282698944544) (lf 3227941) (lf 3227941))) (node (node (lf 17594132365324) (lf 900818887292551220) (lf 17594132365324) (lf 17594132365324)) (node (lf 8412670172896167502018) (lf 136355146301546) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876164) (lf 6124994653782087483412) (lf 1876164) (lf 1876164)) (node (lf 918820095219302428) (lf 972870983906312228) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 9463472261) (lf 13691314252) (lf 7969849217236121141290) (lf 9463472261)) (node (lf 12349472904) (lf 9150666026733141884986) (lf 12349472904) (lf 12349472904)) (node (lf 42336231399437) (lf 6493974564656153624584) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773452495) (lf 7453178242589612261398) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1695883) (lf 9150359765465805717532) (lf 7674728344649111994430) (lf 1695883)) (node (lf 132503030849709) (lf 1080973869248593992) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698586323) (lf 7453376393276635529224) (lf 14698586323) (lf 14698586323)) (node (lf 69826908110910) (lf 8191327228716233981974) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 954862087519248516) (lf 900814488306450476) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 35738356162593) (lf 8855473099850629562452) (lf 35738356162593) (lf 35738356162593)) (node (lf 1794253) (lf 8191075021639542636556) (lf 1794253) (lf 1794253)) (node (lf 3244337) (lf 8191147090228696973344) (lf 3244337) (lf 3244337))) (node (node (lf 4228112411) (lf 1026919677798563892) (lf 4228112411) (lf 4228112411)) (node (lf 113812943986883) (lf 9372026979807314968678) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407143297191) (lf 7231817312605183361044) (lf 131407143297191) (lf 131407143297191)) (node (lf 981879286095626284) (lf 936853181466918948) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 9740205138888510980100) (lf 1117009265149542484) (lf 7305766433879904206896) (lf 9740205138888510980100)) (node (lf 129204361715875) (lf 981901273039798336) (lf 129204361715875) (lf 129204361715875)) (node (lf 5436465227) (lf 972852292208590856) (lf 5436465227) (lf 5436465227)) (node (lf 16175186128) (lf 82470351699990) (lf 16175186128) (lf 16175186128))) (node (node (lf 3288604689) (lf 1116978477548437532) (lf 8191291221909447508030) (lf 3288604689)) (node (lf 12550824083) (lf 8634112164368642523208) (lf 12550824083) (lf 12550824083)) (node (lf 117112149942421) (lf 999873891047030792) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260675) (lf 909811792090529818) (lf 3260675) (lf 3260675))) (node (node (lf 2214764553) (lf 9150539918246993887276) (lf 2214764553) (lf 2214764553)) (node (lf 14161600707) (lf 17046683734) (lf 14161600707) (lf 14161600707)) (node (lf 139652943790238) (lf 828759097855049740) (lf 139652943790238) (lf 139652943790238)) (node (lf 3195211) (lf 7305793446681575456800) (lf 3195211) (lf 3195211))) (node (node (lf 1318945) (lf 9371972909123995729972) (lf 1318945) (lf 1318945)) (node (lf 44535120453641) (lf 7453115184498247565320) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500738633) (lf 8191075026037589147668) (lf 66527500738633) (lf 66527500738633)) (node (lf 981883684142137396) (lf 118754235842596) (lf 981883684142137396) (lf 981883684142137396))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080966172666970119) (lf 855775195645329446) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 109963645616186) (lf 12013854883) (lf 12013854883)) (node (lf 119311039013061) (lf 6124994647185017716744) (lf 119311039013061) (lf 119311039013061)) (node (lf 1071985919098699946) (lf 101165002719252) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 81000834017446539126980612) (lf 15435874311) (lf 972874283515314224) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 17046683712) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 7010555456314998652936) (lf 1712209) (lf 1712209)) (node (lf 8523817079) (lf 891813891356016662) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 1035913683047989276) (lf 8781623064364780814404) (lf 10403094675)) (node (lf 32439015923739) (lf 128656551526476) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426882121) (lf 6272568601973985820684) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162395) (lf 8191327230915257237530) (lf 3162395) (lf 3162395))) (node (node (lf 6862900449933387776138) (lf 7379535397975390371892) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125907840311491) (lf 9150621008329054142554) (lf 125907840311491) (lf 125907840311491)) (node (lf 8634112179769926238370) (lf 882782499758440460) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244399) (lf 8191327234213792120864) (lf 3244399) (lf 3244399)))) (node (node (node (lf 7158066364012550996100) (lf 109960223178824) (lf 8781650069469870669862) (lf 7158066364012550996100)) (node (lf 15503515811) (lf 1144016568389910586) (lf 15503515811) (lf 15503515811)) (node (lf 129206375243971) (lf 6272586614173472079880) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192090831) (lf 8191264177221939052564) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 385031) (lf 1144039659006836836) (lf 1071965575314260038) (lf 385031)) (node (lf 16040452267) (lf 9371864833728054919240) (lf 16040452267) (lf 16040452267)) (node (lf 941365585509941392) (lf 7453340364479616499720) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121139304) (lf 7674737329858134196246) (lf 8121139304) (lf 8121139304))) (node (node (lf 46732801122309) (lf 8855473069064303984668) (lf 936859780147445834) (lf 46732801122309)) (node (lf 69823350956091) (lf 9150566961834990714964) (lf 69823350956091) (lf 69823350956091)) (node (lf 51683154083914) (lf 7969687071156861091852) (lf 51683154083914) (lf 51683154083914)) (node (lf 3211559) (lf 7010528447911373914144) (lf 3211559) (lf 3211559))) (node (node (lf 10537361557) (lf 9150485879449511854132) (lf 10537361557) (lf 10537361557)) (node (lf 8412670172895966150788) (lf 139654620758136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029942616103) (lf 7305586274501646270484) (lf 61029942616103) (lf 61029942616103)) (node (lf 10470088732) (lf 891809487940616228) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 13221601413) (lf 1080976070084001868) (lf 7453367404769078444074) (lf 13221601413)) (node (lf 58827831877675) (lf 109956934729792) (lf 58827831877675) (lf 58827831877675)) (node (lf 43985633050636) (lf 7305631303900850290696) (lf 43985633050636) (lf 43985633050636)) (node (lf 9372026984762365821102) (lf 7231844335302459260950) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1433759) (lf 8633886960198017777692) (lf 8781532989073698357310) (lf 1433759)) (node (lf 132503030833297) (lf 8412697192288196706376) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569875) (lf 891787499989942280) (lf 14698569875) (lf 14698569875)) (node (lf 140204310257855) (lf 1071939182069088278) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 712727) (lf 1035922479140831276) (lf 712727) (lf 712727)) (node (lf 4362469408) (lf 9150639019429028773972) (lf 4362469408) (lf 4362469408)) (node (lf 1679517) (lf 891789696731217932) (lf 1679517) (lf 1679517)) (node (lf 3277119) (lf 882806692772347936) (lf 3277119) (lf 3277119))) (node (node (lf 6375858207) (lf 119858847760436) (lf 6375858207) (lf 6375858207)) (node (lf 927851487757353094) (lf 9372063014101892137072) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1071983720075411622) (lf 7969687075554907602964) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 1053936880133685292) (lf 1071961172301299748) (lf 1053936880133685292) (lf 1053936880133685292)))) (node (node (node (lf 1138699) (lf 125353654517846) (lf 7453367408067613327408) (lf 1138699)) (node (lf 8633859947400709554314) (lf 1117009263874179136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5302214727) (lf 828753600028393480) (lf 5302214727) (lf 5302214727)) (node (lf 16174940336) (lf 7305658333195195957270) (lf 16174940336) (lf 16174940336))) (node (node (lf 10805715085) (lf 8412616103305648078876) (lf 972881980096708670) (lf 10805715085)) (node (lf 3557179412) (lf 9371999941716876279880) (lf 3557179412) (lf 3557179412)) (node (lf 14295802005) (lf 666609713080860684) (lf 14295802005) (lf 14295802005)) (node (lf 3211529) (lf 7453250302382673575962) (lf 3211529) (lf 3211529))) (node (node (lf 48380659286036) (lf 1116987273641639980) (lf 48380659286036) (lf 48380659286036)) (node (lf 8338874188302428700867) (lf 1080990361923141718) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 7969786150348663422988) (lf 1859683) (lf 1859683)) (node (lf 3178833) (lf 8191237162221244547104) (lf 3178833) (lf 3178833))) (node (node (lf 35736342732817) (lf 9150639001836842729524) (lf 35736342732817) (lf 35736342732817)) (node (lf 48933703852101) (lf 5534689829625983565832) (lf 48933703852101) (lf 48933703852101)) (node (lf 13282196222757368004680) (lf 909808493555646484) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 12080734260) (lf 7453250308979743342630) (lf 12080734260) (lf 12080734260))))) (node (node (node (node (lf 1335429) (lf 1144016569262653498) (lf 7969885243834116915238) (lf 1335429)) (node (lf 1017911383730471075) (lf 9371846811632964010042) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 972891882211819716) (lf 7010438362724686807048) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 62129856929871) (lf 7305793440084505690132) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 95118293049477) (lf 15704580202) (lf 909831590682116158) (lf 95118293049477)) (node (lf 3154468903) (lf 1144039658134208576) (lf 3154468903) (lf 3154468903)) (node (lf 12396576851988690042896) (lf 7674638242969750470664) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523800679) (lf 999900282413105174) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 119857237147676) (lf 909835983359918150) (lf 12013723795)) (node (lf 105015911276715) (lf 8634103159368411021388) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385289) (lf 7674521151578461880332) (lf 5973385289) (lf 5973385289)) (node (lf 3293467) (lf 909815090625413152) (lf 3293467) (lf 3293467))) (node (node (lf 8043618172539877081226) (lf 9371783757939645825076) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 112713432342661) (lf 126459138850916) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731139018789) (lf 7674755338759085572108) (lf 57731139018789) (lf 57731139018789)) (node (lf 3252619) (lf 1071944679627227168) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 13422362635) (lf 7969786166841337839658) (lf 2483101701)) (node (lf 11879637129) (lf 8486529196882861523002) (lf 11879637129) (lf 11879637129)) (node (lf 8043708269824413548682) (lf 7231817306008113594376) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192058031) (lf 8191291198819703324692) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 81605370723245044590002182) (lf 1144040758518464614) (lf 972891881070067792) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 8486457146985404858440) (lf 1450033) (lf 1450033)) (node (lf 1080978823225868432) (lf 855758702970912776) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16712122584) (lf 8781541974282720559126) (lf 16712122584) (lf 16712122584))) (node (node (lf 99516339626117) (lf 9372026939125384740892) (lf 8781623070961850581072) (lf 99516339626117)) (node (lf 140200551866543) (lf 131955623329876) (lf 140200551866543) (lf 140200551866543)) (node (lf 423388398255423514) (lf 6272613637970259607564) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3162411) (lf 7674611234566125731872) (lf 3162411) (lf 3162411))) (node (node (lf 10537312397) (lf 9150503893848021368884) (lf 10537312397) (lf 10537312397)) (node (lf 56629748359235) (lf 9371981942711529554020) (lf 56629748359235) (lf 56629748359235)) (node (lf 61029808136231) (lf 8191029990041315360788) (lf 61029808136231) (lf 61029808136231)) (node (lf 1035913685262712860) (lf 104465953177636) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 319495) (lf 14227767303) (lf 8191264189316566958122) (lf 319495)) (node (lf 90068884478223274941366282) (lf 1080973869248479296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758980293) (lf 8191075019440519381000) (lf 13758980293) (lf 13758980293)) (node (lf 62129856913489) (lf 7969714098252183502870) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1187857) (lf 837755298369716252) (lf 8191246185913173721150) (lf 1187857)) (node (lf 434227) (lf 128656283091016) (lf 434227) (lf 434227)) (node (lf 48933972254741) (lf 8191264170624869285896) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204243140798) (lf 7010483408616565243930) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10134634630) (lf 7527172396562072010796) (lf 10134634630) (lf 10134634630)) (node (lf 5570601027) (lf 9372062998708729348180) (lf 5570601027) (lf 5570601027)) (node (lf 12913148743045081579550) (lf 828753600296828940) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3227973) (lf 972878685319921696) (lf 3227973) (lf 3227973))) (node (node (lf 14966595743) (lf 126455917625396) (lf 14966595743) (lf 14966595743)) (node (lf 1035941177349128326) (lf 5903588682303826657288) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454243941) (lf 6272613642368306118676) (lf 62129454243941) (lf 62129454243941)) (node (lf 1116987273641295879) (lf 909835981346619428) (lf 1116987273641295879) (lf 1116987273641295879)))) (node (node (node (lf 614411) (lf 14630838362) (lf 7674737344151785357360) (lf 614411)) (node (lf 1417261) (lf 125351037157440) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 7453232278088559411208) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 747680008495218710) (lf 811091) (lf 811091))) (node (node (lf 11879456905) (lf 9371846795140289593372) (lf 1071961172301643838) (lf 11879456905)) (node (lf 12148162708) (lf 954875276960628812) (lf 12148162708) (lf 12148162708)) (node (lf 52232775720983) (lf 828743704692031500) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178765) (lf 909828290133966874) (lf 3178765) (lf 3178765))) (node (node (lf 85231410240267290920763402) (lf 128654404042796) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 46734412161093) (lf 1117024657037197398) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181492323) (lf 936849886958714892) (lf 7181492323) (lf 7181492323)) (node (lf 3162463) (lf 7969885240535582031904) (lf 3162463) (lf 3162463))) (node (node (lf 88521290514576) (lf 954865381221597242) (lf 88521290514576) (lf 88521290514576)) (node (lf 48933166948361) (lf 828743704423596040) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076604459) (lf 7453232284685629177876) (lf 61030076604459) (lf 61030076604459)) (node (lf 1080962874132037639) (lf 882806693175001126) (lf 1080962874132037639) (lf 1080962874132037639)))))) (node (node (node (node (node (lf 155653) (lf 918836587893719098) (lf 999900283486847014) (lf 155653)) (node (lf 1335331) (lf 1080966172667019322) (lf 1335331) (lf 1335331)) (node (lf 57730333745161) (lf 7674512142180183867400) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407411962027) (lf 765693307493105684) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1155085) (lf 1053962168901124186) (lf 8191264192615101841456) (lf 1155085)) (node (lf 97318390292621) (lf 1080983764853276736) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 828755799051681800) (lf 16040730831) (lf 16040730831)) (node (lf 2023635) (lf 7305703369191469744150) (lf 2023635) (lf 2023635))) (node (node (lf 7674638256168252833928) (lf 116558702215196) (lf 7674755369545411149892) (lf 7674638256168252833928)) (node (lf 64875347197990) (lf 1080976068271849548) (lf 64875347197990) (lf 64875347197990)) (node (lf 4353854988144777773126) (lf 7674512144379207122956) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3326221) (lf 7453367395972985421850) (lf 3326221) (lf 3326221))) (node (node (lf 102814874558611) (lf 8855464070661142249516) (lf 102814874558611) (lf 102814874558611)) (node (lf 97926090784102505085681668) (lf 128657491050586) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789635) (lf 7453340366678639755276) (lf 15369789635) (lf 15369789635)) (node (lf 3342687) (lf 7969903254934091546656) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1597575) (lf 1138752) (lf 8191264187117543702566) (lf 1597575)) (node (lf 55528894275589) (lf 116560715481146) (lf 55528894275589) (lf 55528894275589)) (node (lf 1663051) (lf 7969669054559328321544) (lf 1663051) (lf 1663051)) (node (lf 69826438324327) (lf 7453376399873705295892) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7527046286980976582794) (lf 16643981319) (lf 1071961177267748926) (lf 7527046286980976582794)) (node (lf 7449600047) (lf 1117024657037197376) (lf 7449600047) (lf 7449600047)) (node (lf 132505178595533) (lf 909828288926007304) (lf 132505178595533) (lf 132505178595533)) (node (lf 974935) (lf 8191210135125922136086) (lf 974935) (lf 974935))) (node (node (lf 1220629) (lf 131951865233436) (lf 8191327255104513048646) (lf 1220629)) (node (lf 104466155454618) (lf 9150639015030982262860) (lf 104466155454618) (lf 104466155454618)) (node (lf 14564360392) (lf 6272586616372495335436) (lf 14564360392) (lf 14564360392)) (node (lf 3326241) (lf 828753601639006240) (lf 3326241) (lf 3326241))) (node (node (lf 18143888187405) (lf 1080962874132135988) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289221) (lf 131956831289446) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876194) (lf 5682272796012252938260) (lf 1876194) (lf 1876194)) (node (lf 837755301926486044) (lf 855777391849848868) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 2483200005) (lf 1117002668079775816) (lf 7231979454286396899370) (lf 2483200005)) (node (lf 11812520072) (lf 9150620990736868098106) (lf 11812520072) (lf 11812520072)) (node (lf 1679437) (lf 693629116385280008) (lf 1679437) (lf 1679437)) (node (lf 131407411994799) (lf 1071938082557460500) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1695889) (lf 1144050654123114616) (lf 118759604682840) (lf 1695889)) (node (lf 11216124826914795126800) (lf 1026930672914841672) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107619411) (lf 7969876220142187741192) (lf 6107619411) (lf 6107619411)) (node (lf 2089087) (lf 8781559988681230073878) (lf 2089087) (lf 2089087))) (node (node (lf 954862087519248530) (lf 837764092986343468) (lf 1071978764487688286) (lf 954862087519248530)) (node (lf 1144019321196232862) (lf 8855464092651374805076) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 122610245001371) (lf 7453205258689818394636) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326251) (lf 7453277327278972731424) (lf 3326251) (lf 3326251))) (node (node (lf 4228128799) (lf 8855392017465150701620) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821732469624815622) (lf 9372063007504822370404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 127008828350631) (lf 6272586620770541846548) (lf 127008828350631) (lf 127008828350631)) (node (lf 837764098019508268) (lf 882809985133166628) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 1630343) (lf 1035944471588290644) (lf 936849889374634032) (lf 1630343)) (node (lf 102815948431523) (lf 13690830912) (lf 102815948431523) (lf 102815948431523)) (node (lf 13758931085) (lf 855758700152127496) (lf 13758931085) (lf 13758931085)) (node (lf 62129789796400) (lf 101165136379926) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 2214731785) (lf 900805692213428252) (lf 8191264200311683235902) (lf 2214731785)) (node (lf 12148170915) (lf 8855464086054305038408) (lf 12148170915) (lf 12148170915)) (node (lf 14564368595) (lf 936823496263729160) (lf 14564368595) (lf 14564368595)) (node (lf 3195139) (lf 7969714100451206758426) (lf 3195139) (lf 3195139))) (node (node (lf 2214780937) (lf 9150503889449974857772) (lf 2214780937) (lf 2214780937)) (node (lf 14161584323) (lf 15704342614) (lf 14161584323) (lf 14161584323)) (node (lf 140202699612319) (lf 7453250294686092181516) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293511) (lf 7969849211738563002400) (lf 3293511) (lf 3293511))) (node (node (lf 14966579351) (lf 8486529193584326639668) (lf 14966579351) (lf 14966579351)) (node (lf 40136939708425) (lf 7010393326728413020168) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755017) (lf 7453205263087864905748) (lf 66527500755017) (lf 66527500755017)) (node (lf 900818890849321012) (lf 111057654333476) (lf 900818890849321012) (lf 900818890849321012))))) (node (node (node (node (lf 548875) (lf 1026922978950807610) (lf 7453340380972290916390) (lf 548875)) (node (lf 6644080675) (lf 7822320309438543102010) (lf 6644080675) (lf 6644080675)) (node (lf 119311039013063) (lf 5682272789415183171592) (lf 119311039013063) (lf 119311039013063)) (node (lf 130857656139946) (lf 891813891221798932) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 42334217805837) (lf 15301927012) (lf 8191291214212866113584) (lf 42334217805837)) (node (lf 11611226252) (lf 15704342592) (lf 11611226252) (lf 11611226252)) (node (lf 14966972615) (lf 7674611221371986198536) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 792716004769005590) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 9150539909450900865052) (lf 936856481612562500) (lf 1812127763)) (node (lf 16644513972) (lf 9150566957436944203852) (lf 16644513972) (lf 16644513972)) (node (lf 48934106603593) (lf 8781316788803793485836) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260687) (lf 7674755346455666966554) (lf 3260687) (lf 3260687))) (node (node (lf 120407194820755) (lf 9150666019036560490540) (lf 120407194820755) (lf 120407194820755)) (node (lf 112713432342723) (lf 8855464095949909688410) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504007331) (lf 7305793435686459179020) (lf 15504007331) (lf 15504007331)) (node (lf 3309929) (lf 8191291205416773091360) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1335443) (lf 131950724382784) (lf 8191327237512327004198) (lf 1335443)) (node (lf 1368103) (lf 12482953274) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 5903651732698609958920) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 110621361574202983892762670) (lf 891794097059708948) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 647185) (lf 17046757502) (lf 909835988728627270) (lf 647185)) (node (lf 16040468655) (lf 112163608428616) (lf 16040468655) (lf 16040468655)) (node (lf 132505178579089) (lf 101164197412872) (lf 132505178579089) (lf 132505178579089)) (node (lf 139654621749478) (lf 7674728322658879438870) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 5704491029) (lf 8855464061865049227292) (lf 8781650087062056714310) (lf 5704491029)) (node (lf 1564735) (lf 1035944469373567060) (lf 1564735) (lf 1564735)) (node (lf 136354006204616) (lf 7305604284502109274124) (lf 136354006204616) (lf 136354006204616)) (node (lf 3309861) (lf 7674593220167616217120) (lf 3309861) (lf 3309861))) (node (node (lf 88521223397525) (lf 109963242962996) (lf 88521223397525) (lf 88521223397525)) (node (lf 7822338331541218279556) (lf 139653681234026) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 828744804740546580) (lf 1892455) (lf 1892455)) (node (lf 954848892238331932) (lf 93465468026916) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 10000343173) (lf 13691347020) (lf 8191210146121038413866) (lf 10000343173)) (node (lf 1400875) (lf 9372026955618059157562) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 828750301493461000) (lf 44535388872717) (lf 44535388872717)) (node (lf 9372026984762366017742) (lf 8191048005539336503318) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1302663) (lf 7379508363183486566428) (lf 7969876249829001691198) (lf 1302663)) (node (lf 16174686383) (lf 1117002666804428872) (lf 16174686383) (lf 16174686383)) (node (lf 14295916739) (lf 7674737322161552801800) (lf 14295916739) (lf 14295916739)) (node (lf 69826907979838) (lf 972859989864153110) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 1237015) (lf 918828887084367916) (lf 1237015) (lf 1237015)) (node (lf 35738289045536) (lf 9150621005030519259220) (lf 35738289045536) (lf 35738289045536)) (node (lf 1794205) (lf 720652913172807692) (lf 1794205) (lf 1794205)) (node (lf 3309873) (lf 792721502327144480) (lf 3309873) (lf 3309873))) (node (node (lf 6375596059) (lf 1035926877187522612) (lf 6375596059) (lf 6375596059)) (node (lf 127007083520195) (lf 9372063008604333998182) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805189808295) (lf 7305604288900155785236) (lf 135805189808295) (lf 135805189808295)) (node (lf 11543863340) (lf 972881979022753828) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 13490004101) (lf 1106006) (lf 7453340386469849055280) (lf 13490004101)) (node (lf 129205167055019) (lf 14227767360) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465223) (lf 999873890375467016) (lf 5436465223) (lf 5436465223)) (node (lf 16175186096) (lf 828753600967917590) (lf 16175186096) (lf 16175186096))) (node (node (lf 5436088337) (lf 1144000075715313692) (lf 936853183077679166) (lf 5436088337)) (node (lf 837768498751226002) (lf 8855473093253559795784) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14564368581) (lf 5534689831825006821388) (lf 14564368581) (lf 14564368581)) (node (lf 3318163) (lf 828753601236353050) (lf 3318163) (lf 3318163))) (node (node (lf 5972959253) (lf 11543429164) (lf 5972959253) (lf 5972959253)) (node (lf 15235342531) (lf 1080989262411497558) (lf 15235342531) (lf 15235342531)) (node (lf 1144036915530023070) (lf 7010555458514021908492) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3260747) (lf 7453367399271520305184) (lf 3260747) (lf 3260747))) (node (node (lf 35736342749213) (lf 8855473082258443518004) (lf 35736342749213) (lf 35736342749213)) (node (lf 57730333745223) (lf 7674476113383164837896) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642313) (lf 720657311219318804) (lf 66528037642313) (lf 66528037642313)) (node (lf 12080021511) (lf 1071975465952673828) (lf 12080021511) (lf 12080021511))))) (node (node (node (node (lf 1106053) (lf 1080966172666970123) (lf 8781505954281794551846) (lf 1106053)) (node (lf 15235080355) (lf 8412616119798322495546) (lf 15235080355) (lf 15235080355)) (node (lf 114912455598217) (lf 6272568599774962565128) (lf 114912455598217) (lf 114912455598217)) (node (lf 1957999) (lf 7453340371076686266388) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017453136398098442) (lf 15436144742) (lf 8781623053369664536624) (lf 81000834017453136398098442)) (node (lf 3288719399) (lf 1035953265466703936) (lf 3288719399) (lf 3288719399)) (node (lf 62127843434573) (lf 7231916385199915925512) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121147495) (lf 909828289865531414) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 1053928081825906716) (lf 999906876395864132) (lf 12013707411)) (node (lf 34088820293674) (lf 136353133035596) (lf 34088820293674) (lf 34088820293674)) (node (lf 5973401673) (lf 6493929530858903093260) (lf 5973401673) (lf 5973401673)) (node (lf 3195163) (lf 747685501624156192) (lf 3195163) (lf 3195163))) (node (node (lf 8043492070650799079562) (lf 102266661453876) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377182403) (lf 9371981937213971415130) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 7674737324360576057356) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 972865487422292000) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 981894679258415176) (lf 7010555475006696325162) (lf 1089541)) (node (lf 15503581351) (lf 126456320278586) (lf 15503581351) (lf 15503581351)) (node (lf 129207314784459) (lf 6493947543058389352456) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507192090799) (lf 909808495569223700) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 385055) (lf 1053968765970890854) (lf 936859785516154954) (lf 385055)) (node (lf 12819226791) (lf 954873077937373256) (lf 12819226791) (lf 12819226791)) (node (lf 8855378520966094717072) (lf 7674701293364533772296) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8121139288) (lf 7969885235038023893014) (lf 8121139288) (lf 8121139288))) (node (node (lf 99516339626131) (lf 9150620974244193681436) (lf 8191327257303536304202) (lf 99516339626131)) (node (lf 8523358271) (lf 125358553464916) (lf 8523358271) (lf 8523358271)) (node (lf 51683154083866) (lf 693631315408535564) (lf 51683154083866) (lf 51683154083866)) (node (lf 3227943) (lf 7231889376796291186720) (lf 3227943) (lf 3227943))) (node (node (lf 88521223348365) (lf 9371846808334429126708) (lf 88521223348365) (lf 88521223348365)) (node (lf 8412670172896167501956) (lf 8634112179761805312100) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 65427989127239) (lf 7453160227091591118868) (lf 65427989127239) (lf 65427989127239)) (node (lf 10469212171) (lf 909823886718533668) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 13221666949) (lf 1117004867103031372) (lf 7453376411968333201450) (lf 13221666949)) (node (lf 58827831894059) (lf 13422362688) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724082885) (lf 7453205256490795139080) (lf 114912724082885) (lf 114912724082885)) (node (lf 9372026984762097385646) (lf 7305631311597431685142) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1695903) (lf 8855247889082935050268) (lf 7453376422963449479230) (lf 1695903)) (node (lf 16174686353) (lf 8855419050058031251528) (lf 16174686353) (lf 16174686353)) (node (lf 981901281160872082) (lf 8781541966586139164680) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 140203773386943) (lf 720660605190799386) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5838659603) (lf 1080958476085624876) (lf 5838659603) (lf 5838659603)) (node (lf 1597507) (lf 9371999948313946046548) (lf 1597507) (lf 1597507)) (node (lf 119860996178076) (lf 909804095509135372) (lf 119860996178076) (lf 119860996178076)) (node (lf 3350935) (lf 891813892027105312) (lf 3350935) (lf 3350935))) (node (node (lf 10805829787) (lf 8855419039062914973748) (lf 10805829787) (lf 10805829787)) (node (lf 8486430125394151096454) (lf 5460866824533992112136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108012517094375590) (lf 693635713455046676) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 1080958476085460999) (lf 891820483057057828) (lf 1080958476085460999) (lf 1080958476085460999)))) (node (node (node (lf 106507) (lf 126452897726550) (lf 7674728336952530599984) (lf 106507)) (node (lf 8633913991695816810634) (lf 1144030862041055296) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6375989323) (lf 7010510420318724866056) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 7453232285785140805654) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 8486403079600620503068) (lf 8781623061066245931070) (lf 11879456909)) (node (lf 101716973740181) (lf 9150666034429723279432) (lf 101716973740181) (lf 101716973740181)) (node (lf 972894631594852500) (lf 6124985642184786214924) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3227913) (lf 765696606027989018) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 119858310889516) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1117019159478976598) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 792710507210866700) (lf 6913040483) (lf 6913040483)) (node (lf 3211601) (lf 882793494874718240) (lf 3211601) (lf 3211601))) (node (node (lf 4362346513) (lf 9150666023434607001652) (lf 4362346513) (lf 4362346513)) (node (lf 57729796874309) (lf 5682263782215928414216) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196226605860044872) (lf 936830091722522644) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 1026919680415924276) (lf 828759099599880230) (lf 1026919680415924276) (lf 1026919680415924276))))) (node (node (node (node (lf 1597573) (lf 109955995140107) (lf 8191246172719034187814) (lf 1597573)) (node (lf 29140078338083) (lf 7822338323837052616762) (lf 29140078338083) (lf 29140078338083)) (node (lf 936859236700815496) (lf 7231799291609604079624) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826572574823) (lf 7453367392674450538516) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112711552835717) (lf 15704612970) (lf 936853188446388286) (lf 112711552835717)) (node (lf 4228243499) (lf 1080990361923141696) (lf 4228243499) (lf 4228243499)) (node (lf 101553901283135817486237712) (lf 7969786148149640167432) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800663) (lf 101165136936982) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161207443) (lf 8855419025868775440412) (lf 8781560015069509140550) (lf 14161207443)) (node (lf 105015911276699) (lf 8855464088253328293964) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901717) (lf 7969669056758351577100) (lf 8120901717) (lf 8120901717)) (node (lf 3326235) (lf 936836688792289312) (lf 3326235) (lf 3326235))) (node (node (lf 1286173) (lf 900818886352961588) (lf 1286173) (lf 1286173)) (node (lf 125908377215173) (lf 128658162139236) (lf 125908377215173) (lf 125908377215173)) (node (lf 57181383442500) (lf 909804097522712588) (lf 57181383442500) (lf 57181383442500)) (node (lf 3187075) (lf 101166210138148) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 13422911560) (lf 792726999885283370) (lf 4630585349)) (node (lf 12416508041) (lf 8855464078357723643962) (lf 12416508041) (lf 12416508041)) (node (lf 8634004080183119200394) (lf 7305604282303086018568) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203907735759) (lf 936830093333495828) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1187979) (lf 1080992562758418538) (lf 999913478834339920) (lf 1187979)) (node (lf 62126769446959) (lf 8855392028460266979400) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728595) (lf 8781505937789120135176) (lf 1728595) (lf 1728595)) (node (lf 16712122552) (lf 7674755344256643710998) (lf 16712122552) (lf 16712122552))) (node (node (lf 117110136348821) (lf 9372062967922403770396) (lf 999913473465630800) (lf 117110136348821)) (node (lf 140200551866527) (lf 136353669906516) (lf 140200551866527) (lf 140200551866527)) (node (lf 14967070923) (lf 828750301761896460) (lf 14967070923) (lf 14967070923)) (node (lf 3195179) (lf 765699904562872352) (lf 3195179) (lf 3195179))) (node (node (lf 720662262378037388) (lf 954862082821095476) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 56630687899719) (lf 8855491123045232099428) (lf 56630687899719) (lf 56630687899719)) (node (lf 4353927054535982596166) (lf 675621314945531924) (lf 4353927054535982596166) (lf 4353927054535982596166)) (node (lf 1035913685531148316) (lf 108863999754276) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 581639) (lf 14228185172) (lf 909820590197129258) (lf 581639)) (node (lf 90068884532267570048622602) (lf 1117002666804314176) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713566560397) (lf 720650714149552136) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913457) (lf 8191075027137100775446) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1140957193) (lf 8043618171436002656284) (lf 891817186803892286) (lf 1140957193)) (node (lf 3959857203) (lf 131954818023496) (lf 3959857203) (lf 3959857203)) (node (lf 48384216547396) (lf 909801898499457032) (lf 48384216547396) (lf 48384216547396)) (node (lf 140203706269886) (lf 7231844337501482516506) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10604437638) (lf 900814489246040108) (lf 10604437638) (lf 10604437638)) (node (lf 5033746499) (lf 14630469718) (lf 5033746499) (lf 5033746499)) (node (lf 12913288357382577569822) (lf 7010510422517748121612) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3342661) (lf 999900283084193824) (lf 3342661) (lf 3342661))) (node (node (lf 10671579287) (lf 128654940913716) (lf 10671579287) (lf 10671579287)) (node (lf 1646665) (lf 630578717038575624) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 828750302298767380) (lf 66527500755045) (lf 66527500755045)) (node (lf 1116987274916986924) (lf 936857579513495588) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 1155211) (lf 14630469643) (lf 7969885249331675054128) (lf 1155211)) (node (lf 26941055131685) (lf 131948912230464) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 7674593206973476683784) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 6494019608349008805910) (lf 811059) (lf 811059))) (node (node (lf 14026940553) (lf 112160655638556) (lf 7674737355146901635140) (lf 14026940553)) (node (lf 12349513876) (lf 116561923440716) (lf 12349513876) (lf 12349513876)) (node (lf 48934106488855) (lf 7010429357724455305228) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195149) (lf 936849887898239002) (lf 3195149) (lf 3195149))) (node (node (lf 85232590831888008332066826) (lf 131952938975276) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55530505183301) (lf 1144046255204073558) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181459523) (lf 999900281742016524) (lf 7181459523) (lf 7181459523)) (node (lf 3211615) (lf 8191246169420499304480) (lf 3211615) (lf 3211615))) (node (node (lf 10805821596) (lf 102260353269818) (lf 10805821596) (lf 10805821596)) (node (lf 57729259970569) (lf 7010429355525432049672) (lf 57729259970569) (lf 57729259970569)) (node (lf 60480320979018) (lf 7674593213570546450452) (lf 60480320979018) (lf 60480320979018)) (node (lf 1080962874132037643) (lf 891813892429758502) (lf 1080962874132037643) (lf 1080962874132037643)))))) (node (node (node (node (node (lf 286725) (lf 954865384912748602) (lf 101166210678822) (lf 286725)) (node (lf 2617548835) (lf 1116994970222854202) (lf 2617548835) (lf 2617548835)) (node (lf 114912455614661) (lf 7969660047360073564168) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407411765419) (lf 7453277320681902964756) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 24740957921293) (lf 1080983766665396314) (lf 909823888732012592) (lf 24740957921293)) (node (lf 11812577450) (lf 1117012562409111616) (lf 11812577450) (lf 11812577450)) (node (lf 13893198023) (lf 7010528434717234380808) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 7453277321781414592534) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 8486457122796149047324) (lf 909834883848290372) (lf 1204243)) (node (lf 64875347197974) (lf 1117004865827684428) (lf 64875347197974) (lf 64875347197974)) (node (lf 4353854988144777773078) (lf 7969660049559096819724) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3162383) (lf 7674728324857902694426) (lf 3162383) (lf 3162383))) (node (node (lf 120407060603027) (lf 9150611975841031946284) (lf 120407060603027) (lf 120407060603027)) (node (lf 97926681079912863791333380) (lf 131956025983066) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789603) (lf 7969849200743446724620) (lf 15369789603) (lf 15369789603)) (node (lf 3178857) (lf 8191264183819008819232) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1204363) (lf 125353654517824) (lf 909818391173873702) (lf 1204363)) (node (lf 10773132750418740527108) (lf 8855392020763685584954) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979623499) (lf 8191029983444245594120) (lf 58829979623499) (lf 58829979623499)) (node (lf 110620845065368920025317422) (lf 7674737328758622568468) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7527046286980775231620) (lf 16644104312) (lf 891820490707484740) (lf 7527046286980775231620)) (node (lf 11879702699) (lf 1144046255204073536) (lf 11879702699) (lf 11879702699)) (node (lf 132505178595529) (lf 936849886690279432) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114800375) (lf 855766399552307222) (lf 17114800375) (lf 17114800375))) (node (node (lf 29139004465171) (lf 136349911810076) (lf 972886378143219782) (lf 29139004465171)) (node (lf 104466155389082) (lf 9150666036628746534988) (lf 104466155389082) (lf 104466155389082)) (node (lf 16644776148) (lf 828747003226963980) (lf 16644776148) (lf 16644776148)) (node (lf 3178789) (lf 7231871362397781671968) (lf 3178789) (lf 3178789))) (node (node (lf 17594132414484) (lf 1116991671687970868) (lf 17594132414484) (lf 17594132414484)) (node (lf 125907840311429) (lf 136354877866086) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369781444) (lf 5903633724897170210836) (lf 15369781444) (lf 15369781444)) (node (lf 85771235622940) (lf 891806189405683748) (lf 85771235622940) (lf 85771235622940)))) (node (node (node (lf 4630683653) (lf 112159514869836) (lf 7305766430581369323562) (lf 4630683653)) (node (lf 12349390984) (lf 9371981919621785370682) (lf 12349390984) (lf 12349390984)) (node (lf 44535388921925) (lf 6125039683181291503624) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773485263) (lf 5903651740395191353366) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1302667) (lf 94568469331996) (lf 7305793463174249873470) (lf 1302667)) (node (lf 11216124835161333678096) (lf 1035937872303800392) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6107586627) (lf 8191237149027105013768) (lf 6107586627) (lf 6107586627)) (node (lf 69826438225983) (lf 8191291199919214952470) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 954862087049461892) (lf 9150422824656682041388) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 139650795946142) (lf 9150611997831264501844) (lf 139650795946142) (lf 139650795946142)) (node (lf 999919527894007962) (lf 7674566187574735667212) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178801) (lf 7674638256163890004000) (lf 3178801) (lf 3178801))) (node (node (lf 6375612447) (lf 9150539922645040398388) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768226848774) (lf 9150639029324633423974) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726941383) (lf 828747003763834900) (lf 135805726941383) (lf 135805726941383)) (node (lf 94567328645164) (lf 891817184522125348) (lf 94567328645164) (lf 94567328645164)))) (node (node (node (lf 1122313) (lf 1035944471856726100) (lf 972878686393663536) (lf 1122313)) (node (lf 129204227498147) (lf 1117004865827602496) (lf 129204227498147) (lf 129204227498147)) (node (lf 936861435992506508) (lf 891787497707962376) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129386946608) (lf 909809593067274262) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 3288473609) (lf 85767678853148) (lf 909831585313407038) (lf 3288473609)) (node (lf 12148170899) (lf 9150611991234194735176) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530389) (lf 8191327221019652587528) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227907) (lf 720660609754202138) (lf 3227907) (lf 3227907))) (node (node (lf 5972959255) (lf 954857684774584364) (lf 5972959255) (lf 5972959255)) (node (lf 15235326147) (lf 16107044950) (lf 15235326147) (lf 15235326147)) (node (lf 139652943790286) (lf 7969759128750899150860) (lf 139652943790286) (lf 139652943790286)) (node (lf 3342663) (lf 8191210140623480274976) (lf 3342663) (lf 3342663))) (node (node (lf 14966841503) (lf 8855464075059188760628) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852103) (lf 7231754255613330292744) (lf 48933703852103) (lf 48933703852103)) (node (lf 66528037642341) (lf 7674566191972782178324) (lf 66528037642341) (lf 66528037642341)) (node (lf 918833289358835764) (lf 114356189265956) (lf 918833289358835764) (lf 918833289358835764))))) (node (node (node (node (lf 286739) (lf 1035930178205564986) (lf 7969849215037097885734) (lf 286739)) (node (lf 2886000675) (lf 900822185827434554) (lf 2886000675) (lf 2886000675)) (node (lf 114912455614601) (lf 5903633718300100444168) (lf 114912455614601) (lf 114912455614601)) (node (lf 130857655943338) (lf 909828289731313684) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 80999653353768227677749252) (lf 15301640203) (lf 936845486496284720) (lf 80999653353768227677749252)) (node (lf 11812577420) (lf 16107044928) (lf 11812577420) (lf 11812577420)) (node (lf 16040714439) (lf 8191120055436793167880) (lf 16040714439) (lf 16040714439)) (node (lf 135255098540210) (lf 855785094336987158) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5570256915) (lf 981870486714236956) (lf 8191327254005001420868) (lf 5570256915)) (node (lf 1531963) (lf 125358016593996) (lf 1531963) (lf 1531963)) (node (lf 66526426882133) (lf 5903633720499123699724) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293455) (lf 909811794104107034) (lf 3293455) (lf 3293455))) (node (node (lf 120409073901723) (lf 9372026947921477763116) (lf 120409073901723) (lf 120409073901723)) (node (lf 117111478853827) (lf 9150612001129799385178) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772442819) (lf 7453367388276404027404) (lf 15772442819) (lf 15772442819)) (node (lf 3342697) (lf 936836690403262496) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1597587) (lf 136348770959424) (lf 972868785957175334) (lf 1597587)) (node (lf 10847144907794593103878) (lf 1080966172667199546) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 693629111821877256) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090855) (lf 7674755343157132083220) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 385035) (lf 1035953267949748324) (lf 936857586492899398) (lf 385035)) (node (lf 11745452199) (lf 8633995070778330677320) (lf 11745452199) (lf 11745452199)) (node (lf 132505178546321) (lf 1071957875511640072) (lf 132505178546321) (lf 132505178546321)) (node (lf 2039929) (lf 882787997316579350) (lf 2039929) (lf 2039929))) (node (node (lf 5704687637) (lf 9150611967044938924060) (lf 7969930299621600002122) (lf 5704687637)) (node (lf 4362592315) (lf 1117009263874195540) (lf 4362592315) (lf 4362592315)) (node (lf 1794139) (lf 7453178237092054122508) (lf 1794139) (lf 1794139)) (node (lf 3326245) (lf 8191102054232423186464) (lf 3326245) (lf 3326245))) (node (node (lf 88521223397517) (lf 8412616116499787612212) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412634141899923931268) (lf 136355548954736) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273482279) (lf 7010438369321756573716) (lf 57731273482279) (lf 57731273482279)) (node (lf 85771235803164) (lf 101166881308708) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 13221568645) (lf 1026932874555457612) (lf 855777394668585002) (lf 13221568645)) (node (lf 32438747504683) (lf 9372062984415078187066) (lf 32438747504683) (lf 32438747504683)) (node (lf 43985633099844) (lf 7010483398720960593928) (lf 43985633099844) (lf 43985633099844)) (node (lf 9372026984762366017710) (lf 828750302432985110) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1433735) (lf 98966515908636) (lf 8191237178713918963774) (lf 1433735)) (node (lf 11879686289) (lf 1144024264971305032) (lf 11879686289) (lf 11879686289)) (node (lf 14295916691) (lf 7969885227341442498568) (lf 14295916691) (lf 14295916691)) (node (lf 140204310388959) (lf 8781623039076013375510) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 188435) (lf 11543248940) (lf 188435) (lf 188435)) (node (lf 4362584112) (lf 9371981933915436531796) (lf 4362584112) (lf 4362584112)) (node (lf 1745101) (lf 101164465291276) (lf 1745101) (lf 1745101)) (node (lf 3326257) (lf 8781442900588476366880) (lf 3326257) (lf 3326257))) (node (node (lf 4228112407) (lf 1080962874132316212) (lf 4228112407) (lf 4228112407)) (node (lf 127007486189767) (lf 9150666053121420951658) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108016365720846534) (lf 7453178241490100633620) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 1026915282369413164) (lf 999903577189629988) (lf 1026915282369413164) (lf 1026915282369413164)))) (node (node (node (lf 13490069641) (lf 704523) (lf 7969849220534656024624) (lf 13490069641)) (node (lf 129205167022243) (lf 1026937269984591936) (lf 129205167022243) (lf 129205167022243)) (node (lf 6376005711) (lf 6272640657369000624136) (lf 6376005711) (lf 6376005711)) (node (lf 132507124760752) (lf 7010510428015306260502) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5436219409) (lf 900805693153017884) (lf 8781587032269226901566) (lf 5436219409)) (node (lf 1482805) (lf 9150620998433449492552) (lf 1482805) (lf 1482805)) (node (lf 14564368533) (lf 5682263784414951669772) (lf 14564368533) (lf 14564368533)) (node (lf 3326211) (lf 7010510430214329516058) (lf 3326211) (lf 3326211))) (node (node (lf 5972860937) (lf 1026915279752052780) (lf 5972860937) (lf 5972860937)) (node (lf 14161633475) (lf 1117018059967332438) (lf 14161633475) (lf 14161633475)) (node (lf 139652943691934) (lf 7305703363693911605260) (lf 139652943691934) (lf 139652943691934)) (node (lf 3293515) (lf 7674728328156437577760) (lf 3293515) (lf 3293515))) (node (node (lf 4362346527) (lf 9150620987438333214772) (lf 4362346527) (lf 4362346527)) (node (lf 48933166964745) (lf 7969624018563054534664) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282196226605860044900) (lf 765693303332306964) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 12080701492) (lf 828755801064947750) (lf 12080701492) (lf 12080701492))))) (node (node (node (node (lf 1138821) (lf 1080966174479351866) (lf 7453367402570055188518) (lf 1138821)) (node (lf 12013887651) (lf 8855337977568157040698) (lf 12013887651) (lf 12013887651)) (node (lf 119310502109321) (lf 6493929528659879837704) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856929895) (lf 7674701299961603538964) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 95117487743109) (lf 15435874315) (lf 999895881279586352) (lf 95117487743109)) (node (lf 4228259887) (lf 1080989262411497536) (lf 4228259887) (lf 4228259887)) (node (lf 62127843434569) (lf 7305703361494888349704) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147479) (lf 936849887629803542) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 1080949679992782876) (lf 7674755370644922777670) (lf 14161191059)) (node (lf 34088820293658) (lf 139651667968076) (lf 34088820293658) (lf 34088820293658)) (node (lf 8120901719) (lf 7231799293808627335180) (lf 8120901719) (lf 8120901719)) (node (lf 3244315) (lf 882793492458536992) (lf 3244315) (lf 3244315))) (node (node (lf 8043618172539944263818) (lf 8855274923874838855732) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 117111747322053) (lf 9150666044325327929434) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731139264581) (lf 8191246158425383026700) (lf 57731139264581) (lf 57731139264581)) (node (lf 3309935) (lf 999887085186564128) (lf 3309935) (lf 3309935)))) (node (node (node (lf 872488965) (lf 13422362631) (lf 7305703380186586021930) (lf 872488965)) (node (lf 1035923583015338118) (lf 136351925076026) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129206509461699) (lf 828747002958528520) (lf 129206509461699) (lf 129206509461699)) (node (lf 140203907735783) (lf 8781559987581718446100) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 647199) (lf 1080990363735162982) (lf 972888582535184458) (lf 647199)) (node (lf 16040452263) (lf 116561655005256) (lf 16040452263) (lf 16040452263)) (node (lf 1080978823360118928) (lf 7969849198544423469064) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8121024600) (lf 8191246163922941165590) (lf 8121024600) (lf 8121024600))) (node (node (lf 117108525670547) (lf 9150638988642703196188) (lf 1071967769371410506) (lf 117108525670547)) (node (lf 8523341883) (lf 126458065109076) (lf 8523341883) (lf 8523341883)) (node (lf 51683154018330) (lf 720652908609404940) (lf 51683154018330) (lf 51683154018330)) (node (lf 3309863) (lf 7305676353091263610912) (lf 3309863) (lf 3309863))) (node (node (lf 10805813397) (lf 918833285802065972) (lf 10805813397) (lf 10805813397)) (node (lf 1630279) (lf 8855473108646722584676) (lf 1630279) (lf 1630279)) (node (lf 65427989127207) (lf 7674521155976508391444) (lf 65427989127207) (lf 65427989127207)) (node (lf 10470121500) (lf 972874282441244708) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 73735) (lf 116557292945492) (lf 7674755355251759988778) (lf 73735)) (node (lf 58827831861283) (lf 1026930672914726976) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027432139) (lf 7674566185375712411656) (lf 14027432139) (lf 14027432139)) (node (lf 9372022478413690945710) (lf 7453205264187376533526) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1695919) (lf 837755296893321244) (lf 7674737351848366751806) (lf 1695919)) (node (lf 1080961229026328720) (lf 125357748158536) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1744981) (lf 7674755336560062316552) (lf 1744981) (lf 1744981)) (node (lf 140204243271902) (lf 6272613645666841002010) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 86871553228934) (lf 1116987273641459756) (lf 86871553228934) (lf 86871553228934)) (node (lf 4765294659) (lf 9150666041026793046100) (lf 4765294659) (lf 4765294659)) (node (lf 1826911) (lf 972854491231846412) (lf 1826911) (lf 1826911)) (node (lf 3178821) (lf 909828290536620064) (lf 3178821) (lf 3178821))) (node (node (lf 10805829783) (lf 9150566944242804670516) (lf 10805829783) (lf 10805829783)) (node (lf 1035937878814244998) (lf 5534653800828964536328) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1108016365720617126) (lf 720657306655916052) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 1080958476085461003) (lf 936856480001851428) (lf 1080958476085461003) (lf 1080958476085461003)))) (node (node (node (lf 221195) (lf 126453166162006) (lf 882802290967740464) (lf 221195)) (node (lf 8633913990596238000266) (lf 119852807929920) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449731147) (lf 7231871349203642138632) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 7969741119849947774998) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 8855337961075482624028) (lf 999903577860980798) (lf 14026940557)) (node (lf 12349513906) (lf 9372026963314640552008) (lf 12349513906) (lf 12349513906)) (node (lf 52232775721031) (lf 6272559594774731063308) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293449) (lf 7010555466210603302938) (lf 3293449) (lf 3293449))) (node (node (lf 50031738724379) (lf 9150566939844758159404) (lf 50031738724379) (lf 50031738724379)) (node (lf 42336097181763) (lf 1144040757645852758) (lf 42336097181763) (lf 42336097181763)) (node (lf 7181475939) (lf 855785093665898508) (lf 7181475939) (lf 7181475939)) (node (lf 3244369) (lf 7453376406470775062560) (lf 3244369) (lf 3244369))) (node (node (lf 10625612834976808796176) (lf 9372026952319524274228) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 44535120437257) (lf 5903624711100845686792) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196226605860028488) (lf 81370840072212) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 1035926879670681652) (lf 7453277330577507614758) (lf 1035926879670681652) (lf 1035926879670681652))))) (node (node (node (node (lf 1138823) (lf 112159514787904) (lf 891803992664358950) (lf 1138823)) (node (lf 55528894275619) (lf 918836584336949306) (lf 55528894275619) (lf 55528894275619)) (node (lf 972888033719779464) (lf 7305586267904576503816) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129856897103) (lf 7674728321559367811092) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 6346382602072256233604) (lf 16107044871) (lf 972881985465417790) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 1117019159478976576) (lf 7449468971) (lf 7449468971)) (node (lf 12396716465226540187664) (lf 855785093397463048) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1040503) (lf 7305766419586253045782) (lf 1040503) (lf 1040503))) (node (node (lf 12013756563) (lf 125354795368476) (lf 7969930297422576746566) (lf 12013756563)) (node (lf 105015911211163) (lf 9150611993433217990732) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901705) (lf 8191029985643268849676) (lf 8120901705) (lf 8120901705)) (node (lf 3178785) (lf 972865486348124192) (lf 3178785) (lf 3178785))) (node (node (lf 18143888236565) (lf 12080119860) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111478853765) (lf 131956697071716) (lf 117111478853765) (lf 117111478853765)) (node (lf 57181383442468) (lf 936825695286984716) (lf 57181383442468) (lf 57181383442468)) (node (lf 3219847) (lf 855775192826560548) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 1026930672914726923) (lf 909828291207708714) (lf 1409392645)) (node (lf 12416589961) (lf 9150611983537613340730) (lf 12416589961) (lf 12416589961)) (node (lf 8634058124478226456714) (lf 7453178234893030866952) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140203907735727) (lf 8781587009179482718228) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1187975) (lf 1117021359777448042) (lf 114361558171728) (lf 1187975)) (node (lf 62126769446957) (lf 9150539933640156676168) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839167571) (lf 7305793433487435923464) (lf 5839167571) (lf 5839167571)) (node (lf 136905708208312) (lf 7969903249436533407766) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 117110136283269) (lf 7379508371979579588652) (lf 999917871512141912) (lf 117110136283269)) (node (lf 105015844126878) (lf 139652204838996) (lf 105015844126878) (lf 105015844126878)) (node (lf 14698504347) (lf 7010483400919983849484) (lf 14698504347) (lf 14698504347)) (node (lf 3244331) (lf 7010555469509138186272) (lf 3244331) (lf 3244331))) (node (node (lf 1302559) (lf 116560312827956) (lf 1302559) (lf 1302559)) (node (lf 56630151012419) (lf 9150639028225121796196) (lf 56630151012419) (lf 56630151012419)) (node (lf 4353927054535982596134) (lf 5903651739295679725588) (lf 4353927054535982596134) (lf 4353927054535982596134)) (node (lf 1053928084040663068) (lf 111063023042596) (lf 1053928084040663068) (lf 1053928084040663068)))) (node (node (node (lf 1122439) (lf 14227767307) (lf 8781559999676346351658) (lf 1122439)) (node (lf 90068884532267569981440010) (lf 1144024264971190336) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027432133) (lf 747672307484622856) (lf 14027432133) (lf 14027432133)) (node (lf 62129856716849) (lf 720658410730946582) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214731789) (lf 102265050841116) (lf 8781541996272953114686) (lf 2214731789)) (node (lf 3557187603) (lf 136352864600136) (lf 3557187603) (lf 3557187603)) (node (lf 48384216547348) (lf 8781559980984648679432) (lf 48384216547348) (lf 48384216547348)) (node (lf 1148553160883421374) (lf 7305631313796454940698) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2214780949) (lf 109962706092076) (lf 2214780949) (lf 2214780949)) (node (lf 5570650179) (lf 1117012562409111638) (lf 5570650179) (lf 5570650179)) (node (lf 12913288357382309134366) (lf 7453232280287582666764) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3162439) (lf 101165808025632) (lf 3162439) (lf 3162439))) (node (node (lf 12819095707) (lf 131953475846196) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453701) (lf 6124949611188743929864) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273498697) (lf 7010483405318030360596) (lf 57731273498697) (lf 57731273498697)) (node (lf 98965375156276) (lf 999907975236206628) (lf 98965375156276) (lf 98965375156276)))) (node (node (node (lf 1269899) (lf 14630871130) (lf 8191246178216592326704) (lf 1269899)) (node (lf 26941055131661) (lf 136347495612480) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 8191102041038283653128) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 7305676347593705472022) (lf 679987) (lf 679987))) (node (node (lf 11879587985) (lf 9150503880653881835548) (lf 7969885260326791331908) (lf 11879587985)) (node (lf 4228276263) (lf 9150539935839179931724) (lf 4228276263) (lf 4228276263)) (node (lf 52232641470535) (lf 7231790286609372577804) (lf 52232641470535) (lf 52232641470535)) (node (lf 3244301) (lf 999900282681540634) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957989897477251082) (lf 136350985551916) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55531042054213) (lf 1144050653250650198) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181459491) (lf 1071957875780075532) (lf 7181459491) (lf 7181459491)) (node (lf 3244383) (lf 891800694129475616) (lf 3244383) (lf 3244383))) (node (node (lf 88521290514576) (lf 12482773050) (lf 88521290514576) (lf 88521290514576)) (node (lf 57730333810761) (lf 7231790284410349322248) (lf 57730333810761) (lf 57730333810761)) (node (lf 60480320978986) (lf 6494019607249497178132) (lf 60480320978986) (lf 60480320978986)) (node (lf 1080962875944468532) (lf 909828290939273254) (lf 1080962875944468532) (lf 1080962875944468532)))))))
set_option maxRecDepth 524288 in
private def p36982 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7e4950c077033a06d40bd81091b694a7e07380bb24f211e475e8eb10ad63aac01e806b07fa3b0a94ec077030205fc0838005021206746da805102820bbc733827d044d0f6e341861086ef0ddc1ed8ff71fe631ec7788d5f052e01e418880e7006e09fc12e87430f061c0c047819d03424a460fe8f2a87b70c049488e4a877301941ed4377a01a41b4780904919663a846c2805b052a01dc10780e70392043401b827f04b6481c39f873d0e8616b43cd879f0f061b9c37a87090e921c0c009806b01760b1404983770772125c86490d50ad6438294dc1812533489c12f529783b615ba94ac6310db94a4e1808e4aa44f489c38c5291839601dc02d82a106023a1c6108e811a32039c188820f006e09fc12f873f0e7a1d0c3cd879f0f061bd438487490e0601ac05d82c50586023c04981f107ba11a432c8497088a395c75e810109694a3e7ff83011d291dc63aa87708e271e74389528d80ea03841418041011d4a2e3cd879f0e561cd43a48229045e4a262ed82c4a50f00bc1d9528580fe0784938528383ae055a940c1d701b1480e1f49202a427484c12f515b8102456a8b1c04f22c549fe1598656a39b02ec32f91cca4fb0a0c07091d0a4f7016c117527981de11bc05d470d8e1a02ea93bc10324eb120406c5273898a4572938c10324df120c06c48d7866a235a936c2cd01b149ae32f849ca4d31d7c37852678e2a1d82932c19d03f1498e13d82c2a48b0d7492252618206497292fc7610ed71e7c3b5525d81020a9c06c443f810610fa92dc0f501b1496602b80bb0e0e1e74378806b000e4752169c2d301b1110e0418442a4af018c15480d8a4ab0d2c47252538d4a1a02928c0370125493e07384730dd14936235805706ba0fac1e1524b81ce11e42dc86e8a4931dcc24e47118e2202ea923c0bb0e0e1e74378806aa48b17ec217523d8182031c91e5243a41a1dda374c3f100ae1ba2920c27d058548fe38380ba92b3251419b8958a39b473416351d5a3aa08ba91ec461014148ee1a582c68ea71e543a951df802602ec8ef86e4a4731e0c3a15237822248ca91ac2ad0cad48ce03081e502b11d6e3cd875aa463044490d47678eaa1d9a917c7090175478618880bb23c205ea8b6c0bb093e45b4383522d855a19aa915d20d0dfd09661888258a45301e412c52278f2a1d02912c7790eaa1c124e1c08f12131d0c3c1870291a724244e1812d11a52426095812f1211488e260851d09bd1c3e38780baa3270b74179473b8e76464c161522185c20cdc18b51e781e6479a90fc48501b1487607886eca397030406391caa43701840f18156a43303e40fc521785ba0bc290ac25b242702ec8ef873ca4231e7439d520f8f361cd2906c79b0de9482e0808200a3db1cf48f682c4a41301348c546fd8f3e1bf28e7d1cf0589481e03c805b041e47f412d8733240b1e7c39e51e980b647f239bc1c1034202ec04887070f3a1bea398c0e105060b12376c07d0096027a371c7310e6e1b8c37686f10eca47a2385c70b01751ba605d87070e161b8c37486f10ec647a68f4806aa40702ec1e1870b24031e6c3b151ff8e6e1e0c3b251fd841e08ba8fdc1e323f301840ae51f7836a07e28fac35d0a060f228f9c0d9004e05628f8c08f058647be37e91ed8f3e1d228f5c08308fe03623a6c6ed0e9947a600483c2a3cf01f40da91caa3cb1e5438c51dba3b61cc28f1c79d0e611c563cf87148ebf1e743af51e18e2a477e3cf8708832f01fc0cb51dd8222055a8edc79d0de1474e04091d2a3b31bb439b51d78aee17f28eac73701761bb438751d3856209d20cdc07f0232066a8e8c2c3239f02ec8e6c7470f3a1c1a8e5c051013d47262788146a38f1a6c36551c580fe066a1a1c6930d650d061a180d30681470e31b86d8a383084c10a868e9d773aec73985b31d7146fe29086baa37b05dc0d351bb8d261b328dcc2bb069d46de25f84dea36b035c2b751b38d3e1b328d8c4c50a6946be249866aa35b054c18351ab82ce0c1a8d4c6a70db1469e090811f0d1d4696192832705d209ca8d1c02d005e164a8d0c219056609ca8cfc2b104e107d616081f506a512ee1578272896312c406284baa33b1a7c19a8304a33712fc26e5199803200bc1d6516986d245a258ec083090e0da42214b1996322c742ed85e716452c7659385dd16412c6658f8b1d0bc22c628cbd19719c20fa46675197a31a33941f68ccca32b0b1439891938f3a1d1a8c8c0c1018a15a28c7c0c501aa07ea8c6c3ff07ce334a1e9c06507a5462e02f80f900e1462617182f6a30f032c0688032a30b019424383d2a3071a9c2b3518180be040420c8070a2ff19ac33982ad22fb124406c517b822e13528bcc48322ef076c2b446c18d521b028bac0f903ae07ea8b9c0f900be105c038477b8f3a1dea101c111028507f610180c103f945c624184b8a2df03fc16b516d8f3a1dca8b5c2ad0ca945a604184870875459e0ed81faa2c3020c1b191608ad71204032840706c20f522b3c56b01aa159a8afc48122bd459602f8481081e0f528b1c05f01fa1054038516188aa11fc21d515f881e12e28aec4270a65456e1598274a2b308441385157884e14e28aac5cb2291454e34b85170d6945460908194a29f2cec2878b66a29b1a6435a44cf899a133c0194667857e199a8a5c2e1065e0c528a4c211055e08da8a3c4991629) (ReplayFast.packedGroup 6 0x56e14b89c302b63bc46978ef31dc201d413f820f2565056e12e815b0e6a322a0adc29700c2083c958815a84bb01dc14b8ff318f63cac6af831101ce068401b827f04b947760eb822f80c247720abc377045e3be47fb903900ee072c18882a1041e097c3a187830e36055c3a8cf450e421bd4703472180ee04240cf817a82af01840eb8157020e1c82117c15d06ee08bc64589c30e6b3ce40b586f51c011c662c780328deb044430fc06102b508be0ae83770e320184932822f187e3b840b592631b9d08be030861f24c608ba30fc29700f2083c188825f0e7a1e7c384873f0f361cd437a86e70396016c0848763033e31540738039017647f4009806b08d216b41aa83bb07ba0f547bb422f852e01e4107831104be1cf43cf87510e921c2439f879b0e6a072c02d806118063794073834b017647f491d833908d216b432c861f0d8a38dc32a80c301a608bc0ab526580c231ec795816b1bf6498e088815a8e4303cc93287628e33270c1bb470781e607ea117c10700320c4403c829700fa097c3b1873d033a1e7c04f874924c505761bb822f1df23fdc81c807703960c44150820f04be1d0c3c1871b02ba35c431186ed1e8a037c0d092ab05023ed2376c0612505188e03b8107022205ec0d18e0682bb40e41508077041e0c4412f873d0f3e1c2439f879b0e6a072c3118f45009603c402d806100e247f484385b920f2103c84180ed017611bc84281e502b9188e03081d70e32055c0ce81070ec508be1bb82970c461c8477980770396270c79c80eb069608bc6b281a10e0e00d437647079aca3bcc03b805b00c21c1c088815701820794038905b1f520efc93e47079aca380401f8f391de6068407580770ddb47c41418fa8845f3ce41a58ef303960a5c02580f11e7203ac779807700b60184038822f0222055c0f2905b204606741df80bb0e0e1e7438f81f6877f11bc23c9057081e4152117c04b00c23ea4103905d01e201c403e8f3901d63bcc03b8e0102120114117827b0dda154c051422f80b60b0c8e8874b0f361b9c3958735002608a411783bf0b3641542059052a517016c39f928b0e791c8614b8079041e270c39092991a5e3b8413f92b384b61cf43cf874925494ac608381110ec64abe95781a1033e340a957cd450346379294cc20f25220a5c03c831104be1cf43cf87490e7e1e6c39592a51a8a038495581a3253201346f252ab80f20c4412f87430f061c0c3b18005011d4a9614b92a4a53306746a281a31bca04440a082ef1e36010411347218e42083c03c82971dd609f494c825a8e43083c03c829703960c4412f92ab0e7a1e7c390820f253209f478d80eb255b0d2c0fb52ab81e2083c0ce86ed04f64a62954cf57033e383a952c0eb06960b0a94cc73d0f3e1d2439f879b0e6a012c078805b052e0184038822f253203bc0758f8325473e2420785b91eed4a6614b82c3058a0d2c7c485b90cc23ddc2078f82a527096c3a187830e064994047529184fe09f46aa49c380c2075c0ae476380f2072c188929902f51c6607c87628c470a5c7f98ef103960c443118f2b069603ac188829700f23e84104827d0e76097a311c06103ae055c083862284bb270c12e4623a2ea01e438c437786ee188c806906d1e024124750829500ee083c9488f6101d64a4c950cd8504fe068412d87430f061c0c04780411f914a4e78092911ec24a7c02580f1052a017c903816700e2438c208929321cd4a7e13e8fc8a52301dc9488d851f920a5403b820f04fe096c39e879f0e921cfc3cd872b01c2010490382c50452176c873529181f20a5402f804b25223f2403890e701de09f48709207081e4a4e2dc90d4a523012c07c820f052a017c7e4807121ce09f490385b904b6435439e840f0f3e43843a486610589188e3118ff706023a1a311c62325264a4414b8079041e0c047258d190622097c39f873d0f361e7c39587350e9209fc070820f00b6399c02091fd058a08a42ed8ec2a5270a5c7f98ef11cea357c03c81cb0622016408680e104fe097439e87430f3e1e0c384871b017605ec0ce81a103463cac6fd80f9241207e40ed902524f211e4920d021081e4062311c62324824a461808e80a4834a4c1078079052e0c4412f873f0e7a1d0c3cd879f0f061cd43a4871b248203bc180820f00b6012c078829700be3af40388ec3081e08bc2dc8eb0a4830c440e5829706024a4472b8e6706964902948d2a1204703c43b1c2870dd9188e02580f100be3fcc7788e7500b2188c05680ef01d64084795918120464a4439f879b0ec601c48b183dd081e405c80c84fd06ae0f02948c31100f20a5c95146239cea04340e58ff3062201e414b86230e3306740bd87190f2a1d04951462381e20a5c37692a504f61cf43cf874905860d2c948437786ee188c6598ea102ca05847b08e15253b06d40fe529b80ee4a6a311c3770c463fdc7f98c7b1de239d403c83110396043494e817b253e4a9e0ce81fca54b01e4951c25f04123e8294ec31100f20a5c94e529f82ca3caa94ec7190f2a1d0412e816502c209ec79591e71bf5188e1bb805b05420c047258e8718423a0403b81cb01ce0c44107825f0e7e1cf43a1879b0f3e1e0c37a872b0e6a1c243a487510e3608bc05d85ad08d24a74297929f1d824a8c72b834b24760ce432c86230d8a3b1432a80d30ad94a8e0e580f303b6)) (q (ReplayFast.packedGroup 6 0x49de033815ca0470ae432a4ccb999649da0aec0bb02ae056c0ae9023048949de387923904b6337e13d81bb013d332e234846f08da11c466d8ccb19be493e0f38065249d408e0dd9022a25f11bc23c8ebd222e059c208912e862709f48f6415d82ba03040788c0302be4af20aec20f0526057412d827d06251c8695f833e82bb0574601815f23f630820aec32d009601c40ae83139be6057c8fd8e6682bb0a4c39f920f23d2083c351874123ca03ac13e91ed02ba057c3908313060d492e93b809ea4830d841dc415b82ae083c03c80bb065a056c073924b253e492c0ad815701764a4406181012596039c107829300f20cb4918924103b2083c68c81c9021a4a4c12f874123ca4a9c0bd52cb83b2083c14992c92596340c0b091f91a314b2e37886fb01ce09fc01b8799011e47b403581a3093238ba964c20f24224b1e12f9293861e0cfa948cfe5017549e6073829300f209fc01b9292a497056c07381570176492c9638de524f2030c06080f71f0648c472b81c9252209f478d5291841e016c149807904b647b4902865f245e4a441a35279a49602ec0ab815b258e37940dd805101ce083c149809f04f63c6c12d803b24f14b1e0b091fb1cad4b162d683b8a5871b542b8522782f6489c12f52a39f0611c4948c46f1f161b547c34d9ba41a01aa6c7c48f06c20f520adc15701764a8c0ad80ef01c22fac6cd91631b1e083c14992911aaa096c024873f0e5608a42cd8d9c82b70cb40ad52c1a1721e5a7f1cfe300e14a8e0ab829324963154078804b00e20f7495180ad01de3e0c8b1840f1eda3e247bb83570b7247c48f452a381e2083c78d8f8904fa1e5c8f692a30cc23e0a95fc2b90dad42e685c85b921594af68fc8c20a497492c05d52bb841e01e485a92b99c1e42e474a81c902c642dc20890ad0b724ade23691a0a56b16e4959c35707854a8e02592a300e14aae24083b8a543035c19f529f9a8a490613f92409fc7083c94891ed0526096c3cb8fe3248a367494586610092366c8b18d8ea5330ae4941c48f01b1056e107835100f240940ad827f1aa949f62548672a3db0a4c8f6825aa4f34a2c7c452778aa6028a932c7730935498e36a856ea4a31b5415c8346a49f0ae406c524b81e63f960ec82009fc73f9433085b91fc6103c7ed415d9c6a19842dc8e2f081e38920abc15d1e5602ec0ab8c7b02d637ec91881651ce9055e0ae8f2b01d60a4c05d81571abe09fc0d08fa1248b01041049017811e242412d41579e56012c07880eb038201c480b81571bf5409603c827d0412056a0abc0f100fa0a4c03c92311f42409c73a827d0412016412d92050e9248bc16281570cc2079c8109025081e11e480c501781d60a4c7d0902704fa0824022825b0e7e4814395874904520b142cd901682bb02ec0ae9244a02f198480b5245865a357c7d080e104fe07ac03c820924830d440ad436786ce0d94347523f839a1e420aec15d18f602ec0ec923f04ba37ea91fc1d902c247e473a415d8176076412e815d1bf548f6395873e82bb017c079807d03b20a4c7d0902704fa0824022815d04b61cfc902872b0e9208a4162859b01de405e80b9163204148ee0d191f4a3ab0384020828323a9481e24c844ea3fb0f741ec51f582121d8a8f8d1ff0785056e149815aa3ab01d48f851a180b6475239bc0df0e6d467e03d924ea31b0a5492546e380ba1b8a3b1c29d0ec5096603c8258a30b11bc24f5173852e48ea3cfc07b24891e7623a91f48f37019493b479980ea49423cbc29b240d1e56200918c80d7015c035417b80ee05ea049c0750125096e03c825a82fb01dc0be418180ee06021e2c05d07890f0e02e83c2811f01d4047442b80f610aa1e0c05d07810f2602e83c8878f01741e3417f80ee05fa214c07b085110b603d842c812301d4048409580ea025212fc07904bd10be03d842e8dcf1e6c373478b8f361e2a395c79b0e551e463ce923e8dc31e74370478f8f3a1e423b4c79d0ed11d563aa87988f1b1d543c747858eaa1e123bcc7550ef11d763aa875c8f071e0c3cb47818f061e32396c7830e591d663ca87808e471e5439146e58f3e1b92394c79f0eb11bbe3cf872880271bbc00946eb8dd6004a373c6e700251b9637280128dc31b84009472183821c828afc053247945660ec9218a2ab1aa48df51518102468225dc08109754526040919e8ea303f48af4743820245c221dc0830875029e03e80a6814701f4051473d80c6455221ec083087911060418440846f018c11b4279810209e2138c08104e109ce040827284eb020413a473b8102456213bc08104ed0f5603283d480e3017c03840a180fa028204fc07d013d029603e80a482b301840ac473580fe45420cac07f0329064e03f8192833301fc0cc43d780ca0f5a1ecc06507b11c2635486ba8e0f0da48c24623809e45ca1bbc063229109760da870682bb1974330902920420ae490f415780be11a406c82b9205211c423d924081770ddc0ab900d20da3c04824829500ee083c4e18f6101d64a844e18f61017632cc0b586f51c29056e39d825a8177012c078906d13863d840758f01038241241078077052a016c030807123f2079487280bb0e121e7c39e929f04b502ee05d927908f2438420790d482af0ddc0ae815702b63be47fb90391ae201dc0e582a10622083c12f87430f061c6c31186ed0ea1) (q (ReplayFast.packedGroup 6 0x31ec97e8dfb01fe4a746af81fd033a3e847f2900c9f430a7412e8fa0a5ff11bc90952fd82c2270c73a51e180f20a748f0521380f20a741889212a5f7481412f52f9a3b649ea97bd1dd1a314bd613d85ad0f2d4bce947909aa2bf01f41fe83f11eda3ddc8af879aa49f067492752f186ce0eb2977c48107a94bb62cd905aa5d715440a352e9881a0f628fbc1d923ed4b9e06f8d78a5cb35e406f8f56a5c73d5c07690b4a32b47748ca52cda136083c96652e1847e4b7e65991f518054b76601819f18a94b6e31e86d6a5b31044038503f847e40fa96bc46f0f214b5603081e301b14b4e4e18e4aa5a348ac04852cda59a35e2967c20f1af24774966d23b1c1d4b2e32386d6a44f308491892b718060c3c0849226a58f068495fc25d18d14af62c185a2a56f078c155833ea53f18c430752918382072472b52898556076419f86ed2503046c19452798536083c03c805b0e1e48e49635277841e0724938c10d249f4a4c913521580be01e403e921d01b209ec2349214a48b30fc91ec23f1df5465611f928ea2fb426c10787630212383a8acc061250142b60e581c11ec141e606b84b2a0e7079c19f505f83b207e27dacfb51ffd417615581e724e13a1e0f38e86a0b7082412d923d0451415e050854f2073050c0a5811505ed409632a8653202f16243084ff786ae0f027f1c63301b13ed611f80949f5311e48d04f4582b200bc1e94ef986ce0ec2779c48d07713bc614a85b30cba189a743c2b922f9381e24683d89ae3160c308415d8b1217520adc0bb24623a5205dc20f00f2059c85b8411083242e485692b72169025605d815d012a40e40ad8d711fee0a6c77c8f450342037c7da825d850249120adc15b193209747038d55836e07f212ec1d902c247e4743415b83b2055e07c8200812b057405d815702b602540758ef3041e0a54697827f04b63bac020928b1e1d025604a825d02d6059470092311d01337e16e831484bb0a541078cdf006e097266fc16b1a0648c40b28d18878b1204842409581d602546b281a1078a01047d44495889a02421e2c29520ba3ea41038283011e1bfc381872b241e1d34114928924f5025666f80eb052a02545f5827f034249146344095800a00d410781c100ee03ac14a805b078a09fc0d0804304b6481491780eb04fe083c14a825b24721c0c04a91ed092a113a66fc20f052a09745f58cdf23f6346266fc295041e09740af8d03009a04341e2cd55041e07040758295204a07c49138fe3061e0c4e06180c1067d097607581a104fe405a0adc157052a057405d815b1de634bc770820f04fe03840ec825b0e7e48e4906870304ba30fc01b806b0f3247b424c927902023c3212ed1591dd60674922415b82ae0a5402d815d0176056c6b28f3901c2076412e8c8b0626076403b81c92416359401b9057078a1e443788cdf00d50f160ec846908e211bc82f926320b50c4e8fc8e8084bb038414a91591f52067410382830082023c37f87030e56483c3a6822924f60b142ed905c82af3bc40ab8ff282bb02ec189815d193209741e28f44a0ab12041e943c582d6059470392311d0d09761e2825d1d0e05847034497890212ca0aec3130176057464584971c02097482a8f38a0b301441df5055a46205947404cdf8806417212ec1d904b9125e24b816b1e71125e1e281611d010f160ec91f8877f03dc0dd84630141057618980bb078a41cc24b83c501d60efc05d815d20aa48c40b28ec32462014407b8cdf041e0a4c12d879723da1cfc2d685b90bc64834758806b0ad600f47554497a0b203cc18980bb20f2125c839508985c20c5a24bd05901e641e41df80bb092e0572842c36107a5125e0e080db041e016c842923102ca3af424b8e66a10f00c41d75085818205ac0b291f91b6941e60ad8ee0a0b30c4c05d83c520b241ce61f816b1b9e48c40b28e4aa0b30f141df80bb02ba416400c8051243605ac0b28db4892f0a4c03c827d0076096c8f6873f240a4834917849700d5416682a923120b205947615059a4620704075820f00b60a4c03c807d02ca3af4201866123da09ec0518445249211a4236847108de3ac4762924f1d8141560b5816523f636d21e2c3130176056c61f8ee103b209746e791f902c2392a189c313078a3fdc81c829b009603c4038916307ba103c83990871f6a41e42cd80490b720d5c3cb91e904f61ccc0518729088a0e1a1e2c313009603c48428ff3052a0f12829c2950b6619748ca927a878b01c48b183dd0832103c829905d1f52416482a80490b36081c2dc835724f61ccc39c87290ece1e341c483c50a1e17ca842c313009603c41df927700e2103c7878eeb1e1609f4841c5b90f2d0efe0ab8ef0862702ec1898ff7210601f402f80f1210a3be403b90390536016c025807107ba421c9488f45038203b41df827b014611143c89264a10b11bc84481e721090efe14d820f00b6096c3cb9205077e48bc0f3846f21094a460788fe4a11311a423880d9057242221dfc5b30b72422494c9078862702ec1898ff320ae03bc7798077052a016c02580f100be01f403883dd20ba3ea4330929104f6028c2228fe51e72070492483bf253e079c82d52498f22492294fc46908e2036415c905ea523081c14a82c50e961cac907927b0b72415420590530092166c1144313a4ee3bc4786820f01de3c3c77586610625) (ReplayFast.packedGroup 6 0x684048433984ba02546af80bb021e385419c81e51c621d0471b415d8caa0574329474182ca07940b88ebf041e0a6c188825f0e7e483c2418ec323d216b42dc92e91d611c662c88718867308bc24190ad0536083c718831104be1d048f287531c6e332c362833903e205fc775c52f0ad1332e241856e821f0a6c107805b00f2043c1558eeb018206fc0f181e71e02059475e8ccb1d821c3c3c892390ee6096c13d82d70cb23b0c20191849e0301e47c18f010e16483478d8f890076100c0354eeb821e3854775822f05564a4485c8165199649e285cc2ab1e0249e2775ce15246e043c14d820f25223bac84dc2ab24f13bae1558eeb02ca42e436a83469dd711a494882ab1cae4a8c08683450ae20c3c775410f9c2a1bd40874fc99f9211bc23c91169f9344c42369118821f385408780d5215a0a6c107805b1c620c44909825f0e7e48349078e3702ca3af42368eb123d23f242d6803d07720d847554fc9853647a403585ad23f93c2e0178115022e0ee4712c5c10b8e1a3a087c22f215a083c02d8e3124264654107829b1c620c4412f874123ca42b42ab8e251c6e07c43b1817f021e14ca71bc3011cad38c67b081651d41389614d820f00b60c44909825f08d21d043a983390d8a15ba70ace671c6e47ec733829b041e016c70a831104be1cfc9068f0b01a60794712810902d600e491d87631f1235140ce915f00d53896107829b1c2a0c4412f873f241e42b402d921308d2379471281711c6247a420685ad07b13c2e8568e15242611a418881031cce01847e4816b24763514785807d1f0e036423e82ad1f153f268568e15242611a41888e671bca05c47188f0b1c4a10347a24f0ba46615a40838eeb8a5e4a6a71bc05b041e0a6c73391fb1cce42b470a92131c6e0794775816b1e033e0c2378f869c6f11a473380611c6e05ac91d8f831a8a11c403e80f51f160ab406c4e3788d2399c0308e2f1dd611c471b9233055a009c92d92b09dd73c2c7174e159c2a05ac7b04e679cce395c0b58db49ccf05840b28de484bb02ec6af829b012a399c7e48dcf1dd63c040ec825c9dd70a6c12e830103ae392a12ec0ff03f206740da8d2f04ba3baa7e4c16125a539d626285089ccf025407f8fe5012a357c05d909b1f9203fc14d8e3301a606fc0eb81db1cce07f40ce81b51ce9399e14d820f00b60c44909825f0e7e483c1808ec11d8611f423c8ec51d6247a433485ad05ae15ac13d8eab1cce00f49764fc9812a357c05d909b1f92426c0ec82ab053603fc0fc819d036a48c493b912e9f930a6c107805b00f245f40df81d703b6485487090e508de1c3c91c825b04f6479c6c282811f914856107805b242646561808ccaa2fb03fc14d81f9033a06d473a829b041e1d8c08691dd225f346412e8e66a1733af42388ec4a13703fc7f28e33041e075c84d810902c23a849538762a13738541808db49c6703fc1004e259c2a38cc71281cb08f2484a841c0d304013c2e2378e3299973af42378ec08f2f04340b087631c2902ee6af829b041e02543cb80bb187e31540ad8c3f19960a6c84d83bf2105332e66b8f0b19660a6c66580f52105332e14d909b0382420c14d820f00b601e403e8ccaa1370144841d2c717d53c2e0e0820f00b6484c2378cdb060248dc610415b98aa070460192dd02be489c96f40bb9abe025405d923d01f63c2c026823f00e2103c0ad8f2aa0b7351478d8f891eee0a04841415b81f608fc0ad50579f123ddc7c385b91f5307347d44f2b8536083c85c909b23d20c4497d87329e170a6c11f8f0b05563cac07d804b00e2103c960827b014612a416b4fbf9c1e3d5c0b690b68177025411f8efb012a357c11f8fbf012a02ec6af415b809a01c414d8f570382056a05dc0bb037602ec11f90571f7f0a6c6bc8f571f7e068412e505781f6013411f9056817703ec91e823f01763c2c0de82ab00fa012c038829b041e01e485a8f572572070496a81e308d249e205dc0fb053608fc78582ab01763cae957928e81773c2c14d820f00b601e4025921d00e209ec12d92051eae070405d9215245e078c0f3912f1d813c2e954917c8f2f357c14d809501fe1e5c7958f0520b63c2a864c2ab05ad416e0ec81d719660c046104f059abe025490491631e0a06d47878fa1a32a4322787c0ff1fc93c1614d929d20be34bc7758f051e1e010414092ec9e5703fc1078f2b187e07f40ce8fe525bd3cae91e80ff03fa067411f8fe522f91e5e04a80ff1abe0a6c107805b1f421e5c61f8cd71e563c2e0fc819d036a4afc5f547979abe0a6c90492bb1dd63c3c94e8d2f00820a0482d87970b3616e4782840b1e154aee04a823f1abe0a6c82f819d036a4a3e6bc825d1f7d417e904823f01fe4a74947905f21930a6c6c28fc921ce0104140905b0f2e166c2dc90c908164352947d2cf251d3e8604a8d5f1f42329404a8d5f1f423bec04a8d5f1f4203fc95d8fe525994aee04a8d5f1f4203fc14d804b00e24c0495d5021a2fa357a7d0cfa11f6b08fc61f4fa19bf603fc107805b047e0804795c1bf03b2076c65992ff19b539d66c2825d1f9137ee66b823f2169357e7da8c7b1abe3cac0b581651bf61bd473a436b86da0dac3474d5f9f6a31ec04a8fa101d203748108d5f260641646fd530381fe058473a930183ae080297ec079053a484c38880110ece0f027d0c0951f6a)))) (q (q (ReplayFast.packedGroup 6 0x1f4040807f1a4a3b5c0d28dc490630cbc19b8830a57300dc6f2c4731bc94aa60418081253d3b6e03e807f1a5334a49548ddf034634fa694cd291db54ade1978350a563009c06381589a6306940cf8d309b93130426f4d299b92069469452a9833e068467e52a783463522951c05301454a7631291c6a537094c18a4217842e086434752918d1e0864194528f80f20a4c387528988e60d741e4925f085d4a0608184b6a4ef16ec1e3527180f611d43c8526f81c203ac5ed526981ea0a14051525b81fe076406c524f81fe076c06c5245891e0f62576c5eb0bce2bb2921c5e10bca1774572523d8aee168291dc3770489489e8af80d900fe0ca290ac449088e33fa909c2bf069d47f6683816919d90c2608080f31a090c0e1818679061147de13e9228a3eb17ec04a51e78a6210a28eec27f23b91d163aa8744a3bb023c4849228a32b172c11b5181a3ca1c04048517d839204340bd50b9808242e28bad2430939457e04082b101b144c637286f2a25f30ac2fd8c20a22f08241409228a1cb0a4c104827d04b5438623d85b1078542e62248283012642de8f782c4a15b077408cc11902b10ed624383b4a137077c18f82b1067d417e18f9148a0b717fc196824d0645415e129861920a140fe248916a829715d42cf4145829600640a250218c321b2a7dfc2b1068d3ed607b84b6876b0da41ea43ab875600741da4fa181ee028a7c5c6bb1f0f1a0c2d24f8585b60bc22d4c68b0b513d8617183288a77156429d4f57856e195a79cc51d0d693cae16d8335060d3c6e13483289e1b0e742d14f058b0e00ca781c6930d693c0626f86770d693bee2c3858500650b4e16582d29d8b18fc06c4ebf827a0bea758c2690c193a862c185a49d2b09a41914e678c6219aa726c6910d69392e2bb86009c93130429c4e3780b61d9490091d90e16002c93d4e3180fa03cc06c4e1586c210241e94e0f80a60282700ce0f03923802707ce0f1c9207447814e0f839e072c0e98e4c9c0307340e58ea49bf71bf43b04de586ba0fc46c2c3c324d201aa6bcc1db020249ba6afc03d01ce33661fe806a9807162430547979a8a11347b647638ec6315406e8d448ec7039406f8bea8ea7012c0504735855a19a42428650877f046437643398a861cd212ec0c50186408c0adc5890ca5043e32d85b10c4d02a608f82e30325025613e820923d901a604a80691fe640fc64580a91e7205ac0b28e010dea3a02054c0a9021e4774740410f815203fc180904903b202ee0db81f8815340fc6458e0102c23a0407f930080d302546af80bb01b602a407280e900d203740878f831a8a0a6c10790591dc2399c6f2815b1ec2486c94092b682b70424188876304be0674095873f0e563c6c113827b013e006430f410f821e34bc94e8dcf02c24c04725410f841e043c94e92f7021a08040fe81d9033a1d8c6c2410f841e4c0410081fd03b206743cb8db523ea3a82054c095248a02a405d8d5f012a043c0ad825d194a02ec06d8d5f009a01c4207833925ce416a19cc04d077d097611f8c5501be41645f5415b8536083c0ad823f04ba10647df425d81b601c402592e4821f02a405d809525c61d4c11f80ed19ad02a605d810f015230fc94e8f051a5e038c78640a9821e02a412e8f051949097604a8d5f021e02a471b81d9045e300a087c0a91df602a405d80db1abe043c12e9301067109767f28ca52302012c966410f812a300c94480a9194a300c8ba819d204102a604a8fb50152477404a80bb1abe02a40eb91fb04b902a660180bb0152036c6af829b041e02540878f051842043470a82ab03b2493c0fc410f840207f40ec810e980702ec04a8c0301da37ea601c0951d7e300c05d80db1abe38c404a4c0399b2025475f80bb0152036c6af829b041e02546018d7905563a540ec81f9033a49c26bccca501b635e4025807108223caa601ce0f1806076411f8e149807300c08480a901b60a6c107825d03f20aac9274cd98176357c04a8cd91d623afe3a98f569d63036c718ce311c6e07640fc81b51af342d40718d789c6f329482f9209036a3e82718c0db047e308466b80e317d647dc70ac3011965336619c8c031c1e058c11f8cd89c1f08fc6104c03847e300a3a9c23f18a9097606d820f04b90ce685b8e0f02c63a5212ec1f9021f067497040bb817609740878ee102d6373c0b286f51c95043e12e80bb1abe025470a810f06721d4c918829b041e01e49488e3101aa3c040b881651d7e3b047618eb1234216e42d98e369d6311f423c8e379d8a38dc7584f019c620354948829b041e01e472b8f8702d23e147c490571c6e3e2c23e85b3234138de20681030cd212e2718d2910556040c14d8e3102e2059475f8ec1259249e437d846908fa11e47628eb10cd21e6c20682d7096a01f413d84450f323462718d2910556040c14d820f00f2395c7c381691f0a49e482b846908fa1e6c2068f8b005619a41ea92f505ad1d4e91b81e705564a44718817102ca3afc93c8ccb0daa3b1423d87531d6138c60f38e57213605a47c2848303ce15bc36a8f8b08f63ddc3a9c40d0e0713bc2924339812a357c05d825d021e385419c87030dea07a23a0c03b00d51c0e11790ad02060a6c107805b1c620c44909825f08d248e43818e3702e2059475f8ec108fa11e47628eb1055a19a43cd840d00fa12d468c8445006e) (ReplayFast.packedGroup 6 0x4dee1ee80cf0a454db6355936ca6ef0f742914db186ba10a2616cbd917ee2f540d08bf497b32f645ed81a318592f660d2819f17b1361600987670791141e032805f19460fa465640078022001c6c240cf819e36c428592cd107221b4290885d097e1a9428340cf819a02fc10080cf26ee21b40a9937980ca018402f8c2907d2307a9bbc06500c2100c1f593759d7205947bf530380ca017c62e83e918a5451616d930ca25b05440a791de9bf737ec048503387d60fa46754f2f825e138a6d8d033019e3cbc6d8806500be339c1f591249b6336c435d4eb580ca01841f58eb502ca3dea797c0cf09263cbc41c5033819e124c8158f2f80ca017c2104e699072143443640cf9e5e36c406786ba98d739a463581651e3d40ae4368515107136c606880cd1b613cbe0678f2f00c23b2c4368e79019a02fc10081651f253cbe067886d1e5e39e403080cd017e08040b88e5c9e5f21b406781691cf30194030805f19ce309c27e8cd082b717540ad85d69bd740b427e8e789b631a9c2b74ca99952059c60c40cf81a203346d8856f019d377e0af8c189b5b377c0b2816b1b59377e6ee81611c9d1eee2a987ba9b77308c0af8c049067058474b40cf819a02fc10080cf1bd620cc2778dba9067377c03281651f2e3df41f8815310653b1e0b28f5c9bd7033c2924ddf80ca01847688eb707e220e26ddc06100be21d66138dbb18b5033e6d880d1019a02fc290856f10ea033c1008dde9b77057c60440cf819a03442b78f2f019e01840108015068e3b1c6f5816b225a36ea763c06100be309c1808cb89bbf018402f8c5b1bd6397243acec7019a36c4068856f1e5e0194031805f260a21d46ef902b0cd2092243ac0cd01a215bc03088749d8f03346d880d10ade01848198ec7260a21d698188749d8f36c406680d10ade148402f80bf00c2008400a9145184e3b1c25b82011cba05ac6dd936b8aa6050a8a2cdb1019a03442b785211bd60334068856f017e017c01080150402316c0af912d181137ae06680bf004200540b08165040237ac896c30b028d3cbe06680bf00c6018402f8c7f1cf205941008f2ea0670344067806500c616b432a902b206240742d89032a05740ac89585b3225940ae2dc85bb2289377e0328063227a44842dc902a9b6b0cd48d94db19b624c1c353830b00ca018c02f8021002a1fbc9b59375028e21746ef8db5025e225460486d50bad4dd635380d1017e0194030805f0a4221b441c81531846307c25c83bd26da22529b5c06300c2017c60992cd82a621b26efc06500be008400a814710ba04bc60085b9181536d6030805f004200540a3885d025e2fcc1808bfc9b634c1c18586a726d636c442e8021002a051c06680bf0402019403187ef025e378c6f68dd90b7222542eb806300c237ac6d38dd90daa0c046ef4db1a6ea008400a930706164dac0a380cd017e1a9c10080d100ca0184072883926ee22549b6816502d64dc46d98dbb1b7a104c25b85691b62111401e8de500d636d4379854508b21bf467692cd01214dde032806300c205940b58dab1b6616e46de5375a6d60f74292537386023da29b8c16502d636da9b5c0bf01a214849b5936f8a9e12ca9b6c06500c618dc2eb536b819a02fc100936d26d620e29b6c0611d9205947c7536b819a02fc100806500c20fc475981651ef14da62d482f6a6cf019403193658b0217529b1c12b25994d8614a91a08dc71b8c93d535f8d121a3410d535d86ae0f841e0535b840e4d66151927aa6af051c2a88140a6ab126c6cdcd9b0eed4d4e02580f100e14d4600e8025005600c426784f4a69f123c1ea534d8b12184a9a5c0d5018a08029a4c6430b12173a9a3c0c501861b5432b534588ba4d0e1b1843a8e370c4413f871b02f6001400791dc8e371c6c8f292390e020964003808ea68314c40c051dd8526477299fc05903a21c3a99ec3710d1d4cee02a83af076613c42105339823a05627d8cfb10c4d4cde245860306e210f28f9c06123e54cd604681aaa6671a9c35d53318c6e4cbe35586d6a65b1a5435852ab883e4aac211532b86fe4ca62bb859ca64f19dc26f532586fa17ac2ce532383b2457a990c6930d614c7e2c085a2a63b0b9c09c82faa6370e441d08032a50f00649435319866a0d4298bc053014d405e0418081202d4c5603e808105194c4e1ba84f4a623178435952f9a5f201aa1edc08301020f6a987c12d25914c36351857b0d01470e35591c2a6170cb436c530985c20cdc94d4d1b8aea1a0268bd3091a36111c68b53098892112c75653078d4e1af2982c6a90d794c0e0a98e9aa5ff179c35952fb8702167218cc2e106314bde28e914ca5eb18bc33652ed86ea169a6e3cddd1b8e068467d52eb825e0bca3e4c1530f914ba68a98872a5cf0b6c97152e585b60bca971c12b05e54b863158fb18f061c3a6a8cfb11aa14b7e1119216a5bb375c0d08cf2a5ab362c1408fd09f630a0413e8d6c9aa3354413f8fb08633094c18c52d38aee167a6edc2531b8b02046e292d30342068c6ed52d39b8a01f40408cf7033e34ea967c4270bf91fa6967812d02561fa2967c7a3025e1eb2966cda519da06846d351ad8d4a46b2964c4bf0a22137a7f9c027002e050a740c253084e412474083011fe54b1e2bb8253084e1802960c07d004e005c03f92eb03794afe03e808105154aee2ab85349b8b)) (q (ReplayFast.packedGroup 6 0x163c219860a8c9f078c1a3464d8c9a035c3274e2b84d20a1a711c61d0d95386e14b80ef0cc245b2432c053013d20ce3bb849a8f6701dc08681c923bd175e28885171679141e34a86b281a30b6c34040bf8b764d6205dc0611c36141c05d80bf07de0fc476640bf80c2017c61283ed185102ee030805f0a0e386c1ee80bb017e303c2eb8eac817f0f741f8806110ca175c72f40bb8a0e386c05d83e507d60fc405f806101a2117c75740d180c23b2205fc3dd07e20fac03080d1017e12cc76440bb8a0e386c1ee80d1017e009400a80bb09663ad441940bb8176141c030805f1c462f5c0d285530f65388e02f850700c2386c756805f00c20f747158e229d5b4de4611486580c20fac1f88ec8906701849ca83e507d63ab2283c0bb02c2141c05d8e1b02be0f7402f93a90926175c9cc83e318a11eee26084dc8a0f4c0c1ee88330a0e386c05d938702c213b4012801507620eb43dd93670d7214a23ddc06300be4e643dd85b918fa175c62347bb90ca04b43dd539980be33942eb8c5ca70f057c05d53038176057c981536b8e6649ea981c8331c3613b41f583dd004a00541d680cd017e154c0fd93029cd315140ca4d33a45248e49474c1989aa1a3a446c1a5033e34ca419c0bb02c202ec0b1805f1c3602ec1ee815f18b220cc66283df0bae3382419ce1b07ba39a49ce45078176017c70d83dd00c2141c60c83e507d63a4473488328a0f02ec0b0888d00be02ec0b083dd1cd2141c6534e2b81a202fc23084b29c370f7405d8e1b1c56175c0b0806500c24daa9c1c2bf06a5175e06880cd017e175c0fd4e799cf20fdc1fe91229c5702ec71581252706386a9b5ceb308063ae2715ce1b02d602ea70dc06500be02ec9c38c5300be01940308c9582be307a42bc1a510ad2ffe03c820f0dc9215e06f80908baf154c25940bb87ba034405f806500be175c42b8e2b1c364e6425980bb26d6300205dc3dd01a202fc25c806500c6018402f8479275e2ffc63b8c1d199202ec0e885030b7231449d88c950cd2174c44a53b18b720a540758e37079200340089360a75f0f7406880bf0966017c1f1936b18152236032805f11194e667158e1b00ca017c9d49399197d4ea69bf8cc907be33929cccccd07ea334a446c88d19454e56030805f183a0f7c611537f87d24e52711cc1d07c630a270dd39907ba386c1fe8e2310ae01949bf8e2ca733386c1fe83f71c46019489153978506024a70dce231c56019470d8e799cf243f270dc0651c56388c42b8e1b07ba4dfe06880bf09664dae277936a9c470fc41f28e2b00c2388c9bf81651d5d4dfe05d8f749c57215c71583dd004a005475ac4ed075938ae42b937f1d6a38ac9cb83f108be38f29cbc05f08be301275ace2b00be0fac1f48c0a9c57019402f8eb51c56389c9cc8c009c57215c1ee8e2aa723094c8a5538b8c3a40ae19a91c69c5713c47154eb587ba39a606880bf271538a60b28de29c431a5c35a485790ae0f7406880bf0966117c734902b00ca017c6038e2907ca3882734c3dd2722215e2eb8065272e02ec9ce93a910ae3ad488f485787ba01940308e6907f6100487e8eb309e613ec42b40bb819a02fc05d53ad87da0fe465f539780ca4e5c9d68e290802389a9d6c3ef07d638e29cbc06500be4e5c600539d80ca017c9d1939ca6ef4ddc87f840522054dde1fd9376a7570f941f883ef22214ea6032806100be333c60f84fb10d94e9e10791a0a74b0a6c88b53a387de0fc41f59138a74316cc9ad51e9853647a29cfc24d22954e768cb8ce900ca017c8cb83e719c91d263778748a737334c1f08cc8a71f333c66283e319d14e2619f8cb0a6ff13c49b5537b99ae112c5f64e798806440a715c025002a4dac1d645d7a6fe175a446ccad07c632822ebc5d71c560fac1f8888d27122252715c0cf114e017c73c88950bca38ac6744e79819e229c1ee80d1019a02fc032805f10da39e4289856f19d24db425c9196911b0ef443645d7819e229c032805f0bae223442e851926f6333c87f937787fa449a446d37f00ca017c4468e2b199d22362eb83dd01a202fc0328e2b21fe0fdc9b7911e8baf033c45385d700ca4e6c9c7888d0926033c453806500be217428c937727394e3e06788a707ba4e7c42e85190a460f7406788a700ca449c9c785e511294e7e2eb80cf114e4e6c032888d89e20e8c44685eb224e38ae0678e2b114d4e6e1ee80d1017e019402f8025002a12cc1d684f1273e4e6c9c68ccca73f0f7406880bf0966009400a83ad09e2019402f939da71a333a9cdc06500be1e529c6d38d0802100c893538da23e101489145d780ca017c9c68c010bae389c9ccc4031c59175e9c685d69c57144c43645d780ca38ac1ee80d1019a02fc71680cf114e12e42f285d711294e361ee80d1017e4e641f5938ca733017c1ee80cf205614ac6035397980e0f9c602539587c6330a9c9c5810b494e4606880bf0966153c9b5c021002a4daa39bc0770e6d4e261ee80d1017e0fbc89c913f271212e29c7c0d1019a02fc0329125223e175c25c538d87ca0fc471e8e232717117c259538981a203342ebd36d0add174e2eb86830ba54e1e06680bf04014e1674881651ea53b7e00683c89a5b34b476f81a31a8534b60d2819f1a5919e633f86790a094e0e03280611caa05846f15381886a182a9bfc3dd019e14aa9bec20726c1) (q (ReplayFast.packedGroup 6 0x50145568ad112be20dc41d842705b61a642608e4905e60bc48ae8681021204cc10e81cd0afa05ea375c5510dd5528e1ba85aa8dd72bf459e8ab716622ce434c84270d6a528c35941298aa253b40ce830f29de2c5456f8bb311522294a6b8b891756539c16d837b0d3e4574340842708a253540e6857f0afa00fc094817b82f6479437554efa9be453428c9405155a2b44213944f27262b62a76cafd167a2cfc55b8b311672109c34c86b50686528e1fc94a2a9d753642d354e986f61eeaa73cb1529ae2e248ab8baaa9cb5364a47801b00620eb42d354e38982455aa70c04f04894ed657e8b311672109c9da54df95c22e2ca6e85190f75537658b837b15c152f62c385852979536e34f86caa28b2e9ca6b9145175553663458587291d535e5c484c1167953562708b3ca9a727844d68519137d533e2dd9360a8cb52e419145138a265194a67451396562cf42898ab6a9a301fc014948ea99f2b7c2868b688d2b1a4c34a5409a91e502419454cd8912122ca2f54cb8af6185c2ff4533884e14caa64c5171391531e4e989b922ae2772a62c325064e0204a5c54c380fe020419354c1892245daa5fc0bd018e080496054bda97200cc0c2948ea977145c28f8ac2a40f481c5c454b985d20bac01954b7854e09caa5ad15316c552ce24886d8a963035c2b454af8646181434754ad86c610f2a55c2e90b0e1a3a903cbaf162a2b7c2139206a0b715ec312905b238d52a634b85130d694e662ac9398a94f17542e894a5891e0f4aa51c3ff089d14ee29d8b2aa94315643644533898a14caa4fc6150cc952761b18440a7bb4f74a09549b82a6343aa4cca87066a2e62a4bc58d0d1d525602880f5013d524e2ac8b68a9231314986548f86520c94158827296ef142c35a46958d2a1a5c5bb43ed87fe0fe41f690fc835304ac0d4548d8b0e1692a45c7070ba55226075937ca90f0aeca42c335069d4a7619a929ca8af515c1a75483868e0c8aa40c4c1097e2d7aa3fc48b087d51f63c18764a8f70e041bf8aae8b2f165c340547982ea09341945477a89e276aa3ac55916c151cea288ba0a8e3143c5b54f01825e3c02a37c273064551b622b866aa8d71a1c34585cea8d31e043b2546785aa19ca782c5ab0b4a0e9c78251b9865a46e2916d22d0ce548d633592350ce5519628785191585518e16a80d8a4db0b549365461895219aaa2fc6a70dad517626c82f28bfb1a9c36b86150bf9516e116945985b64672a2bc2bb0ce151562858708a8a71854a09545184463e12772c3811c9611441408ee4a67b0dbc99e544f8af618942fe51afa35e113aa26c6bd289708e433654498e56089a9ecd3d904e5511e15d8286a88b146435a532d8bba4cb2a21c2d1050d510607b80a0a793142c9e4543f86e2164aa1ec32d069d50ee98d85aaa873092ca1bc753051d50d6a05843ca7d311fc9f45433810a0a3a9e3d3c709c150c61c084e2a85f0cd45e2542d897e50ae1c084dca8530da4243843ca7534ea436d542785b613143405425866a1b32a11c0bb107114ce2ac8532a8431a74a0fc5590d99507606a8346a83719d4300541989560362a0bc12f24455056168828ea8271a7ca08c3350d95503e017801d028d4ed69da8600a81b1aac2ec540b86e24ffa9ecc2a727b1502610c85a4a80f17841a154058a322b6aa01c399263d4bb697684dca8032ce449193e513b94ffe1b185a2a7fb179c35b53fb873216aa5b2c55916c92d462ba85db0b392d265a48b50a7f3149436153f78d52173a9fac23f051d2d2630e8b48a7e70cd44ce53f18c3218944f653ef8a1a27228cbc6a725b51e568cb8794a7db15645b153eb81de49229f4c48b0cdd2d3e30b8b4e945f0ccc51753e78a1e38829f2c13125c94f8e30e91c6a7c3075406c53df8bce0d0a9eec6150cd923de47c85e711ed4f6e09884e2a7b30acc33653d784220abc13c53d5881a174a9e9c6a70db54f460898148a79f07540ff53cd85a219ca9e5c2cf051d4f2626f93c78cfe0bca9e2c2b30ca54f0e25f930ca6ab03a49aa471b852e1c6a8f0c1cb23c14f062ee8506a3bb03848ee53ab88de157a087c47b021d3c2e2478f0a95e3124c578539780824e5a5ffc05b17fd4dfe1f8937ea6ef4eac9bb5341839a4d0293bc47b24ed2bb62ee8aec892b038c24a525b8556496a29dc4c50a75096614e8258a30b03b48c2517381d645ca3cfc4730f3d1e7602e879ca60711ac9814eb583c23ad29dfc1e11cd1215e01f8856a4df039c93753bd8bb6052a8cac2b7232949460f392508f3303743cc515185c60c8a19cc1e10671181630291508e770abc39d53bb84e60acc1538670a77308fc33853b78b76001a9dac67b0a714ece15980d8a763123470a53af806208da9d4c68706454e8e35d85cf091a38542d3539d825e4b229ccc69d0d914e5634286baa71b1a2c2ea538785c60c929bcc0f701494a9613e92a48dc7122c15986070ca1001e00386e2a54f12440f392c29dcb0e0491e488d911a4a9c7724af38bd2178c2f68bb895e30fac73c4aeb95d62bc430b8af295d7187430c8aeaa32f4de48cb4795a6f233943ca8ce8a6f34e8c9c65367969a0e045914aef8bb617a42f38aeea4872b9c9218ae28ea703c43a94203809a080a9acc58d00654c0e1ac84470851477e19483488977084425d438780920fd42cd83869d6b12242a2856c9d5b) (ReplayFast.packedGroup 6 0xcdc5035507a63a0bec1728032aa0b2c5c2138b8a949329243128a44aa0704f417e54f1a9ea53c2a7fd4ff1d45419e84f906706963d6aa80cb2b0ab22cc2a7fc161196d53f6356868e93f70cdc4fd54fb822a045c34754f9840206f2a7bc33327c54ffe2a6855304d2160c308860d09164ffc21d54f1a9e229caa7ac51d0a2e29a2a79cb570a222deaa78c51114fd53be28e851712cd53b64b5851112e553ae06180c1068d53a61b083d6a9cf177c5e454e5884e2c1aa71c2ab068d0626260818895630e0455854d593222aa49098bd2a8e303142b85427866a484aa0dc33d03060c92558c37f15612aae1c08aaaa7470cec31f86d895570dfc555497b8bb6185c4bd53598a2e2d8297bc689099a529a95dc58b26b13efe28e8517165525b62ac896c9c9751c459f41298aa204a24c7d451131d34ce1a382b9056a174a263c30302be059c26f4129898e04a46998b3527ce2d82699c4c7008a04a45d04b85a44a126a589c637266219b482e866a92f74b4c332827d2831222e1498d32898f222c9d1897b098e4f9ca28896c898f222c9d184c712f701145d58b6913c212fc2bb94d292eb18dca30488f85aa12bc338488b8a9a0114445855325ee2eac5c4897f1dca2c52445c54d05c62ce45958b31098a154c4ba8afc8bfb120c2b440458bfa04a40228551166901162fe81290aa62c3c4bc8a89173a223c445819d061e15345c0842712f613047df89d905b63e14179827d283601124bdc4c112f639244ec497b869e0cb419a9387174605d495d93d28bfb17f44bd8b1328a22772589c5fd151a45745d68553162615345c28e4b0aa22ce2725c4c107021eec270816d263125d62138e4a8bfb3efc2fe854d0aee509ca6a94e312ea20dc4b654e38a9a3efc2bb85fd284e5354a2889d3106e2722a6ad4d5130151e629089ac9c9714e4a3c8e4aa9ab51444f1542795262a0c53c899f0d3a509a929cb010ab22c5a41bc5591b6917f62a68577106e05d40c194d9063a154c2a8925322ba5354a2889d30bfa26e2a6fc521266553669e994170ad15356a6c8940a74753544df525396624e8c57e48378aa21a9c2a68577106e0b64171925329aa0bc411194d992ea25b426094d2a9ab51444b4525393a627244df84c124a5534e16d9252a9a3109c72554c785d6523a772c4271dc952f609e82f8a8ef0cb4909545d86161afaa2ad35304894a46948948ea88b088c96954198aee17faa0bd1a909224f4aa04c2d70489501624485688947128ca0c528380ca4a0a26ac03109a94ed6213844ea747109c72594790bf9488e16d84c524a545761859306906f523c194802d106d29de1b583b8906f00c426a82168c030e0499441298a9a04a228dc51b0a222b0a0c4c4bf14ed04a6094915d0c024ccc28581890aa2274c41b89bea40f0354259515d85c650240d982fa96174a0408180d705ad226e2c093a290f7047430f484b82020804110c0d5096d04a62a982210d5e04a4171855122ba502442e884b10f62c2c44d4533824a488a110c1890442274c7df8b888443154c1108129114e4572110c5510a6606247df89bf098208827dfc2e31f7d457617194d122ae52f42d24fbf86160bda556c0c1138d14ee23f843e8a67154c299812905c615445568b39167e2cc457e842729ca05d429d4aad8a6645747df8aad17562c4c56d940529d13efe5688fbf17114576a6f8bb2955b1544299812905c62ab4a72817529c62c547dfc69328892ab655694e5161705d4a7145338aa614cc0c4855113722bf458b8b0b05c61304a728b0102ea156429a4533831215447df915d16562ce459f8533166145768ae8ad106f6146c8a2515d898245741bd851b09b9457656d8ae1158615648ae515782760bea8a2c2e309c6049417d4fbf93c626b44ee89bf13a60dec21387bb28aa51da0c4c2ef03113c0629293329c930b6c97545fd884e455c29b867b0aae17f25b2c61928252d7634386bc938f0ca47df83249153185c452c2bf0cc913261ba84dc8313062430093330a16154c2a8854d099205d445288a905b60bcc17885ab06ea04bc4b48b31276a109c140845091532bf441b8b0a914b2ce45c28837a9461eea0c4c189099353642d24189831205d42a88553099220dc45288a913674e745ae48a98982455c29a85591601229658b94e3171520ee1538322906f2cc457e9157098a2caa264cb39170a2eb426084c88dd703142b746018a9a04a227cc489087904a609489e1025213e22bfc3750f7513e62a889bf098f4f9c4e442218fde1fcca638175281216ac17482eb263505ee31e84a70cd504a62a9812902f62e2210ed45d261905ee263857f175613040ce830f162a22a4452897f22ba3e1416d8221043a0bcc5b484f902f515fe26387bb06ea1544a73817529d5131e2a88b3c825304a4263457d8a3a3c02263c55116624f9c5ae41298aa604a4a0b84c689932d9429a40459f0a011416d80d10afe05ea263c55107ba06742ca830f10be216c4b48b3915fa109c16d869905e60bc4110821d02f619ec26384c90c021b841408757071211420bdd15d0d02455c0e6857d021205ea094c55302521544a6986eb137626cc4e394e913ad1bae094855129a64532094c553025104ce1bd84dc82530c3c0ce855102521bac0998b1515be535c5c48bab228a0dec8ae92070aae4cc2099d14d0a32))))) (q (q (q (ReplayFast.packedGroup 6 0x162435585d0a617185498555db8c82173a843c01b210d576602880a69137226ca2f556d892255b2aebc3dd2975575618682429acf07846b355d386520bd41758146a3ab0d2c14b91d4aba3179c495555fa8be41748d4404b8096557aa9fc33705c20c529dfc6190bfd4ede134832706461a2c08f93bf0c213b662c4953e9a4f4edc76c8d268af30a0c00880090e661bf43779397045215e41bc859cab9f18bc60155cd81020accab953b7834a349a8ffd0990b723fe289bcb750a222d3288ec5b92b313bd68ff91e8954301e403b8ef494072a8419b8a02942311ec9db4a0b84a6282c2138a10a0530a042258962a04f037403550198c9a194424886da9dbb0acc13c4de389020f626f0c37d0b3929f6183867f0a1128be53e8a2f16f9374e6e99027223616ec89b4dd39ba640642d890289ba716e42d9911c9a5734ac0d1819f1a8134ae69581a51db9370e6e18d009a7b34f467a4dcd9a0e374c0d08de89b97372c0d08de09b87378c0d08dcc9a7b370c0d08dd89a4f34f40cf8d269db3068c76c55cb9bda342c0d08dd4ab9306940d18ee6ab8f22c43ee822310013a263dc87cf05023712654cca902e2059474c4c9d993a05c40b28e88993b305c0b38c9cab8b00b40a055c380560ebaae0c10d02f956fe10b8270ab7b12242a29342995714c465555bb89124d0a6dec1651b7956e62978194ab6f085c8a455b58b72001aad9c2a10f2152b623f94acab570064ad555b183ca47e26d2cda502ca2fd28e6c299239956be0a98b06ab5b054c4b955ab805e0ebaad4ccfd19da569e1808cf4ab4b057c67d51d180f20a4c13e91d0ab471d7438248f591ea17a4499530181f24c02ad0c04d028d567e8fc861f01820064038559d890e0da41dc559b8b664d6c39c878d0be1566671b83c32b2f0034acac0112341564e54981f112514dae1f3849a97ff2ffc9b55591a6a60902ac7c50b22995636235849cab170c2cac4cb5d05ed561e244843aa9db53bca7655858b121742ac1c92722a62442935c37704853ed6077846f23a1116622c8fb49b0b09b41308128816703bc93540af817202cc0578d84a48f015c92354d3888e0e1a9aec46d09fa4d72a11c081055e0362966c47306ba0f028f8c27504e2086430544db86ae0f8426d8384a263181c9e24ec78b0618326d9c6310cd936ae318860c915b400c180909e914f1624758489582c205ac72e486d88f6081c8f8485d9d363b1c65548398c0e10f218bc2dd062d208e1f2910c802b005443647ef82c2057c62e4015802a454c45344ff8a9215a205dd13100d50056032806300c2008400a80cf0176508c43692cd1ce613dc73b852110ba13fc18587ef028e04bc6d544ffa59a018c0308e6d01774b3405d87ef061601940308e9d1d2616e4982889481770bbc27f80bb10721484999882289ff1fbc010801510ba051c09784fe9047208c79588ac89ff033c032806300c236f46d985b9112a1aa42ea857310da13fca69558185c20cbc182557fa8320934143557d873a4c7a7e4c5571f914e5e0709396a25b016489652fd83964bf2945c2952515226e354889aa3e316ec8f880beaaf70b44125519980aa46640a155798d4e1b5c15c93d2aaef013403855759626470aab9c101243d45f638a917c9d8b18f47625571898255be09684deaadb0ab4927556b81860314329540b81a6035432945d98c1a1cec2ec5113a226169434582fb027a154ca0551138aa6444a9c7d377271d55a689f912507e2339aa7cc07f00fa02f406394f8aacf0cbc1a75565847e1e52ab1c6850d0e048aab0c3a70b55557e07880a2aabb16141ca85a2aab7038438d43ad875a16aa95cc0dd257155661d485aaa227154488955578a3e20f2889d1130b555556063856eaaa71724347554181ae0adcaa5553788fe12ca889d1131d424e4ca9b5113aa820eb688983acaa830b3400d804f272608dc18682469fdb3f34aa08fecaaa318bc31d8278aa9f030c841554d80aa051aa97d52f1551552e2598670aa9300cc0c294c485970a3414782cb04f1551e16c82f89bbf12fc4e84dad9b5a31346ef8bfaaa8b09f41a7553f8c5e1832a05d53f222716142d2503b8e76522a7dbc07f01020ca27d5d11321993e966a890351ac20a0c7d24d738106502a6b3c1e70649355e6ab903b1ae60a047db4d579aae09f41418d669aaf355c13f8faaaa873fa46d08283212155063638fe8aa7f16942d5868b22ae0eb2889d10f0d8e444aa9ec2a704e954ee15382ad0c1954e61538270a40f03049035537aa2254d6a8a866c97332d6c3dd8b98892b010c24a54e583be47125afcb5f29ca2de2a05c36300654fa61b193e9087536e6a058440980f30946f48c0702ca36e2612cc59184a05ac72d4c5982be058462c4fc988ea3f224f9c9f312850dbe1b7843a9713524c5c45471818251c2a99c2b90cad54c67ca8ce902ca3b32a92d52513213cae34f8f2aaa5f0cbc527552d86660d42a88c6732a2219b2a7fd4ff1c31542619a9508aa570d84a8c5529a0de3f3413e904aaa4f047434749f39332094c4f9552597a2094c5275523a25640cc89e552187d2100c651551f8c2218d4138551d8b4a1a2c2c2858705f6546e09a8032aa330b941738032aa2f1a5435a55158186031432b5513a28643cc363913eaa231214259550f890612caa86c2b7046d542e33b84dcaa13) (ReplayFast.packedGroup 6 0x95e03f8c310392020c63d835d08e600ac00b85030a6215843bf877d24021dac1e0842907ba0f8c22283af18ed05fe04180810c2102be95880c9005208dc06580810bf2195c057817f03de16e445d8255866e203a0f7cc6f0bf632020bfcc870bf632f2057c0c9005208dc0418cb318420c0463d4089819603240ad400f801e02bc0638d32810f46fc1d9400f815e16b43e4805d010601f4039802b002e020403f81ef256202240458e0104aa30345eb8c15184e3084298829d08f20d7412b8c23001e1e7c2178429185617e4222844b2c12307420983ae801f0a7429883110ede1db43b8923923ca1c449a0817f010e003c12c425780ba038c9014255a56202242d6807d010201fc12a8bf11886323c188829d04ae1d84902911718d9095e0418cdb06ba11cc03f8c4300fa2fc402e80c7017a00ac00b83c9078613f41ee83e32ad2331c1d783b1088a13c4604803f04021cdc62d42558a0621c2044c5ad010601f4039808100fe2f946598c39190e022c60d80891971022e065955481130724086835d08e6140c298879d25121d8438a876b268205f4214825504ae0224045912c83df07bc05788c50b5a1f244178335061a020c659835d08e60204643807d17ca0bbc9588c1b02a60f243b087650dde47648f48c75047231946a880410412089a0f7c0af118a20bc19a8c9e815f16b43e491c9015e470c42281ef116222fc46185e9116220bca61881900ba020c03e8073010201fc958832f17ca32cc61c8c1b190e11cc1ae810d04ae0f0c3b086e50086010491e41efa7a64c1c8e1808100fe0c9c063802702b20bbc2d6808300e6020403f871b0472202c5f08c331916321c0f78c6f18c2072c2398207054246825f0c08300fa01fc5f08be5196630e460d8c7518ca0d740868bed8536083c0208bfe97c301fc1888c310602303238dc0c7004e05642d6805d010601cc03f8c4917c21c6c6498c99186a305c14e81cb08e60d7438592011087054c1e4471b8b5a31245f080c7004e056405e807d002e01fc608884322aa08040a381bd0fd22fcc5fa8bf717aa2ff40e4871a9087210c3308bec98230f741f48bed8196031c05e807d00fe080425c8cb517da310462b81cb0e37068438d4be180ba02f40418073010201fc6198c8b190e320c239835d03960a5c385920107860f741f49171191921168e18845260e0c2c3f94845916222fc40088c30bd216b4417807f270e206402e808300fa01cc04092b1065e2f946598c391836321c239835d021a095c1e187610dca010463240afa39202bc98388bf010602046428ca5108a17ec6574845815e020c652807f186e4c1c45886d50c6e230c2f48845192e32ac4444763810201fc7b040af8f9222ac3b191c90d5616b406480c700fa009c040807f189602bc19f8be1061e08e4144815918221b549fb86890d164a42608c00f00fe32441048c2f18da31a46084c91810201fc6198c15191e31a63ce92672681312e5f082391893031c03e8c4917c649bc077920b17d9312607080e301be326c9058c4a97c31aac63441ef818e02f403e808117c2037c1008c48815f1d8c1ae847300ba031c03e8027010201fc0f78c3317c202bc36a85d31922318411c804102b2320c60a82990f6502be040876303de01fc619807d17c20d7423985ad00ba031c0138c8f18c201040ac8c15021a140c05787b283df1d8c1ae847323921aac2d681ef18d317543458c3e98ab1f6445e8253102d30fe06480c7010201fc445c329067d07be02e80c9018e01f4013808100fe0cfc11c8159051207bc61a8be318c6305c020810d0f66054c05741ef80fa07bc13f827d17b907be063802702b20c3c05e87c7111604a40f7815103f2303a3b1d1c90192031c05e808300fa02045f58c8b0ec630fc634823900820824140833f0512326418787c723ba07c409481f918a930fe0408083191601fc61f85ad00e631ec2e9829b041e1b547d48cda8ec7020c03e8beb018e038c3b1920b19ad4e265f08c610506320a8e4c6ab0b12576a64bc0cb017a00ac00b85490a9612dc1d9841c8f9347243e488aa983f0c4465847c98d521af43e485ad0102322463c91e90e66481463380811912083c03f8c3d00fa2fa406480c705024e9412c830f27111f26063802702b2307c0408c8900fa08e464b828918ce09f43e451c9818e02f4013960d11565844b05830b02b2307c8e4820118a54726013801702be059c60091c9199d582e65f960b0b36319ab05c0c7004e0564b058872ac234c1c35e80cb019200a41ed8657046e583e66a85b318f15836063802702b221dcb05c153183d582606580c926661c2432b42ed806200bc17654978d56525ab03c28505560ca40ef80d8ac0b580c1329464ac0700cc0c894c49ae302040418d70ac0309a471595ff851a0b7e07a80a0824f0b7c09382f2abfb0a1490e467d8cfa0bc2afdc2d124f957e610395f7852a49ea707c41f0842136c230c4611c1d37ee07192cd089237eaafac02b077157ce2249354abe31a643594b4b8c7e19b25a2cb450bba2d2aaf7c4af0ce5136e07b80f10841011e02384daa39b03bc8e655ed8b121832a66c631295f19acaaf866ca86b5334a1a433986420ce4a5755eb8b12190430655e9850e46e48a855e7865e452c1a795e5849a511aaf1c57701a1578615f8faeabbf53ec01955dd8c82)) (q (ReplayFast.packedGroup 6 0x40d48358d6d20da3a0c128824f08e60d7406e80370f6521de0408ed90c6e22fc98488c490e300dc2fb90270f1a1be23e4c00f0f922004a5f92e70f85211e7a881651d1d21160a988788f931f24a5f80c7004e056405e801700fe05040fc8067108a05840b58e46908b36946df47c9a97e1f2241ac0c7017a0802412c3f11cf11f2606380bd03f2032c06480c7017a20943f491f30a9220d42908737010605840b588951cae395429887c8906b019c0b78c24904b005c0138141010601f403f88350f3e4abc41280c900fa00a40f88cf101ba00dc6f285ad0b7208dc6ec4835a5ca1e8a3e4c3f110691e7696e8dc08f2734dc76a81a31bad1dbe0f8812b1bad0d360f8834c80e7015c041807d00e6020403f8ff11dde35748068e6f20163e7c10480dd006e04341f8835d01751cde06580c709fd1cd640d8253118107be40482531109053e2dc8cd4801f003c9c9814f001e35c4064807d010200a411b873503de1cdc3b687930f3a1f2442282810f8a1dbc3e3484598ce16e462f47c9991216e463747938eda02044078829116a1f44129832f190d1dfe34585a48e6f003c05e80c903de053c6b881290ec61cd40148237018e01f4013801700fe05040fc873710521ef45ec81f117ed1cde03e808100fe1e743bf85b91912319c39b8c008eff01f4040807f18de317c5fc873785022f643d041ef801e053c39a8d7101960324063808100fe1694168868b0d061944194833f0db207bc39b88288e6b08fc15d85a50d161a0c39a86bd0192031c19f8029046e20bc40c88b9065e47fa39ac0c9018e020403f832b065a0d1c983834f105d053e00787350efe1e4c3b68763029e032401482372ba91e7e6968dc28f3b2fa42dc8bde8f270324014877f046e09123bfd393001d1df69c4877d17ba09f45f1477d84fe0a04631476f8ede0cbc2dc8c7483df03240078d710196195c014823703de583a39bc0c90196195c45b88bb116a186419a8cbc8e6b003c39a87368edf020403f8c89183e30f20f7c5b903dd1cde0648029011302241224735829e1cd238dc23d0ba9053e05e801700e23e2c20b85aa81134e4c11b400f819200a40078089029e08dc38d87370e6b20bc39a832f2986206239ac07d01021cd239bc0c9018e0cfc3b195d48e370224458814f1172176c46180c9005208dc063802702b20b4411f882f0e3647fc19f87632b8e3ef42dc8f9c8e370cbc40c87632b8e39941808f9c829f031c01381590112020c03e808100fe16b439b871b047608fc1ed92f3065620bc40c832f229642647478d771ff23eec1ae814f17d91c6e04487370e36230c03e8081051201f404087dd29862064417832f057e354481a47378192031c03e808100fe1cdc8ef834907b61d8c11e823b05121f74ae38fa31f5e09fc6a74737818e0324040807f0e6e08ec1ed888a8e6f1cdc461876f07b630fa3b7c07d010208f414487dd0eda1d8cae395e1105d1db606480c7067d1cde31b85d3047619b238dc08100fa470c41788c5066a1c6c11d873585123e943ee471ba8a6174a1edc68727190226ac58089002e02f403880cb0e364c1c35e86c30d520f6c20c92348e37009c38d87350aa2568239ac0c700fa01fc0ab81bc8e37020411f807d051208f40448017017a01c41ee8659018e009c0fc81410e361fa429091bf0d0a0f6c27a9609082a4ee238dc017004e050406381590e361ee43d187a10f5e088c0a98da88e3701f403f8dc51a7a370c2dc91e90bea1e3439c462d802e009c0a080c702b201f403f88470f561f9c0a993628113031c05e808300fa009c00b808100fe0224999930700e208fc18585210832105c14481572b42119c0de87e9075e02bc97287e6875f01f403f81bd010637cc70e859b1d12340a057c07d242a02ba188c27d19f1095e679859b19fd02be041807d08ce020412b408981121aa403440898d7a1aec06580c9018e02f403e8027002e020403f823f061608f41448071011205742908419082e055cad081bd0fd202bc97287f6815f020c03e84670102374c057921504af37d47018d052052387a034c069113102be42785db10a501a645185db1121003e00787c90192031c12b81ef0b7201a418888b5015e0d1ca6140af8192031c1a480ae8623020c040860e80d322ec0648029046e032c063808300fa01cc040807f0cae17e40bf80690d1611cc8ef832b1052203c19a952d17ca30e464381c101be0a6c9d341ef819200a411b80cb018e020403f8c6f186207bc32b817f0d16477c63a832b0622200c19a881a83df03240148237010631ec04081ef190216c430788b484af03240148237010602043628257075e31bc63d81ef190211cc1ae85b1053e18b445788b50f264a7c90088b70bd20f0a1d7c6c5018e020c01380810b7222bc1d781590e36054c60a8c2118560a6c239835d0bf618b4a3e90e08e37020c04085e9116e4aa445a8153225e30521d7c5b910ed095e12b85b9115e21dc2dc80c9005208dc0638083004e02040ac83af02a63054610847306ba3bd41e143af87d217a445b8153184619a41224257804e031c0648029046e095c0ac8c1284af03240148237010631ec1ae847300fa2f7c03f8c31010231bc362805d0196031c039810d0392095c63f86d518ea0a7418885690a5e060438e91e50ee21c3421780e101c617e4638873518f9) (q (ReplayFast.packedGroup 6 0x1a4022800f0ec6205c2f09393101d01ce41a807d00fe06f40348d71008a01cc3e787d883df07bc1878069106a4c5400780451ae2094634985e1272601f403f81bd0f7a22d46ed87d083df011445181ef00d201cc00785ed0bc209449c985ab10ce14742bf425184a21fdcabe87e484a304f43d4957d0f7907be092830f00d2009c00b819d02ee050c2a7852f1ae202bc0f793150f9902be0f881a680d301143d1876304a2003c3d385e700d21f041d781f1256d01a602287a7001e179c3d0876f0f4601a441a807d00fe06f480b9315027a154c45e80af04aa3b9439a47a7a5d2003a3d0c045106a003c03e807f0a92007c0de82550f4e179c3d087b88f4f01f403f801f037a1e843e047a3808a01cc00787ff0bce1fd2349c07d00fe06f43e08c551b89095600788690bce218a022c045106a0954007807d00fe06f400f887f00fa01fc0de813d0a66218212ac8352582011641a8073001e01142a482550f461fa43ef801f0d5e07c41868ddc84ab20d4022801f001e1d8c12a87a70d251e8600f85490d5e01f403f87a08f57003c41a87630f4f007c2a486af00fa01fc3d387a1100d1e9e00f80c9018e0cfc1978eda8f43147441e4693808a15243d6800f27ce1eba12ac7a71b8a1d8c40182551ae24c5441582530f8d09563b1880301024c5434987c71db2094c41541ef9056208440f87e71005011602287b70fd609540f793150ec61f1c4158821103e209c963880283df20d402287b70fd609543b1808300fe4c543d081ef12c61f4c3e5880d0f8907be0f7808100fe212440287f902ee07c476b41ef80fa01fc04681ef0f5620440f881771a4107be03e808103de07c469d47ab811a020c03e842703e235123d0c7b10f4a1ee43d587bf258e1e82406c17703e2109c77047e784a61f9a349c00f104e177441442558ec6003c0418081253e3b6430788530c2a1a4c365800f04aa17744068333104d1fae3db804500e620d40078027002e02040a087f50fb2177476c87f68f6f01140398835004e005c6b887b702821f623dbcd71008a4c5443f87b70f9a1d8c3f5880b04a621e23fcc80504a621423f5c763109a1f9e041807d010201fc0468d651a4a109c0bb88108fb31fac3d187e70ff2109c40d4045808a0b2e03987f2808b003c041807d004e005c3ec84670a9e19ac0a188730732213c41685dd10b218dc422800f0102177442c8ed90ec620d403e802905960114a77484f80fa1f642a78017004e050c41a800f0d5e01fc427883d0f61213e041807d08ce005c013854f02860dd441a800f0d5e01fc427883d8a4e20f2439c017004e050c1ba8835001e1abc03e807f2aae14b441e87b1109f1eec3d647d989521f6241ec88d1b991f66007883d0bca17ac44c9393112101ce3ec800f00e6213c00b802705de06740a08835103621cc8a64879801e020444e8d711db222442ee889890e71524007854f0a2e21fc4398427109921ce007808110f221cc2ee889d1db2226243ccd711139206e041807d00fe4abc40d8ee1034a34ba3ecc2ef106a003c3ec92c10a2e1eba42cc51d10cd214e00788bb0bba22ca427c83505de005c013814700fa01fc0de87e925c9211628e87ac9037020c03e807f255e373a039c7d9001e206c039482d8a3a218a40dc00f1146179c40d851710e5206e2859557073a032c05e802b0a9e12dc98f83b908351f668a6800e8f9f003c3ff85e70bda17843fa87e528061fda3b7c00f110e179c4404735801e214c2f3884e8c5b1a4c36543af801e209c2f3882c84a3003c40685e7102d02be00787d90bce1f3a039c5170a3a2162007c00f1155007e2a48027002e15340a1400f801e032c01583b9001e032c01583d310ee007a022c0c9018e0d1403e807f1b8a34a40228734803f455400f404590620cd4401401f803e011440582dd0fe5011606380bd040201f403f8017004e051c0de87e905e61fca00fc01f0a5e1d8c00780cb018e02f4041807d004e005c03f8709081a148470a8201028e119c0de8554803f1aa406480c700fa020403f801f008a1f34a618329068e1a2c98382510ba1011600f804501960324041808100fe405ca6183290ca61b54346854710fd011603987cc803f1d8c00780cb018e02f4041807d004e005c03f827b003e1704384840d0a423854100814708ce06f43f485a3075e02bc427881f0f561f9c111876e803f09ec00780c9018e007c05e802b002e01fc442804503fe53143168347081a4cca3e4c28104fe37c2316c76301960324063801f010601f40158027002e01fca6283472666226c2908e1502821fa4233862d015e0eba127c2d10cd901ce16892be801f093c3e487630192031c0148237067e003c40c8803101e0c2c983881b066a47fa007c7c9049e003c033807310f220ba039c24f019200a411b87c90ec64ac40078067018e0cfc4458879065e01cc2dc88451d3d21e60648029046e21e2445c0c90f92093c0148237001e019c45c88798616091a127c7c9049e21de1859304849f16b43e48763001e01f40408819049e174ca3588770fba1db4417832f110a22fc12988791ac122160418081269921e601b80dd010602048248de5208d21de03e808105ee094611c8288849f003c3e4876300fa020414692b11032015c06480bd010601f4040807f0fba1db4417832f10ee230c16b82bf1dee) (ReplayFast.packedGroup 6 0xc469a785ad23d21ccc3778cfb045208fc1884a019402280e3118d07009e342c07c807122c6102c682800d1a0128066858cf51a1a33fc5018a111a0e0fe45004a119a1a280c6858cf50b6633cc12b8a0126b60f7439c878d0bde1abc2954a039a16197443f4a0199e6095cacd495987ba0ff41ea836119fd252624780f900be020499182b319fa456441543bf8566020407c805f2b9a34141df80d891a3003c2dc85b31a024a6468648c180f2083c9b04891860233f2407c65f27d50b1603c85cb1a02017468580db018a030406180bd058a2f5407e80f9115e34146788cf908da1984149827d1122473a162c2090b96340468585ad01b6031401d83f100d6379437886f30dee340c908880f0dde1d3467c829304fa439411482c50bf2095c33083631a0a115421e480f82063414407846d08e234042e58d0c901f03fc67880db018201e4407829f1a1a170c2e488bb117b059467648bb82b2046ca93480f80ae05943c88ced0382203a45cc1650e9d22de281874e916b1d7c39e83771a0216b41e383f11a1522ce237916c9163079c93148af80be03ec06c48a3838a0a5c3c8489d852a0a6c67c926119ed2266184846d08d611bc2388d011a06342468688292b3922560ed8156912306fc0e181c119da0464677486387d2342a1dfc207052a11b4077849109163424681807b077e33c40e3888b26c10efe03d846d00ba218c44892010e1607440e68ced077e33ba448c35d111b0f0c445c5b91a15221e0e881cd101e33b2441c0f906122f54431803b110303a4035400d801e03e4431805f08da0174441800d00220d7468188871102122c44585b919ea0adc06c81bf03b233f470d887e911703e4431805f08da0f1c27e84f719da34240eb90ad23e655b47438cef056e33e467e81cb19ea03bc9b048839106221e686810f10fd220e07c886308da22041e183c10b7213f427b8cf519da342415b81d7092247ca440d2010eee218c236887310ff33e443cc23f19f521ce0778661093d21a62dc927a90cf043c685486387d60f9c1ef8bd51a0e188c67f453f8916181c29f843e8e8b09f416245f18b6233fc12b83e321c251a42f8425b853e096c3a2862690b31c1c680485380f24e9a428ccf7213633ba427c0ef05460fac508484d88aa52b2424c00f1a1509d632e85b3052a211403c8077001633dc677905324f60c7c158827b0e7209d43aa85f90c4d211614a805b23421c3c8e78205041e1e0c13d8cf70c4e417c8a485f90636523a3d7c5b3105a1eba41ec48700ca457c67b820f20a609f46794835a3f233b23c7cd050b5a0a54416925908da11c42378d011a1a34244148cf102ca33b40f2878e905b000c00592f89053172c67a81db105233f43c7882b860233b2414c48d104f1b5494b482188d6205e3838d028f1f056499c811b1c491d3e0ac8cec821f16c41f4865f01de11b408783c324021d3a087c65f01de0fa4236810f0e9f1ddc24f410f8022197c14c80ef0e9e0b1413d85b107d211b4907927b19ea33cc13e8cf7097617e4087878f0ee6127a3a7c3e90cbe03bc23688170e9d207e67c83eb0cbe11b40778cf30076206e03586f9102f1de424f425d88da11ec6828d0d1d0e1b5499b84ad04b920460df91f8901f42b4677480d801e196c32e8d0519f20aac3cd480981b23b1496d84830cdd201e16a867301fa092a402c805198a0fac884480587be0f94670480380da108a3ffc51d16691fe6170929a8fef349c6e347f594060cbc52347eb95360cbc52047e7866a0cdc50047e5866a280a3efc959066a0cbc4a447d99eb631340b48e4e8fa75424a9747d182d205bc0b88da68f9f1f3c140827d1a291f3e688827f1cc51f362e5848f056e4ebc1dc47cba70a32823e3d2151c3d1f163e28e2f089634123e2c44d088e340a3e0c0e91b361ec23dfc031042a16941d947bd86ae43823dcd36717711ede23683e7093d052602881488f63111cac647af854649623d6c18f270d1eae354862f2b091ea619481df064515fe483812f11a1155e02280cf0aae15fc35d47a79cbe4dcc79847a59b6a29b23d1c11f03251e8607e95768edf28ac1978a748e6b28cc1978a808c6754ec31a866c8aaf120c8c1856f0a96481a067c57f0d761a4434380cf0cd618cc30a86730576155c022856f1ace1b2452f8693aace286a2bfc0450ace0ebe2a4852484ab03ec0f7c04f00e1033e33586730c5e381c0f780cf09da19ac3178e070ce614940f740cf8cd618bc70380cf04aa4dfc165910d07ca3392165c3eb07be332212ac6730cd618bc70380cf047e095485f83df215509561f183e9215107beab286c2819f033c00a866b0c6648b433981ef19a639e4165825528c50b2e00b802b1ae21cdc1d84255819e07bc66981e503b64dd20f7c0cf0ce608fc85840cf8ce607bc067425187ea447a0f7c0fb00e208fc02790a707ea42ba067c0450f2a07bc66683f5197e13b4067856683df00543358633245a19cc007924f008a39e42018f7909da033c2b681e502ca3aca067c54b1d420eaa039c45b0a7a56ea034cce307e24482022d2a90c625334a2f8557019d007e2bd92ce801f01cc0348045001e07bc00f88870bc24e4c44141ef80d24c540f7830f1ae2011441a8251001d07be03982cb0ec620242a687a50f56200a039c835004e005c29781ef00e64b040a041ef83de)))) (q (q (ReplayFast.packedGroup 6 0xd7c67645af81aa0304515435f8b5e033468283c506be33d40df95a5047e33cc9be8cf885ff0a7c5ea82571a02035406085ef19da0bfc2088a2b87a620fe00e807085ff0bfc683475982ce341a2d7c35f19ea01dc67781dd03be2f5a14fc00d19e20a7c03b8cef03ba22f214fc0cd1a0a0f141ac835f19ea06fc14f9258801b033468283c506b20d7c67a81bf001a07540ec8bd519de33f403b82a124b10f1607480ed0b5d0d662d682571a020f145ea87590816342c67f82571a0256740668d051a061f141ac849b0eee1d6ca698cf28eb3095c68080d507b10f162d682571a0206fc06a883f078a0f541da83611a0633fc03d8758907f0d7c14f8cf4878b16b41e282571a0206fc2048cff007a491c03d8a2a8eb300f4923425786be33d412b8ced03c633f415080cd1a0a075c67880ed107e2f541f5846d000e16ec68680cd1a0a095c67681d719e203b423681dd19de01dc0df835f19ea016c0f18cfd05421e443b981e51a1220fc5ea83eb0936111445986590e1a1d6406a80d30b5a1954362855d0a5e14c46819247268600f467f483f84ae33b441f959e90f30f7c7fb483f819a3414236825719da07746778077037e0d7c67a805b03ae33c407681e319fa0a8438687590e1648040f28d0901aa034c1ee88b30cb220fc68384f727560f1c93b86c50b5a195468642ff85fe29d4686425786be33d412b85031a12079c448483f87ba105c68592b519fd095e0668d0504ae33c4076846d06be33d402d81bf0bde33f40ef8cef00ee20fc43c870b2402218c1e3487986be33d414a8cf904ae33c4163c165058d20fe1af888b19e917be1af95a684af0d7c5198cf4819b095c67c80cd058f21e45ea42579a1603345ea83bf19e20d7c67a81bf052a03ac12b83dd081e34042dc8be52b31095e06a80c1097203345ea83bf19e203ac1af8cf5052a342c02d81bf0182196467985ef040e458c03882570b56007441f82c70e961d1c907879124f62f942d691651a010b1e67880eb06be33d414a9173058e33f40f881df037a23ca2f7c659019a2f548b18d0b04ae0d7c67a8cf3040e0aec12180cd17aa0a5468580c119fe01241f18d0100e200748b285ad24f61ccc39c86ef0f1a08ac2f782ef17bf1abc18640cd9a160d7c67a80cd01ca33c40eb8a3319d903365ef835f19ea06fc0668d010b720fc4acc829f85420a7c67e40cd86be33d45f880cd1a1a0a7c67e830119da5294017861e97e310341e247af85461eba5f6c21704f12fa62c486070ba12f7e5088d0908f2340423a8d0317be0f125f2c35f19ea11e468481e503ce2f5e4488cec942307940ed8a1094575674681435f837e28ac67883bf03ae07540ed81d917aa47f46778d0919fa033403b8d0d19f608e46858cf919e6039c14b803b17ca100c1af4a2b97ae06fc0b280cd078a03946768d0d19f6078c0ee81e5047233f46778d091a1633cc67c829700ee00ec5158be59a0a2f9468083f108f2491a5f2c5cb17c710346f14a2b80ae100c2378e1a8b6f03ac07385af99e20efc5ea4453853228aa215ce151a010d7e237924685ff341c1e28bd5037e035406983bf19e2059c6768cfb03ba08f411f8cef19ea342c67c8cf300ee016c1508207069603ac45191a123a248bc39387470b5a16dc2d782ff19ee1dac8b986590cc2176c17986510dc61a0411585f91a060d7c0248453085529d60eb8cf119f605c45ea81dd19de01dc0f28d09037e11f4685823d047e33d467c8cf30b6652221e2cd0723fa05c40eb8cf0819b0f140668d0a878b11f45f08d0903ca47f2066c0cd19ea0f14676816519e228ce0ec8890878b0a8c0df81d719e203941e287ae819b015c03381bf14ea033414f8ced19fa07740eb8cef19e201dc072879119f61d1c5194be188f611c423b8d011a0a340c5efc40d0e0d0f161ee83f107fa100c6808cff078a34125eec503078d29d653a81d917b333c40b28bd786222f5253ac31117aa29d403b8cef03aa2a6e0b28cf094eb2f5467e82a5037e059467d8cf10472076c67c8d0b19e63424073865d007611f4363933f248e1e0c1f883fd080618ac6808cff1a0a16b42b54a4799f2290611c8cfa946708e467c834b14571974163429f83b228aa066c0d5018203345ea829f054a33dc67e93231457078c508c8bd19e123466838e1519fd20f6032800f01b2457c14882b5055633dc67a8cf9041e234493d80e70e721d5477885fb107a340a501c4690902341420180e9093d280607492469293172c44ac48f0771219e07f91588ecb123c32845f199fe0d5c2f847498476219c67c43bf801a0c4611e8cfa801b342c67a8a01001a341c31183bf1a0210444a4918b19ee007401a8cf304ae083c18843bf801a341c44a8d090c4633fc5008cf51a16003c07c805f0b720f8c1ab847907861d9490091d90eee47a467b82b3077e33b40eb91592ae6122c6828d0310f233e407786610f610efe67a8d0b0b720034683862319fe0f8c1ab88951a1211e41e1876523b247a467b8a01060233ec67e823f03b233cc1df8cf8801b33d46858a01001a341400780f900be1d2441ac0d3057233f418088348e9312145089572801b280c5008cf51a16003c07c805f001a3404247894919ee1d2406c8a11a2b20764ad44749940233d468582ad19f203bc330820f053633fc6798257009209f43a287490451) (ReplayFast.packedGroup 6 0x3646828301090611fc67e8d091a064a4c63446e984ae340423d845319ea16ec14d8ced039201dc02c80b50e1e1c448ec8767017e00444214453805a114c37485b719f21ebe15482368dd3114c3d7829b19da072403b82571a0202d44068d0d19f608f46858bd50b621ba2406c453005a54323d7c2571a0200b423d950d1a1918ae36a94708b8303f44a444539a1605d412b8d01053633b40108027001a114c15b85c108d211b450880d88b830a6c12b817508a60adc51585ad053633b40e4807704ae340405a8cfb047a1ba45ea4453aac651ac2e786890245095e14d8ced00b202d43d785ad04ae170467a85cb1a1a342c53a8cef00ee0724606870f0e9a1e0c4068cfd148233e432e8453066a18aa406c29b19da016412b87af0b8233d453a8cef039202d403b8c0d0e1e1e0c91787151a16172c68682350b9a16b4083802f00320084013800d101a302418794b9023a134c0c0862b0c4e2f5c2fc8b1d0d8a15c440b4c0d8f5e170467a82350042009c00680db078a03642408d0498130d2436286d70c5612343aa80d901b61c4253ac11f024204722e0c29b19da0544013829b19da0c0467e80b50f5e16b412b8759001a170467c879b1a0a0f144298cf7213633bc03b88c1a34222ce1038cf28b8317045ea82570f5e16b405a802f0b6e22cc24783d307ba20b492c48b38b6e095c14d8ced060233f453a8d0c8eb30aac1588cf919ee16dc42945c1853633b43ac8311001a1ebc12b829b19da0efc67881c3118222cc68283c50b5a33ec11f8cf919e6342c9be827500ee343467785c70b82469a460c5ad055608d41588cf919ea33dc2db88c08eb333f41808311862233d212bcc0917aa0efc67887af0b5a0a6c67680190eb2059cad280711a0e08fc11e80fd17c233e467a8cf31a0a095c6864c0988d20a6c6768021004e00b400691fd02ca2f846788d0d232a33d41808cfd0572226406c4bff99fa457c67b4bf9853633b40108027001a2fe23d7c02f0f5e0ee25fcd05d020633f492b95a697eb02d41bb8cf700f2491a3d7c29b19da00bc01680d708d21234240848f046e34246828d0d19ea07441e283d719da0f743ac87af17a90a7e1df829e907b20f46864759877e10443ac8cf097e3100c6854be5948233d25ebc48d090e34242988d028f5f1ebc6854a7584ea342a41ec83d1a15291e68185ad2b3928ce221854b087928ae0108027001a036c1e280d9090a3412468d595079122762d98d0a853700348fc411d8b8a173434740b5805a0a4405a889d1a1a08dc14d8ced02360474217429b804e0a44010800d05362274686802d016a08dc32180d91a1616b44688d01017228ac5ea83f102a605941e38cf10ece1be4441c88319e528ae1df823d2b4a33c2508cd05061203f4501ccf1129305945ea48d1816a234444e8d0c91a300bc4a4489d913a02d2459c021004e03f493a429b816a0a6c686889d8532291a40bcd09058b4d04681429b816a0a4401682370536123c680848b1a060d742488d09090a341405a80b9020e00bc00c8021004e16b468583e907861d8438a82c5061e52e49a0842f024233ba162c29b0c960a44016800d04f233dc14e834919f90a6e05a82910042009c016800d01b20a6c13c8cf7052633e440b82c519e5205e16a86508537009c1488021016a00bc00c802d29720a6c3b8c237085f170caa9429b805e009c010801929720c3c05a8291020e00b4006811d09a60484676844319de340c11b85ad0b9634041928c692586342205ac291005e00640108027005a003467a82a305420a5414d8d0d19fa33e467b88171a0a02d492d88af19e22f5444e94b9085e09cc1698cf30ca6194401d86d10ee2047445e47718b5a02e4055868f1c4a340468583eb1bca4d546818445266d10be67a82a119fa02d41518d0d085e22c4684442f99ea0a6c67b82a31a1a181c68185f9054233f444e831f19de0c3c14a8cf9001a009c14880b5115e2f54010925b19e2205c68280b9020e14c49a0871d0ee210bc216835d242a340470a81711a0d227667a800d05220a84446c33f19f902d667a82a119fa0a4400680b506920a8c686848b1a06123c680835d0922342401088171a0a0a6c67b82a119fa02e4083830f063e33bc9a087172402218c44640b5854634342458d030922342414d8cf7054233f405c80b50522041c01686c50c8e09e4187831f19de14c49a0871d0f0a157240bc2a31a1a0034242889c8e531b5c341860a86bf071c45942058b660a8c93d87390ef2280a011c02d001a1d3c2d68023046633d2011c35f0052008c006820500f201ec67b8d03054e121c2f7c8af01b22f542d7c0ff153508161518471078a08148d0435f8052008c0e881c3039e34246788cfd091a496a17fc295077e33c4075848f0386016c20882570b5a0f541da8e0706aa0d846818d0919fe49c490a8757070e342a12bc29501d6081c93d873323b21ca412b8d0908de4cfc03d881684af123c38393b107a6340c67f835529a6342a066c2ad243d00360668bd5001a0f7412b85af1a01033600680cd1a0a095c68080d508020fdc468400d819a3414006846f1a120bfc5088bd485ff0334682800d08d6340c12b8d0105fe341c1acc4110e0d0bfe0668d05001a11bc68481e519da076c14fc16719e100360668d05078a0d640068cf1053e2f5417f8cfd03c6)) (q (ReplayFast.packedGroup 6 0x8e0118d0a806b081c01d888104521cb437b402397ca008c007800d0b6616e46868d01055a4a0a011c00b17aa008c030806300ca33b412b8cf51a020fc41808cfd19e6081c01d806b0de21d7c8f183c924f6343405c925117ba3422011c0b51a1a003c006802319ea08140fc80d8804709d405a8d0d001e002c5ea800d24ae008c6808cf304ae0a8a011c4690552003c010800d0f360f4468282c5006a008c8c342c580162f54154800f001a1e6c68284030cb60f1440d427584ea2f92151c00b17aa0fc401d8469004200346f2806b1a061bc4244875f1a1222dc1e34275816a34340058bd5001a0a8c102925d19ee0b148f491e30de209d4680847b053d09d60058bd512b2002c5ea806b007a0a6c67f91fd06c210241ea42058546003c0058bd5001a035c2348275053e34043cd8d050cb622cc102429f87e2001a13ac00b058902d6007800b17aa003405a82ad1a0a03641e2848f091634046818de5016300ec679400b90fe342c13a8d0d001e017c0058d0501fa0034058848101b233cc1888d0b0cba0a442db83bf19e216cc103927b20a6483c13e874b19ee45cc1588cfc84eb342c007805f0016341407e800d0162120406c8021056e0ae467a8cfd06021d3a058c00b1a0a03f4685800f077e33c402f800d1a0202c413a8d0d090a036415b82b3057233d467b8cfd23d2483c3a592a519e509d6680800b1a0a342c32e91630be102c607e8d0b001e017c00685b90b6233d468682b7243d002e1888021001a1d3c14a85b71a160efc67881c30016340423683e92239002e1df8cf103860a5402d8d0b0cc216dc005829f1a0e1044410870f0e9a45cc67e82751a1a0bfc679400b852a342c03d80b10016340c1b4848706b2341c1ff88730eee483c962927a86b301ec1ac8d028b8311b41ef92b2842334342458d0309223424431835d00f601741e28469004200341088cf70526221c3859201116e0f022b0ccf90cc216dc24784871a1a340c11b821119e647d467b44438806015c03d829908d2203c9239215006a0d848c343c9a3c61d7c05f801121c10b1e24985b70f1d0b165ea825781ca33c41e28d05001a482a0c3d1c519dd06160e7881119d906065ea840d0243008400680cd82b247f205ac1030199008601782571a020604677811f02420084234847b08f211cc6868d091a06151422186030d1e1b3c75a4021830a342401083c50b6e0b1c6828cf901ae2fe2010c2571a020a6c67683c919ea0614684818119de008401380b50386073c6788cfd077e157c5ea8d0d030e35e4682884f19f24d2c92741878186035c8bb8187279d02d61e48cf504ae34042e08cfd016a0aac15882b919f233dc6868079041e533a05ac0b5058a158468640b5879233d412b8d0111160f2467a80b51181170614d8ced0792569a2b0c2571a020f2467a85bb0c2a0614684818119de00bc0108027001a01e403d889719ee340c244854508860364a38860928190f2614d8ced17b20f2406b80c3030a34240c08cef001a459c0c38568879306046778121023e00b42e083c90ac22f5412b8d011482207a2e0c7711a19158612b87491a01157e248882687930614684829b19da0084013800d1a0a35e42418cf10b820362163c021004e003406d83c501b2120c6824185830a33d414d8ced03a2095c6808503016a290467c8cfb0b6e08f41638bd519e600ec03586f917ea491c3b385ad1dbd0b1e11e8d0b07e22f520c2c185058e33c20c2c3c919f207e414d8ced001a0614180888c83f30a6c2af8cec830b0604677818503f1157e155889083f30f2467c80ff001a07e2162c18119de00bc016807900f633dc1628d02858f0f2467c829b058e33b2229c6071db909762dd825c879316dc14d8ced03a2095c6808503016a222c12e42c58916181c13c81910885097671b95970791060612b8d01053633b402c80b500ee07242298cf50ac233e416285b70b5a0604684850308f21c443b388d08303203467e80270ac200841628453053605d4ab182571a0206042398d0304ba17520c0c6e91a1a203467e86d5004e158467c8759004200342db855f01b20a6c67681c900ee016405a8107245e1c541a4830f030214bca38480d88a617be67a829b105515863748d0d053633b40108027001a0ab451585ef0abf1ba4686829b19da072403b82571a02016405a84690916124424287111a06342468287670abd0b163748d0d053633b40e4807704ae340402c80b519f216dc40b87110ece0b142458491090a340c6848d050abf0d74281886307810b1667c85b7053633b40e480b500ee016440b87110f0a114c67a830119fa1d643748d0d02ea00bc00c8021004e00344588d09058a203412b8d01053633b428181c90d8a157a162c2571a020a6c676800d0dd2343467c875908a633d41808cfd116234242818027004203642db81c9016a01dc02c88170e221e149178715020e00bc16286c50ac214bc2988d03106b181c22142c5801a54541a48607061e0b1240bc29b19da114c67a830119fa1d643748d0d02ea095c680802f00320084013800d08d211e423980d91a12340c36a93470c0e20361a494b923bd1d663748d0d08a620d467a46e988a633d414d8ced0392095c68080b50b7611ec37483010eb233f2374c2571a02114c67a85bb053633b40838021004e003437480db078a) (q (ReplayFast.packedGroup 6 0x73e0e785a905f5110eac981fd1eb510b6308828d09164d12215cb8917650f46591938b1651002e0058af307a217ac2f28bb687a32bcc5e0859515e6539a06fc04301be06848c0817c8793079c8e143c59e3e166c7b843bf84d20a321acc13b00190cc631886d886230b345a54309a91a50ea17fc62f114d0b1e31a8fe2858b546417d42c383e20d42157c2cf04890aa6017801d02810a8e096812f119d0a7e14f812d025e235214fc90b02562712148c5d705221474595429b8a3a2cda012c0251aea356413e8d688523175c5b442759d2e38440b08ca684bf097c89e865d2119097e32d865f212d09760ea921884b70784a024257900a0fdc667421180ea0a4c13f91ce841f109c29b41f999521f620e7c395075213cca8341c985ce04d417d4187860e13ec8d941858a2e3c0a0c0c50f285905460f3856e824310d4308410f827e0bea066c0f7013d02e65c486c8816311bc0e9879080c3013496c4025804a40f41408fb8804b0a0c13f8fac80470ab433482d6804303b496b400ba4862bb45778af4800f193432a848b0c21000e14d8ced00162f5454d8003000e03fc67c829719fa0a4c67b82991a1a0a5467a80b9053633b40058bd50042340401186f1116a140c2af8d088047001c07f8cf90042220c680402180060a4c67b82991a1a0a5439e8cf48007001c0018899053633b40058a02801b0b8c17d400380421bc4001800701b6002c5ea805702a200343c8402199e6002c5ea803b053633b400380c523fa0594678830902f201842158cfe801b01e403b885080070a6c676800700162f5400185af19f1000e0058bd501620a6c6768cfd039e002c5ea8057000e036c00187910de2008400688b919e2008c18440038576002c1228007004a33c4184800b17aa01e467b8003053633b406d83770b5a05a46858661080601ac37b8781229a17d2012c00b17aa0a6c45e402380162f5400380db17e201aa003c0071a02008c012848d110e3422012c0071a02002c5ea8023053633b40e78cfd004a00340e48cef00fe01940e88d091d0e20f2011c0cd1a0a00940038d010046043c67a829500162f542db812119fe00f41fb9247105a01ec5234121830233dc0408025000e34040328023021e33d414a800b17aa16dc02b800d06c20484385807b1a06121c06c82b31a1a06142d6882d07ba1c1a0c2c10f19ea227444b4121800e340409083d3024203346828025000e3404011810f19ea16dc24784871a1a340c32f807b07ae16b4108884519f906060668d05004a001c6808023021e33d414a800b17aa16dc02b800d00f2083c429928f0e1616b491c8783241a05e467f836102420ed49a783d51a06343406b85fb0cbe473412f8629066649e467e412180162f540668d05241a05e467f80071a0210240904179807a0fdc44040cd804a001c68080650046043c67a829500162f542db8057001a12040668d0b001e03641598cf700f205e43858853241a16b46af856b19fd05e606680071a020194240800d1a16003c06c82b9030a33f2066c181000e340412b80cd1a0634340038d0109020034032818104b607e48af8cf70bf6043c67a820f004a008c14a802123d21ccc39c92050ed61d5412f8627061e196425a8445085a14bc0bc818684b7001c6808481004a0194011810f19ea0a542db800d04b6214c1088bfe84b7001c680818104af16b46f14211821e17ba0fcccfd090200340e981c51a1233c47038743238615ba0c0c0071a02002c0c040cd800e3404ace810f001a002c5ea802103f24f5406641f9800e2162012c00b17aa0a6c8fe8469000e3404032800d17c234340128d0908de11d46828d03081a47ac1da863b097100965f08d0d053633b40038d0100164ec467f80251a0a10345018829248900960058bd5016e001c6808023021e33d423583f71a060b1cace40078042003401280b702b2001a0a8c021001a05443a7402580162f5401185b7021e33d414a888b053e342a003c023021e33d414a800b17aa16dc67680250b5a342c14f919f08f2340c6848a03000e341429e9178804b33b4011810f19ea0a542db80251a1a11ec0a9825c804b33b40038d050046043c67a829500162f5415d800d1a1612142dc83f1112e467c8c68d031a12280c0128cf723d2478c3788d5f23fa33fc209845509650096ae686e30c0e0094420927d09f1001e011810f19ea0a540058bd50b6e0fac236888b000d043e08782b71a1a008c0fc8d05056a33f41578cf7052216dc0058bd51a16100c679807900ae00ec13e820900d61bc437b92110e9a4394914825705860cc430d879083f3043c1578cf7056e343401185b700162f54685865d19e6025412b85f90bf61d2c681920d109a357c67f410f80c600340878d0523d6340c10881f91a0108460878d0500c60034240821083f3043c6828063001a07e468484830423212406c41f9821e34140318d0b0046002c5ea800d001e03642428d0d0b620a64443919e821f018c01182bb001a342c00780d903f21584680810f042208da0fcc00b17aa342c01185b70042003412d8d010b9612342438d0d1a12340c119815903f2110a12dc5ad00162f5420180230cc200340878d0d0922122c6848d03249a48043bb9185040233c212bc2930e8908162fd825a83f3074467640b5807a0fdc3e04023804633e2030c3eb1101) (ReplayFast.packedGroup 6 0x325e30a824e941b4a7c5068daa889f18c433584930e5210942274729802a18c43358db325521ca4305905d0d060cc2648c2d11b65135601684d4991f47248b4881086df1a141b7848925952bce0978af2991b0e045a84c8ba22a441c2988f0899130bac17181408e33005438c48a78c82229a643c25b0c15321619d86490db1320e3838c02941b163cac3450f941e143c5064c7f8c824cba484c31f032d096602082810412023c484825897cf005409d951a8e7b1cf45f3438586ae0e1263ec5510a4d31de0868c7698f714bc21d4c778a5e05f263ac30b0a4d31c605181bc98df054c72d4c6da1f640542dc90de98d30cbcaa2914a9813302475245978b2e1372456c8ad1d31319e2f395f098cb14ac0fc4c63873a16aa630c6170cc5317e2818ece98b330247514c558d1e0c84adf4c4d95be208e2f48bae85970b2c67288232245312e37290fa9893182c30882b32b7d2bc615888b285972bc41658cd2988756c48fd93d2987f07c46f64c3d8d761a0c2d34c398d063c3261bd0fb21ce17ec8274c3588921e623cecf5f1d3a059465647938f261e72619cc33034606846f34c338006067c6a34c31923624442ac8928985f196c330909498574f5c1434c2580fe4f823c9c793034a067c6914bef97de274a611cc231af603bc6b54c2381c2038c8324c21881653a260ecc1d00e10d2636b8348983f0d842058c1d818a0f4a128c3e304a1305e888912707be44e260ac0ef182912262a0848906dd30560768f4298273d746be81a11dfd0d1606387630689157e2af8f88982311ac224849b244a024a606c4fd09f641fa604cc090a0613ec86c4c09a1b613f48784bff879a51aa535c4c514d5134634784d309a200ca396cd170e5a34642268ebc8ae31b642b8449f88e2197c24f4bfda29e53ca5fcc4f102892fd62c882670c1900e6035888b0072000a41cc48b10712fce03b923e97e3081c434431d83be0c743d148ed8182035425c48d791ae23b44714bef93c615644e44be5a8ea2e8a5f0c1c703a2397a5eec05900b639ea02fc05f009a577a3e4c7c900052f6689d865d21152f5e5e68bd30bb62f125eac6d92ada1b6a40bd4bb15bd1b9640b86e4975b039406e8d429717223492f92cc96bb13dc27d8e9e96971a1c34585d09627099c10d4af38d76142c6e44aef82ee242a576d39723de1cc250dc335143519d62f58674953757246a6819f1a692a3600b95c294eb1b84393822891b304ac46c4a4782ee4882520c2d10b5619cc230828e945719741a74a1183b217c2501cbfd02d236ba4e0c16717e525663a982889293093476c48d791ae23b6197833711d9248e1ee806a92170cbc84448d185ba4baa460cded0fde397a45ec8bd1e8e19747c848bd8cc2196c7a748b9a13a418c32f90a4916f147457e429d85420a747f748b5951a07c449147eb86ee08dc15b8ec68fcf1f9c3f548b38d0e1a345f648b18236486a44ec68b0d0e1a3410b93d71dba174244cc11f0331141626285590a092246a6191a488a3154422847b781da1eda165c3e9059502ce23880b290ff21fc8e141cb8396556a446c4731b61182602f860890f311b443c40238206008a445c037204d116623f8458910f122c898406380c6508a27cc1b509f1142620c87a083bb06b4284419b83ba066a230c0f708c1220e02e92fc8f6701643d9488181c242e243fd36d1625218e0b18c5890b3182c308848f2765096e2a2825a90a7103c3d04851852a21a2402c0e1216e023a3dec3e30f790fbe0e986c725c1095e12b880507de0f9c1f08cc284af095c42883fb07e63332428d0fd080232fa12bc25721fd213e341868b08a919d635886752649213615e86210cc921261978842908f04b46f4484588464904210484385c246b2420c1f12a5920f6a2486fe905b12fcab7482b8bbe15d46f04829825a4cd2413c5df077a440a12bc257223d208615a83770645033e0679234903f0b74971481ba08635fc13f9068902f205c5e48625179d205e30c861d178d1b965e68bd30c2e2f422bcc847193d049e103805b0506010403a87330af21bf437786e5251a049c11348118c82300a248c30b0921203e308860b0f9f0acc32a451b8a362adc28a8b2a8e4313c4390470f8e1e1f3c689480d82a605ca3ecc26f04351f067928e6d02ca31ca15ac2b5046d1e6e0f891bc8f2f0bdc34386be8f1f15d497d478388da12723b8c043070a568c04847598cfa167a3aac7190c211d3e20b83aa8e9b17a42f38af88e9305940b38bee8e8b1534953474387fa166c438406580ca54aa39eccc308923302396cd171d551c8602a940f07611c3e04287cf1cc20a0c73e470b86d60f4a374c01b005a050a371c2b520e518a609d81352575189e02a8ef88aff15fc096812b1381186ea8586b48c1303e499145f18e421b6a2f7cf151a720a0479145e5865e0cdc52f45d788fe10ea2dbc2a1140116be23a91e68b5302f406381fe8adf49fca9983228ac3044c0ca455f9a9a112c7ba453d80a2510229bcf830896351a284c11303aa065227cc0f3096b0144050445188a22daa248cb5d05f111462a78b172b1e11445d9852115c111462a4850b08a212445c54173825605ca248c4c517520ef435081530a1111561b583d688a32eb4276854f0a924c7ca828ba306fa113c2288493093202145d8866b03fa18e421f95930f2d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1774a5a44d3a2a62d820c5c2eb067a062c195418d89a615940c685469d8b0a4435a4d07801e341a75ed1571a0d3ad69f68b829d671a2c17282e71b5d3aae67e83509d3f247c97389d89cdf0a6c2ee87fe83230644a634a819cde154474c439f873e0e3c6814a099502210c5044e999f7e4532744c2f705fa04ec6814e87879a2f9a737c00f10fe39bc4948e870d5e39bc78182911b6a15246184e8791d239be7378e891d0e3a642be8ad29d330b8c781959306a20cb41928175034e3a3e092800c9d133a1c2be959306a20cbc51c43ef88fa0fba743c6990d6a145c53c4e838d3253d435a4e7d84a63cca516c517145934ee1728d3a9cdf4e4c7378e798d32532435a4e6fa5ce247ca2888c69ccb0f3c2b44d7da6f235f2731cd070b4a1a2c8ab4e61a8860b441bb9455051d38de0468e369caf0c4411b4e4fa976453265fc39505ca2372412c82526fe32fc1fa8ccc9c8f548465383f1215d38de09680029c63003c43f4e01a61228f2667c335199d37ce69685d09be3031416b4ddba86e09126e7c8951de61b5a6e6c2ad0491371e323843a9b8b53ec0a14dc38b024d941b094a69b8318f43354dbf853617848a74db185aa57ba6d7ccfb0b4d36a606180d7096d34be46e8d2e9b4f2654199899e9b43368478981a11f25369644a866a99fb07c449044ad88c219c21c9c5ab072633f2252c4ad094a03626cdd1a329f535fe98b804b014a029c20e888f003a22526bed3170096108a6bcc4830cd535de69a82449aeb0b447154d7397ca2e026b8d54d2b42108a6b6c4cf0d1d1bae06086ea9ad715242b344cb89961a3a6b2c39f0846013427a4ca1894e12bc06c4c25a676107257bc265050d284e677866a91bb04fc50948db91b6156446e4adb9d2e05946534ad5879e174a569c51716d52b461e780d89573044c0cc4597897e165a52dc51716cd284e09c803291ef2b6c1a742af80de0aba058c29701611d3608981428a671d342998a5714b60d0a299c74d0a66328457b88f70afb07c498c45338a661d342a683430bce296c56a833528422b2a299c533135e15f455c8a130a922b4a509c74d14ae0cd4a108ac48a6715444778ab90a66153456948ef95be143e6b2850f11de284c2a48a4715a123be6128d65030a23ba287cd65229a143c17083370d3214740c38ab49acb0bcc5704d61a8a22582667c34f05764f72561cad10ab22b0a612c551199d2bde1a1874d8e9a57c256dc65d0d951d361798ae90e9a2bda50dc6430c8a03624fcc66121d1179650d85e513f1121e3219349090e300a50dc32f143523967518cb702ca3d92406c21704ed0c5e856938685e730942a48adb062e34f4179915d008a04a447293330a162b0c478880d135905ce0f8817295b70bcc18b8d3d0d4e30942a7915d05a24ccca88867309ca030407b94d905160c6c34785731ac1239656d88e49ac32b4456192231359264e3188993066135764ce9451129523669988d5d238520263538311101219ca18bcc251a7a15248ae855111b20c5c56d8ad102ee358218bc31711c9321e3188331252a1a1c3418c87064934f669e8ade8bfb18c494a866b0a92359c2fe4d3d8d32205c35a4d39884e13140bb8538901312b44044c998aa223c2506d45112b9264e64c8a0c91b323644c94af5a0321b6256dd2e713390bce179933311e7359456b881711e5236646c92e492bf2b5c69c85e70d661a5c56142f394aa0bcc56b8af51a7a35ac56e81f106a20cb49c191a927a6257c30a93b715b65064126915125ce26b26b5cd3d11e12bd656b850b15ea23ce9fe8ade85e70bcc98388f295eb453457a4317909223ba179cd3d11e60c2c52a8a13135a0cbc16e835105e623c40cf83169abb079c50ad4b1067d23ce69e850b1aba2854479914d18992fae16482cf01b123ce52b832f11e52e2e2988b8a8e7b1cf49bd8447089a2faa6b4c6db29821b62650cca115cf2b9c28b8ac49acb34e457a4c9d993a3d226b0c90b1425357635b8ade9ab308cc9af4a19848e28641214d4f848e095612a8242943303ec0384a15942a286269ec55118490bb6176870a8ccf179c3334aab95562b4a69dc6e905f534e68a98aca99ab03d4052480d83e22032612cf0119a9005600a8c2489a300542684bd5802a2f5242cc01510b134d600a926c8eab00543aa4d2f802a541a0e7c015039d0b1600a82c49a5b005495d4629802a18a2163c015058d34a600a91ea901300544044d27802a581a692c0152c09348e00a96029a43005477d4d17802a557a68ac015295d344e00a94649a230054ab94d0d802a3b12685c0152ad90c2600a83089a130054aa44d07802a5472682c0151ae5340e00a9518894700542514d01802a52e267fc015298933f600a8f0499f7005498d4cf9802a493a67bc01522bd33d600a922699e7005492d42d3802a0b4a678c0151c6133be00a905c99db00549424cdb802a45fa06cc01501b100ce00a8032899f0054267425b8c623ac4134868b0d064a7c194825b0dad335656f8ccf8a264532479c2c311e514ce299800c85630ac41984cb384a617fa657c0152aea1db48e14cab8d0e1a2c1728331229236aa654c2791dba0ac436c4ca58c6251b439445d98b12176250bc2230eb1285650a85e7142d32867108ac494b7296c2f38a5c993f2d2c2e9848d0e15326e170930c99330ac48f8836f2b6d) (ReplayFast.packedGroup 6 0x1c1c42e823b18263f0c4128b8722fe3f2c7e883e91f8d304e258834103fa304c8bf90a31e7e3d842f4859b104a433a79fcf3f0cc23d8a8bfc7e70bca1f7c2f4802498270d045c390a11826235a42ec85d1eb620928bcce471c3b0bf42a481fd0dea159c0fc885d0a562e1c43b8e1d0f3945c696993bd178d45b6a4084de8a770f3420e853b06e54596277841ea2bf191c21b860aa2871a2c8928d02a2771a7c8108baaa26f2f1430c8bbe9df33be42f085e7177544c670e8b86a25f286c2e9482996522d6c414893ca24b10cc308508da11a2eba6b9cd730d99347668e8b24a11b2cf458a8ba1191a2e9a816c41b1e16197a75acb2717822f243c78b5697272e4c6e48b4c99bb33745e24eaf88be0eca70ece010bb635ca700ceb5175121b6892902d10da3fa26decb57285a2f0268ecb53178e32345df4ce5ab3a0d8c21b84b7083533861e6911e978712149404bbd80e2013417e4b439b1e1e524c2cbbd13092c6e5a1837b16352ef65e18e01177933764978b8f148e28fa032ca8d00c9330e2988cdc91833e3c1f58f7e880b23040b58dbc87f70fec662840507f20ffc6614cc9a71e4ddc9d6908c8f8f3abc61447c589620eac67044018f8a1f1c70e43fb998a10041fd83f319c910066648401221933a62a885248e9334743a48d4899c323cc662ccc519c20fd41fb8ce899c333841fe9138a25b15442a983aa8fdf1fbc61445d98c5e1762883c1530e1d2db65e1818516d93abe76483f71d5d133634684cd11ba0bea870c58906e604742e690e105c656fc3095089a20e31ca40bd089102d44862588794a11352ec844511f84760f6a859d00302d239b2640ca01248e03746bd4c7998f216cc2dc90b298f33ff42d89008829f053c63c85b11901447650d8235180610dc06c5117a28e2eba888c66b216e182a883cffd07d64002003c0070c190c5e8fd831685670acc13850fd8c1a183c0418718998b444488484031989439e02a8dc4876301541d850e18b96491285cc45f25e142de22b9536829f16cc0a74e9ba1423a6c1809004a13700bc00e8142a13340e417e509785c60034a4780550e992fb63b182e309a12b0e05080c317d920965618ae08597209416550958bc617a44c18bbb261228ea846d3772735422e5bd8b970ab22f4a723c071027e0bf2656ce471959422628a8b68a0ff0e8c2584bd9840e049cafb465f97b2450c849865f227141b63ca906b8a9e12c2575caeb15b932b665690bf07d642c2834c68b06e5418e703924528bd417e0a98b6ea0bb054c5975059a3f656c436d4abf959a23e49878abea093054c5b4504384a625aa5c3cb67176215645c34101820212da81ec82d16a540a615686509eb7391c7ad41cfa6d213c40e74b718a2e2dc25c6c92d02ee2e32813c2f313691ac699386b0993f4cc431b8c9ea0331a543595015856e1b62806c33727c519ee269834289c319ec2704a698d0e3b7418d86d8831306245344ff78a7a0a3a617c3290f52158257bc2d115ed1a5e34b8c2e9fe304a45124fe3849a54fa7dfc1f112493ef630f8dac9f5f3ebc7304da79b4e278a7d4c2d11f51398e98a8e629f770bcc5604fb9994219ca638ce4119d205ac7ca41d7a3f242b437a80c103ae31c27d7ca4103934c540e483089aff4de46bf4fad83e2233a7d4c287051e0ddcac84fa5874616aa697d3152aba52342d583a91a5d3d8648f81f11511143e357850e893f03bc24f45058d3a14127aec0ed1ec12bc60768f5c9213077c4844ae985e62ba218dc31b15e13e8e0db84ef0289061e34e818686730c7c19c442d885a18322dbc03b0b6d02ee02b80ba842303841084d2780fa349a53ec6a514f93e7e103928a9f230fc4ada48a381d6228a010c1c700411efe00d87be9a47530c691429b853644da7b0c46d26d53d760e381f6839f4c540e74d25a9863492689d4c31a253d6e85590b107be42fa7a8c055083d3d2628e8a249e6702649e54f2386e61a142ea4f158466086a789c7a929053c26147828d059209e2782c3671adb01541d94a1d8d5635b24fdc37f06fa28723b7c76f066a27ea77fcd2d043535b66968d6c868b03241a2462785c6189c0064efb82a629f2535c33d067633d2534ca6b14d1284650886da8e371c6c20e4ef38d5e0a4435b4ef189a657c2617c4d30d652f666178bd89dcb08cc779475d879a0f6a269c6990d6a1d747728e991c9e55f472784d30d32318c7784ef9978617745e54ef7a7ce2dca54bca970bba2a725b9cb6d0bba2dca77ac3cd083d0e261c485e12ba13bce132821a9ab335642674ef19b7e1ad2777c75324753b7e5cf85dd17491d7676f914c871324cc2ee892c8027004c3ae83889dcb179c9ac4edf89a6296a1a4c483090a0d226acc2651ab130ae242865289a73a642a884d31d3230ac2a78a809daf1ab4a7d4477868207f40f4420588ee0812615ce990a9e134c168867309a63b7c76b8edf09a61abc1688c2a9dbf134c72784af05a23a6476f82e3021e0a3c75f80a09dbf3a642a88e991c623b7c5698517122215f453c4edf8d5e0c34781845108853b6e2ee87e49b0b4e1c8a881831b0a036276bc2d1051e510c44e905905f53b561bb82868137026ca0a4ecf8842108c1e683b29d8f025ca0a4a8185a22a04a214c2b98565752540c3771bb51fd6148914c8fcb1f943fa44d39d32393c6318a8109a6)) (q (ReplayFast.packedGroup 6 0x75c0cc4373969e012c0bf8abd17ba0844571841b00460dca60bc58f1299304e2c58f2286e7154417b82430d1a1a1c345873b18920dcc1488ef11d12355c3ee4b4f82fe2af45ee8b4f15c71544289911315c60eac6648fc304a12f7655e821115d22d3c025806f15ca10541568b5982fe15441488b5904861cec6ab42ad855a0b5a5acc3410fbe438c8748d870892258a572cae508352d3e210802304952ba60bf8abd0aa2144c2588ae304a21e541d58bbd1d4255aa572c48516a92af663e817e842308440bf80831d1200c4229944305fa221c0dd828c8423084417b49fd8ede46dc39ac9fd0e6918d620d825111dd0b1e3e986ca842305fc0418e8900622b941b18551003a122c1a08687157a075c574945d1d660a445a78fa100462d5432c84af0a9a159c21f8635058e18bc11b81bf04222c2484f4211a27e2f748938da32126418423c821096ab12dc037841e969f05fc0418e8906c6106a574c17f01063a2455e83630aa2122c28d8ae304a212cc07e8cc895cb181c13b4ae3868232fa55ec68702fe154460949fd866e0cd44fe4abb96b22d3c5aa406980d2100c8198cd087db138c59e43e1a8262a42128c25107da0f8488683e72205295e5718ae515d24e2c52b425184a2305a555c58f09be138c6e484bd06e610e4555425184a244241f490fe87c30fcc1f0912294a32aec55e8fbb27162942407ccbb21da0fac86e43cb86d20f2c40747db86d251aa393d5ff050d1afe0058c4a8b33148c2898567085643c228cc7e70ede14641bf84e286f73b6c1bd8b4689873f34866859b21e5089e778952500ea1f4c1a082ef05ee3f1416c859900820a0410486bf0fb6089c34f87270d02130c3704fd1947e2f0454c8bc529ee2ee27e5c9331486291c5c84b45968a2d5a28cc7d30a321dba3d7c24b0f5e091a2bcc5790bc93f1e2b3859b2262433a7b1cef10dca2f34a098a9e9e1b10ac2b3904d2366549277cc6110566182a1bdc37b06fe2c7a76dc37d06fe2bfa723d309177d1afe35f896a99c34cb43f24667a29e199c3ff4cdda42653ca416ccdd105a1a7c8108b79207a24da416cb7b16ae20b449c4cdd96fe2d6c416893c97af53c419a8e4a88873bc4326844294e33be45eb4a278bce289a517d0c52262430a4ffc337066a27fa456c1f115211ac63e9876f0a3a235c3e98b090ede04b43584199852222b20bfc17f03320bf417b8cdd2131289e517882d144e212453844778dea2ae42b3847697274f8c5c94cdd80da07f437a81f90d0e304e35e852696131f9c76d87d2901b1f4c70e447f8b1e44bca7e41cf86e611fc21c84b7018217620bfc54f02fe073c1689438839f066417b817f039e4c541cf41cf83320bdc3468e4702fe462434582fd0dea073c2a7875300de0b942a48ab90ace11dc98a9439051a237416488af19c209e41e58ce506e5073e0fe81f882ff46240cc82f70d16391c786868728ba0d0417e931d101a073c0378b090dea152455c856708ee304c0bf82c70c6632843354c138ace0d0477887d30856428c8678fcf0b3633720e7c2e52312091c12581cf059a0e7c46e8ef5046d20368c4868728ba0d044068b09873e003c60990a2901b1a1c584854f00de462409f86f5014e51741a0868b0a922ae42b384771ec61cec11d8fc70a92159c17290a3101a003c11a88dd079a2ffc88e8c2b08353f1e3ef87e70fa6304c6ab85e714b53d8e2b3834104860b5c064953b055a37cc77887d3101938762b38b690856054c7524c13abe21f4a584c1fd0865073e1a081ce94c70f7c8684a6187d20f8c86549fb82a62dea418cb2712ca2ca4a138a6690372c2419a8a629017415466446bf96a64a6c51445efa19a32dc1fe90f28af31f9c3f28c130aea1674415837f13f60cbc53044438dca42921a2cf6311fd06660cc80bd0ec60d145de81cfa56207f42bc8831101506660cc8ef105ee1a1c17181cf0bde1afc22145ef8a4a073e2f782f70d0e3cfc17282fd03fa23740e786bf1035073e2f78f3f2af6073c70e45efa31217bc0cc8fc71de21b0c221c5130682427ca8484429f8f17bc2924fc381fa2ef27b1ca21161a1e6c53345efa31217ba406d0a3226242822f7c34103323bc40fe82fd05ee04fc346868705ca20347238433177a03ec06185ef26a61b0440b8d5720ce255a6f8c0c3046d319606b8df0833307f40cc82fd1e7e3194292843298cb066417b86871e7e0b9c0fe8e470c3e1afc6324f3f977a4d4c07d828e9c8f13bc17e4cbf8bca427a609c7e50bbe1f9a4a8ced92b9e18bc81d494daa3e182a45cc0c110bb15242ec481b805e187c632467581a6030416b45d9832a271a2b6d0ad24620c920ccc1fd05fa0bdc34381992072013435e852d08671bd40fc419985ee0bf40cc8cbf2579066617b82fd022a462417288dd0a92066409f868b0d0e1a342b68c49086e10cc8b485d90dea159c23b8d350bde030c31a8e470c1a1cec12045ef846e28622b6c2f705fa04548c482e50a92066409f86870d1a45e406180c1018a09c40ac9143027e029c8c48271068207f42b681f9115e1afc0fe88ef102e355c833894d12fe19d44a8456da31209c409f80a709620d040fe88dd0a9215b42788c13046e19541ec885d115e3cfc45c81fd0fca1f7c38785ef2b26187440d45ef860217ba79fcb871d35304e05384b123120d040fe8a1921c2) (q (ReplayFast.packedGroup 6 0x421c3ed836120da23ca3edc76311ba00323e2c4b107f61f6a2f7c17f0616144c29687c51186154c289852d11de0d040fe85190bde32dc7b282f902d63862461c17f0616144c29687c50aa6003484d82f90fb6332482a8cc4900f15844e347db92be23e452e8af9115a4c621bdd11706f644223cbd2451bc619aa3b7d2d5209d1d3ea46880700e21eba360c04f22c6519c03846bf882e1eba2cec6b50fa50ec63268ef10682167217cd09b0761032677880c901960be228cc8d70ede04b428c46539442299c310c849160d16d6296851321e516763e986be8af3445c56f451b8af22882248c957220e29fa223c7af143237c45de4443aad60ab21c8c7d30ede4f9c39a438da29e1ffc9ef8e4a86e72f5c3e9436da29a1f4a17cc65305f105fe8c4817e8573163c305422781ae50720ebca7328262d6a0ccd023057250720bfc17f0332075c7448081002e009c063800f256243f4778822706da19ac1b986c30832482c3ce4373801e020c0408341117e1f4c61b436d8332075c0bf8e89262a020400b802721fa3bc4ac582f981020d0445f87dd1032231446187d320ad089e0bf81d71d12020400b8027033243f4778855127f222aa0ebc19903ae0db41b8822705a2510c9eb8242844f0db417c9589044d0be61c885aa844f0d040cc836d03ae0dc4018827705f2146c778888f15c6089c1ba836306c20e349518373088612442ba859d0b4216c486a90471b0617ec140898a86e70d0487d905121be549431085b50d95089e0bf819903ae0db41b88ef10aa20be401882770a36223c1aa801d0aa60d0457180a306e6110c22384910aea15e41c0859d208a089c6c0457994ce25949c88b2486e7434c8289367238e549217cc17f0332075c1b683711de215443e986c30d7a142c343837305f10dc600e802f006243f41b882f705a2098c5ff823704850dc6a9c866c86db075c0cc837106da0bdca21889d1cc10db60bf81d70af2444c0cc8371225a0db2310c4911489166687d90df07e232f22bcc6bd27f21a1ca5e436d806209dc77883410aa216ac9fc88ef0fa62b8c2898523219a0db482543718b1e0dc430582f70fb63982248c989178e4c245e6444796a62d343128b5a86db0dfc1b644439492293a1e5d329178d0dc600e802f00623ab460b90fd086e09c4a9c80c32a950db65a990431451075e517803103320d040bf81d715d20d841b685a707960dc4305844708861e5c20887ae888f05fc2a8876f0e6a14443f287350d4215443b784bf0fce27f468d81252a8d0dc61e581d706da0d842d3817f0aa22ba40188199088e15e4310834104ee12442a68370892312442cc89850bc642545da45998bd2177c5d24491a1a243ec61b8b1b28f62d2455d444783ae0db40bf8ae90332182a1e5c1d706da0d842d3817f0aa22ba40cc8341079a12c43058ef1088e23bc28985230795111e1e6859887971f4c88b90e883af111c0bf81990796075c36084910f2e00bc01884470056075c67d817f0d8215443a787ae892300c42a88ef106821f4c37287af082e1242360c4470332146a31ac5b30b62402a223c34102fe0f2c7788199088e1544ac587d30dca18d2223d46b05ed075e0eb82f70d1a41a21b8c34109622bac1b890ef21a641445288a5728f6111c505895a8c6b14b428990f483af562c0eb46219e7e1eba1b8c5e506822bac5288a5723ae434c1c08aae83af05fc1b1855106e210941e58ef103320d043e981d70b4e146c37290d321f61ee45388fd3289e166c5df451b97fe0bda248c29121e90f2e0cc858f0c16163c0cc83cb27ee146c31a806f19ca05fc0cc858f07964fdc28d86350872159c1ee8363257a154400e802f06820674285861f0832124417e812521fa0ddc12182850d82188489890eb21f23f3c808865b1f8e566a360c76f25921cd2248c567068206740258491024a27f4310913121b643ac86790f91b1216c432d844d164118862b390fb21ba43b48688d8b21ee3a9c02e847b00ea038c24a8e01170e074437d86210f2118d601887ae8a3705fc2a8851b0332163c1e593f702fe0d8c2a884b1257a0d042bc86350d82298486383f521ad1b0686e8a6321d918d631a8125092118d65558a5087970d8c95e843702fe0f2c55e8b5508350f2e2a884b111de148c12841d78aa2169c29181d6833305fc2a9817f03322ba41a083cb1d1200a40408017004e4ac48ca854d262a1b04778863510ee22fc44488550fba3a0440c46c18102032424790252b9e22521e5c17f03322ba4247803106da46541e586c1129a1b0c35e86870d520be4a8a865700c237324a6c0311dba510c77883410fa6153478646c1929a0b4412143cb833200c48ca817f0796123c36083cd22d6092420886c28d83123c1ec85998aa2149436043cb82fe06642a8834107963bc432687d3079a15342cc43cb83320db45a783cd07952d3e0cc8031232a007450c4ae981060da47444ae3947e2f14723898683330664517c55302fd18d674491870192195a0ccd58903310dce09289fc849728e41978a928423030c062865483af12c489686348333066417b82e503ae0b44a21955124d5075e0bf8abd0aa2066417b829105fa1a2c2d28ae903ae08440ddc1bb051d084688f903f0a9a28ba0ebc4211786092a0cccb4f02fe2af45ee834104222b8c1b98415009601b42a88b590476) (ReplayFast.packedGroup 6 0xe34032817f05ea002c18582b907da08fc11e83c5027604f41b683b308160d8c01885d30c8a190c138902486db0f7420d83cd027a0db4712854d22f50db614883410cbe0e441b643ed826a04ec09e8ecf07da08cc23b841f076616741b34477879a46544428be687db09142bc802302060f34442866717cd0ae61c68065027604f40bf82f500161d8c3a48be7079a15341f6823d1d9e107c8b08365085e0ae21f6c00b00ca1d8c0bf82f50e922f9c1e6813b0b120e3409e830b0ba6175434283ed0af201bc20a847f1826060c44395d287db0f342c485d50d0a1534767806f047e012c23f8d670522393421584aa871b154c032436da1ea43cc7e6900f0986566a032c38d09de05fc0058065071a153c11e836d078b214c20a83c486db002c0bf82f500ca08f41c6830b0a9e0fb411f8753051e01bc1b684770b2f23143e944778a920d0437a84771c3914f6a6d94d48a671a6436586b316e2179c50482c3127511de52d935927be2b4a1b6c3410ea611dc205836d0b5a43648748d8721e63f34837900f08da01d4071800f040e4d840df912e88ef152420d91690b2d0fb63b1874910461f6c1e683c595ca174a1c6c17f00ca08f411f800b00de01b417a858906161ba46e281430e9a1a441e28753051e14f41f688530ba618543228533068209c423b837329da53c46a8838d206a0afca7944779aae1f7c23b4533864a14cc196838d29b6203229ec50b00c2174c30a853308ee1f4c3f388d7144e1ada299c325065a11de35a86cb10190fb69438291205a45345d743c580160194036817f0286009c11e823f00de0c2c2a583ed10a6105420c912f0522159c23b861324960f147818b890957550c4bf43c583fa564c7ca83c517450fb60bf8589001601940368dc50d220c2c2558375024a0a4435a83ec895705fc2c4800b00ca01b46e2854b0d22050c11f806f061612ac309853d0a4e14ca29ec37329e20e3408e851105862462299d02d0d6a14ca255c143013e149c1488567205a25f45c3954280cb05fc17a85890016019441484ab027204fc2a787430a7a0e3c27584070d1e16d480b87ef11b91d0e27784aa8a7b107c1e683cf0a79199e2c48233043609aca044597868245343e98831219a438c2258d868a7b4a0425b8245017a08cc46e44ab9052426c25580551d5d12ae0bf830b0a4e20a40bf830b00160194255853d09260494333828d051e093415d883d068245343e9859721e5199e3a1837329da53c43338cdc8e870d048a687d3101a43346c38cb721e63f34a6d87430cba165a255c5890a9612ac293901708ee107c22b8858905320a427988b8918b145c39a48c394b6319c9ac48b99052002c41dc4ef084520a6032817f0b12002c185909b105201541d981430a96009c41d8f33085a098c2938421079e11dc06c483da9e2452c7a48a310a2228a241dc065213601541d985890dd2116c77c482982fe0c2c00585270845165e1a78597155104760d98b5a80cb05fc17a800b0ec6019402a87491046426c757811c90470e3c46e47498b121d2208ec06500aa0dd4309817f024a1624005830b2136439c1d986910a960474210850b0d6a2e64403c4e30365165e34f8807069e19fc5398a990b2e29fa406c93d13222aa40f88828900f137c0d9c1b31219139ea7590c8839f0e0482e411d82fe0bd48bd811d048a19d440340658c261d8c0bf82f50b12002c185880d05ae09141198065083e149c09c84e711ba153c0e74065901a0b5c0fe856d0ec616241e6840d0b9a23741488dc500a24534032480d8ec6162420e8423079a149c27388dd023a1f621dac3b51b1e182a405ca67066a2ca23f7c58904662c4a16bc103219220ec16b45ef930e17bc3e2d42f15311df619a8aa28ea3035c113946e8e1f1c3c0b0877c8e9308cc3ec461385c61d8c2c48e2b1d6209a416787a9143517be5e09213153117b6294880a8b6b16742bcc579048916762c482330e76172468286128af3008c2e9453392722d5cab88b968a3344dc5e043b182a62dfa1b0d40b0bb10bbe3a48c6b050632720d9c57d14e501966358749193a0a0c46589570afa2642005c17f06160194005836126a608fc11e81b305de154429642ef833a0bbc2a885131fd6368c849902f00824a341418207107906ce2958533076206cc9a9851905f64c7434686870d160b9427a804f1a0a0a3c62445198a660d040d9800b0f42153c28c87d30af243b2299c1b305c6003498e804d117201c228cc5330016147c0fe8f952642564a0d9c51905c6003402680710e9a2ab2032c17f06160d8411f823d00ca15440d988ef06824d4c289852d0b3a0bec1ed87510aa60eac1bd85ed0b6a3fac8498da3051e0a0c3ef459d8a5a144c0ce88ef06824d4c90487a10aa60eac1bd85ed0b6a3fac7ca909323aa368a032c17f06160d8411e81b30a32167417d83db0a561a3427a854f009e01922cec1b30a3223bc1a0804d00e20304117852b102e152440683410bda1a642ce90f28a3307f447783410a2614b428c8f6521e63d842f6882283670b8c006804d00e203044e381b3022603040ca85490e990d862f7855106c1101620287ef181517b62f685eb173d0d860bf830b0a5605fc0fe830b118617bc2a787c5210e2a34ad588ef102e41b41b0861f11ba301a461c5ef0aa205fc185852b0bde05fc185854f0f8a)))) (q (q (ReplayFast.packedGroup 6 0x6662be8934819329c4359406da15a271c0f1832480170194171817f0dd220842b6830b001629c480c83c513222f4ca3b8aa8801705fc185812505c6019400583d1036617bc036823f05ae139c33a83250e9a158402a854b0846142c1198b190702201a036c17f0616019409283d10bde06cc17186e91042002c122806d00de1d344e3832501aa0cb40cc80c90a9612dc1b68b19070211dca79880688ef07f42ed88bd19fa2a7a064c0c929e653b49098a9087a31a5435a8dbf0d650e4626794fc86db0db45e4878f164d0db61b683d10702138497d436d953e323453342339d6a138c3dc83810c3a25944528a6681932e4c5d7406582fe0c2c0328ef101921f4c1b6817f0616019477880c904650e3611f8958819301940bf830b05c60c5c0648ebf0a9a3bc429382910ace10ac2a98fe9227e3b2c1d8821b0b36443ca4e913504bf054c5af421b8d3e1f146b940c981920b8c1c6817f001a1d8c032800b04364c7446e882307220f342e9823d22c9086e0bf8317001a0b8c032830b0016097c778852705220ab410d832d064a1d340368f50871b1634772425f819200340bf825f047217342e28dc500a20a3a12fc17f0616149c032800b079e05fc064876305c600341c693c504c20c2c18b825e88872d1c5b7930f125d097e778829104be0ab410d832d064a1d340368055048a108c6768fed2a26166c7d5421b9de2086a1c6c3290f521d345f58518855b07f4ac983b11cb5097e77882359ec22f1498c8a9884671f4c10dd13b175d03260bf830b046631f4064420f9de2293c554952522950326119817f06160194778820f0fa60d042a880c9047208f425d821b05f60b9c30f84ab29da53c45fe8a03057e05bc649421b826a187c14884aa819305fc18582330aa20194778820f0fa603241a0836100160ab417d81350c3e086c12284770985086e17d86292a7a110c10d8e870ba508ce0bf830b00ca3bc410787d30192002c11984cd047208d429984ef04be0bec343868b28d60e7c615871a84bf10342a4842b0ace0e3412f8bae8a6708b42858ef10fa60474299956f126e232c475939111c114ce33b867f06091336032820f001613340bf830b01920ab417d44cd846601940bf830b041e002c26684110ba6185477887d3071913360bf830b01920ab477887d3048a54f422185d3099a0f3409c813f1dfe2372266c50b1de220b2119c17f06160194778820f0fa603241a0800b04661a3417a889d055a08e4266839f09e90ab65a583db2ad60f341568d030a3301b412244cd88ee3864a9488cb08ff04b44b54477a9da53c49098bfc846705fc18580651de2083c3e980c90682002c17d8477046608e411e84bb0dea12ac23f88231dea237223fd4ed08fe53c223bc2fb00ca3bc40bf830b041e11dc11f84cd0dea1f4c1a085491c39130e26190f31d4641bc8b189f913f5133690e8ef10fa60d04374820304ee124425594ed08ff2ff415f847e895754a4ad68ea288ef0bec0bf830b00ca3bc410787d301920d0400585ad07ba091415d94952a7a11dc23f8139027e34b410d80330a9e208c26685490a7511fe77887d308fd11de8078cb71b0e412c44591db23d1083e0328129041d0d867788519178a504c54c420f80ca0b8c1b9817f001a0c2c005847702720d841c885d309de083a1e2c1fd2b261e9a107c32d064a05d423b856d1de2153c6be880b078a50a4429840b0a921cb421594990762083c3be4361801601941718373001a11dc277836088ef1ba4a47874d00da0914a5b84e706450e46a05885c86c3002c032817f05c60dcc1c88763001a04e409f83610d223bc4185854908561b345d943c5848a19d442e43b3876605c40b38c1a8767313c0b48e5086c334b426583611be50e4600682e30dd2425ca47874d00da108c16b824486e708d425d8f1280cb01940bf8373061631f2032c17f06e60ecc309830b0aa20e440bf837300ca0ecc17d82e70016187c80b861306821a1c2a984870aa216241e282c5079a175411c823d051e3b3c26d84b6878b0c2c036829129fd0ece1b98551202e11dc03282fb001605fc1d9806d047a1d7468143b380160dcc03282fb0b120ecc34383c51a060f342ea841f0e760d8c30843c585f616242a982e5003a0f14322864304e2153421d8610878b1a1c200437380ca002c1e290170c260bec1a0868705ce121c1b9839f0a9e187c2a48d6b03fa22640f48beb051e0a1c3a9826301b203dc04b841d079a0b121b9c37308ef31d40bf445991c20b0c5034373878a002c0bf845906e608e411e85cb1c1e0a3a1b9c17f078a019417d82e70016187c18582e50c26405c1ed83cd006601b412282bb08ee0dcc23fc34f29e111de1a0839129fd11660bf83c500ca0bec17382e50d0e405c2c4800b0ba2300c5ff8239047a00cc147805308b2108a1e2c17f061601941d983ed078a185423b85330a7911de1f6914d0a790fb63e9859722990f162c483c507d910062c4860d0e7617421f6cb4b05f50f1639d860c87370e6c40143b380ca00321b2c4010e7a058439642b983fa149c1488c0680cb05fc1858065027a149c03282b902fe0d9411f81ba871b536c1b6cb7f1086293a1b2c00b00ca0ae480b817f05ea1fbc5f383cd02760e3409e85891d9e107c1b283630c16190c217928104890ae615c817f0616019409e85268573) (ReplayFast.packedGroup 6 0x545c08e8235162a0e044038bb28463003484d820f001651846b6820f00ca003484d92aa843339bcaf8420f80ca0b8c3b1800b02fe0ab41078ea1291a0db2107c17f0616083c00582ad00ca0b8c3b1836d1a7608c412282cd1e260864016801b05de1ab426542ef9de20bba118c37704610db6410875106c235da107c17f0016083c156d3b90f420032107c17f061601941718763001a083c98e813f21fa1c64137860b11ba086e356933c841f00340bf830b00ca0be484d85130a5a0f5c6649517157d045ea4783610ac102e645688ea80cb05fc171806d00160c2c0328ef10172045c168854d1d7e003414781b1064a149c148856708560cb476591b30761045e05c8065025102e6005939300ca05fc18582e30ec602e410782d128860034147824d00a20db430a8639022e356421782450a9e1d4a08bc1fd1de201b484d852705221d340a182ad138e045c6b38a330a8e10ac10d8f93283222d21b6c88f0ce212a425a420f8172002c9c9806505c605fc1858373072218ec31c8f13049a083c2a78ef117421524778842b17661a7c1b64391a72605fc18580651de202e400582e306e6174c5d083cf079a1d8c006820f263a237409f8df31a5a3c54348824d0a9e1524215836d9de22ecc366877d10165344a4c420f801a0b8c3b18d3b291e0d843a68d350a3102e600582e30ec6083c05c82d1051e00349a98051048a172421785c31ab2371205cc2e300ca0dcc005820f0c763c4c13980310c0a05fc69d94a70d221854778806d0616205c29582ad0a923bc405c420f8016093c107436181a609cc3d4420f841e05fc18580651de20b8c006931d027e1524177c52b102e07f403685d90ace10ac0608f931d9601c40b28ce6841f0b8c03283730ba60b8c0068d3b21361d441e9406580160b8c3b1817f06163b64ae7826f001a083c03288dd267a10e43488bb308565094548406582fe002cae7862f1db209b403282ef041e0034185888f0ec6426c548866d057608e42e983cf01b219ac25485d7287a1eb2177c17f0016573c3178065001a0b8c1858ebf0466149c1e683630ba608f420f420f801618bc032869902fe3b641378763001a083c41188dd079a174c11e8b77083d083e34c817f06163b12064c2ef12ad01960bf800b0c5e573ca25948a801703240bf830b00ca3bc40058aa517a61b94a0941c9a7f607242d585a5291a0e8434486831e122b0c393400b82fe0c2c0328ef10016032410784cd001605fc18580651de21f4c06486e529b5083e77887d3078a083a005c39106c2002c0e4806502510d861b080651de205fc18580c90dca0e545e68bd115f211dc4c8836d049a532a23bc5e311490e560bf830b00ca0d84064938b1ec50e461b0817f061601947788391127a07c45e880c90dca2f342bd938313220db412685fe87230d84005800d05c60194778817f06160324372839100aa11dc1ca84eb0fb652ac348941084cb09941b644778e9a0c9419683c5a7c63d8a1c8c5ab00150d860328ef102fe0c2c55180c9153e15ec554869f0c320b8c365832d064609349df40c9a726002a032cea1001705fc185806500163bc437280c90fa60d845e491c717a50d86032800b1de205fc18586e501920d043e9864d07220d847b143919de23f421b0c5db21f50326032800b1de205fc18586e501920db41268361179e50645e0436182fe0c2c032800b01920db41268ef10dca0d845e8941917890d860bf830b00ca002c064836d049a0b8c77886e506c20e449c59419178d0e465b28bbe86db0b8c78982c9050d0d86778814b9546416c54f40c99de21b940648bc9154a40ac5e940c986c23bc40648a7117a22f344c888a91551032677884c327162a8c4bd8956801701940bf830b00160db406487d30296154422c84ab175e0e44af3857d11c10e4654f900d140d03261b6800b00ca05fc18583910aa203241e2847709c24f0451e8549171a242a23bc93314862a742a4890b02ee2e42064c69501921a54a03847727be579c51d4477a5fe2a521c8c0650d2a002c0bf830b08ee03241c88b6d0bba0d0a270ca97068511de0bf830b00ca002c1c8869526210e463f28695078a0e445218a9d06a23c0c17091aa878b1a540644391a7be0f121b6c00b00ca05fc185839106da0f4423b84cd949e12aeaf38aa888ef1f4c9f18aa52bce292a1e8ca9f2bce29121b6c17f0616019434a80c900ca1a540bf830b06da0c2c3598f3916890db6a03836d06850e460bf830b001601941c8814b8fa653543e985ef09861a6c36593e3131a2a94525958118d216cc0a5439182fe0c2c0328695072203221b6c3d10bce2d0428e8f0280170b5c005855100ca05fc1858477095629c41b68b5a89570b5c005854d08ee05fc18580650bde12ac26185db0d362a9419a908b0d99130e54f8bc9284e2622119c2e30ec604ec09a8be70e3208ca255c17f06160b5c23b84ab06db00340bf830b05ae002c23b85ef00ca04942a9836c895725ac5ab942714e511de032869502fe0c2c06482d702fe0c2c032839186860e442f383d19dee2d121c8c391078a178477b43c593062edca138a9487232d145a0938b14dd0b5e17182691c560b24789400b82fe0194185800b0a9206cc00642338fb209bc118c2311e25078e46186b483670b8c3b18139027e176438c87a904de0e42005c00b0019)) (q (ReplayFast.packedGroup 6 0x2e845d586011679095e84d919907ae095a22cc95711d62a8c5338a7f150e02340a984271a31083e919820e886f456c8e986d888672c9c6de8b7a885f4d2c8bb8a10823b047454c43b5876a292a207c401035706640d54401abce23821f6c8eb140e2a1c05c91bc87c3579c51b4315862a255a1e6ca91058a25fa1e2ca4b154a0ed64248b7a876309c48a480d301ae19241d8439183320e421d8c5710dbd0a6e49c8a4b05362a921caca99153e299c6468a7287230d449c18373865e251a1b8c7c3103220bc3cd8888862b23ac53380b926690b3e4ab894711961e6c4bb42c583324e0a14dc79b172d083e90d86da832f065c0ef818583c21b6a04bc08d03e2343a04ac6af030a002c7789315012a1904355858917ea025c17e820f1d5a153c744805f03fa149c219420f830a025c778800b012a20443558641262a57748e48487191e2ba4a1c82cf041e495a04bc1851de2002c04a864117ea16243559315012e3ab4aee8239051e027416294fb0065025e0c28ef100160254031c8110d564c54aee91c9090e323c1b4806304720a3a031c64117ea1624355806305ea014426840638c8257b4162809700c6083e2b2932e812b3a642a781851de24c54005829b2312083c74480950c620dc47d4420f830a0c541688699060a45349ac820f0d650db678d81b1077d0a6e357829b0aa21fd214dc1851de2002c14d80950c620b447fb866e86cf580402883be812b0c1404a43558e4e1844306801d1b8d0a6e1aa83050d5e453414d93c10ffd0d561aa82fb0d1a563c27a4359a0e61b5a1aac18505f61a2c778800b06aa18c4168854927d2182a1aac185001a1abc18282fb1de24c541cf88ef0d160ed418a823f09da448218ac185051e3bbc1434185830a0c167508ef085df1f246f742d786ce3062163c527083d0ab631892a906621b5c3358cef1b6509bea9c8db284cb15d42df424b8c3a229211ac6ab0c8216242e886410d5631fc37186d8830b3bc404a8e990d5e0614119c5490016153c118c63103c7078c3418dab0c1618c46d9866b2a7200c42eb420f8bce145c5b941e38c62264c36b41d78d561904200418580160254643833d001a1d8c31887f5263a04fc38c90fd0c1609bc46e84371a6a36ca04ac69903c501960f888c68017061404a800b1d424e4c03281c91cc106160bf830b00ca02547508ef10fa61694345948d068209dc0c28ebd22ae341c03e876f0fb906160bf830b012a52340328ea104ee3bc43e98341030a0d440ccc1f1124d06160fe89571546281c05c8e7c812b06140bf830b00ca025477887d3175628dc3fc95e712fd06160bf830b00ca0254778800b15462aa4503818512ae3f8ca2141858fa61fe4503409580160254a21824d02fe0c2c032819900160254a21824d030a45348a5806514590616549818514f102560bf830b00ca0fb404a41b393fe092a04ac17f06160254032800b03ae2ecc51b8a9117422e9c4bf85750d3e1b2cac08c690365075e76c824d033328dc8a58a908297251c4248972823b28fc4248b6e812b02540bf830b023a1544148411daa2e047404a806500163b64ae7862f0e76174c2a69168823b154c04ac5f902fe0c2c03283410016196408e814b0fa608d422c82e1062a093476c8ba70aea1a8c182819906a20d3cac980eb012a1b2c0d9c5b30b3d06660fe8aa901721b2c2d98f688297052c0cc869503662c2435941b38d2a0d04a8b850b1afa06cc35985dd1d562a2a0d9c1fd1ec234fc4bc891f011a2c3a0ccd5cf0c5e3b6439d85d322d22fa434886b50a920a420a5c8ef12a2052c58a823510562e9a0a5c69511de06cc10786b4823b05fc185811d001606642a7814b00ca1ac42548bb303ae1854a2b8a90829704742a7814a843322b4493419982fe0c2c40b819883af2e9c34d82c6833301940bf830b11de06645d0811d06821f4c29581fd1eca43cc05c85df19f906ce2f586b2833301940bf830b11de0664aeb85eb00ca04740bf830b0682338429590f28333083c8a6411d80160194317946112a101960058065023a3ebc08e82d71de20194005944306ee0b44147800d04ca05fc1718763061606642a68ebf17ce06c41aa89c7064a03546b3953303660f7412286710a12103c148842b10da45020ccc11d00160194540854f033106ce08e800b00ca39820ccc11d001a002c168828f00a2099416b806502fe0c2c84d81430b263b5a08ec2e30ec6047475e811d025204742a8817f06160a4408e855302fe0c2c2a681b303322e8410c861503ae3a3c10dcdc909c60e0458642198016086c2c7888f0432182a10dc11d0466003210cc00d023a15340bf830b00161d8c0928233086e3614196866d057608646e4834f150d08661a78a72833306cc0bf830b023a154c03281990c2a075c10c8ab1228908665dc8bc50f8a471a0d9c0652a2d066608e806502fe0b8c3b1830b001a0d6409a82330e32086c305411d80ca04740d98ea1033106ce171856f01aa1d44016885d1a7506660d98198841f147c57341b3836600320ccc17f0616047430a819907c22eca0ccc06502970864a8b411d841e04742d58ea118c634ec84b411d80ca0b8c0bf830b023a3bc45d9814b0332416c45a9318823b05fc005800d0366047411f866c836701940bf830b0a9206ca08ec00d024a05fc005820f06160194118850b28c2) (q (ReplayFast.packedGroup 6 0xe4413bca7f14e604ec8db426d8d820912133c54f0095097e53f8515153e29fc54386a302a60ef473a41cf8efe012c9fd81cf0b4a213c04a93fb0a9e14a4ab085a50d0616ac3608abf21721e520e7c04b27f6153c2898095039e152c0fad16d1679073e02580950a9e0e4409d417f8b76229209dc8eb025a29ca025c04b2312012c09d817e829755e43284143817a01c209dc1cf012a012c0a1950305fa0494148814b009607d417b8eb3027507d604a88aa8277050c02582fd027607d417b41438286012c8c441438096050c0bf42578a6e3dba118c63106b20cc20e7c04b260d072624c88fc83770eac17985130a4612c41bd414b823a052c54841438392012c0e782e505ce050c2a4804b260e06ec04a821b87c22a420ddc1bb039d07d61728446839f012c17e4143828601343d741bb812a04940dd82ce8393012c17b41bb876a0c520c4c19906a504f620088ad06a504d6374811681774abc77040979a56372c001404b8616025404b804b024a0bd437a813d0176073c09a836d0a9a062414881bb175e347410d81c8826b002c04b804b05ea02eca0d8763026a04ec094871903ea36cc39486310c660b54694866a83eb02ec04b804b012a0c2c0e7813d2119073e7508e6302510726599905d15fe2d3421385db0c2e3b0ca3f8ed283772d1c9648b6e8177025c025813d0616025405d8e63211a062616881ba8177025c2a680ba8297139ca18810f965e212451440bb8616025c025813d05220254092800b021e02ec118908c821f0c2c04a80971156012c17a8ebc8177043c8b680ba821f2a7c503818919362a8a05dcb5312d64e44514404b812e002c025800d05f6043c2a680ba821f0b44a218db3062222ca05dc0950616025c02582fb05ce1544148800d1cc6149c30f868700160f141e68ecd1c82057c2178f948097025c2a6830b012a025c005800d05f61a1c17282e70c3e15441488527017632ac2178277009502ee04a830b012e003417d868b0aa2169414880bb08660f3423b40bb86160bec17385510a4e0a4430f82e50d0e00340058095076210bc025cc07047e012c2488d570295029e9b88dba812f0c2c04a80971502029c05d81fd021e07242a4909b0522149c1ca8d6d03323dc478f8f950b36110a0e4c2f5001652342d28d2f0b56208434486830b0a015497882af0e9a3494393833d19ee158c2a393370dad043e04a809715020c2c08780a7039242342a480ba839334bc0e491990b55043e05d809715020c2c04a8ea10a92423205dc0a705ea049404b8a8100160c2c04a810f03ea073c05d41f5812a04942d28d2f0b561a0c02a92f10392073e2438a9081771bd4092829b157204741e6825707ba0f2c8b881cf071a2a8402481fd068a2a440fa84ab06f206640d38e5f1e7a317408682090175073e1bb81fd152212ac0cc82c31cbe0c04798410f814e1bd409280971502002c18580951d420d9c14d837103fa0f3412b810f07a20e540e784aa821f0bd4540800b021e04e4393871904ce0ddc46e915f10460abc25a84b7051e08fc41d425785e612c42958817228e44e20e7c345098607c42ed8b51039e397a053c09705f62a0405382e70c3e0c2c2a482b9046708fca1b40a78616025c006809505f60b9c30f868b0b4a0b9400580a703fa2ebc1e6840514d20e320bdc237056a4052053c30b012e003404a82fb05ce187c34585a500160d541bb8ddb047e07f45d783cd0809025e005830b014e05ec11982f508fe025c69d909b1ada097ca47874d009a149c95582f30bda095a12fc6311b661ca4335823f05aa567416390b6812f152404b40a583fa255c47584e114cd025e23f823305ea002c05380971a76426c08b86310e52175c335409784660bd423f8763185e0ddc26886f5012a0c2c0bd80a7014a002c09c813f04da045c018844104be11640cc897f124e2c5404b808d099a13c41ba808d073e35146a48d0f08162d7c27e8d4284bf00c422082f307ae421c22c825f163e23fc59195af03e2177c72f425f812e0df412f8935104e246212fc1f11eda097c7294097925e261c82f809689a330bc8c781dd064a33cc304824484db1d8c00586311b6617f438c826d0cd60b5419e8ca1222111fe11986f5012a0c2c0bd80a508fe152484d8d6d023a194c0fe84d112ae23ac270ca7f01720234a4d44d1895606640a5808d099b35346a0859b1a6d11fe04a830b0466049400580a70462133416783b5868a12ac0cc9334873f07c40468d0f17b635040b484f11a9108ce00680950616029411982910a4e07f41da84e7095606646a48de9011a11fa119c233263a187a119c095061605ec08e80a7014a15240fe830b04660254266819909ce12ac17d88990f260e7c275897e873f0254a4e84d109c2003c1cf44eb811a35342cd8d4089cf188451044e1880a353472f8f89082a56bc2248f8e89a314ac40b86c1180d13364758a6714fe281c5438d39154505ee00580a71d4216942d585850622133402a84f32332050c0bd8db1004e10f406c818d0aa913362d2868b05f50e561ca8aa4876b255c4758a671c6e29ca1c8c3910769130e4978a99171e1e6c51f44ab9232212447043cd823a176c5228a9f10922dd2053c30b012a0f345d740a599aa487405280a7048a030c00d8236890f06641a8832d064a05d40d3892687972d441e544778a36) (ReplayFast.packedGroup 6 0x4762ee811d12423b6412688e92296238c46d8db4823b177421a95cf0a9e241c9f38912813b57c42f585950a1e179c7788125119e04740eb809c823b0494af885e70a9604744d2899713ee27541979421139d0476778854b0bba267c4ed8ed9049a2fbc8a58db5133502764d289970a96069c485409984d20efc04e809904f201f46808d130f5229ac08e84310c1d08861348e2b077e09e403e809d1a02344c1138220854b179c2ee8fcb1795029632085890149075e3189460830f1da49324125860a0a94587800b058a0b3c17382f5060a0a9434c8ef127ce52a435986b515ae2cd45c0850b25ca0b6c2628125030e03445d1857303ae2e7c2f08b9b0c8202920ebc631089e075c98942f5859e0c1415293e70a922cd2173c305054a2762167c305054a2d82163c35102be0c1a0c3cf03066a061a0ebc68903ad0b1618282a522a629ea09fc13f1e110b0e1798ab285733a548dc8e2a855f14bc8b442a5854a002caf882b91de20ac42f385dd0bf20c1476f889f114224949f281ed16760abc5d842b98bce2a3a158c5e713bd0abe2a48c8e854b0a94af8800f0bba0abc58b887f16210abe00586af14ca26e416d945112c60b44130822d23390a96af882a5056217747788f850b36113c1578ba885630b6ca288f85043e0ac419a9485233a504c1a880eb20a50ac67c2859b0bba3bc454582afab9e18bc21291ae854b17740078ef1001607cc152887f13b50a9600589e283e719642fc899f119e1fb43f881eda6320cd41a781ed03e618b48dd829908fa3ec2046c08d084e367214dc2230b3d086e2ca821a84f3163c8924277987246fa133c6a51df5098600595d484bf0a941f7423181da0d7a06fc1c101bd088607a8d2684370e041be8fba842f038c60841f582c2395209fc051027d075e1b7860a839f18940ddc57b196506ae1d48032834f05dc4ea419984d210b20c4c7350bca0ef43f24053ac02014c1df412783c2036205fc207024e02fa09fc727096a030c13c413b9d42134a09cc0c1044104d6165841d05e504b63258ad4823b192432380d8821f094c064d29b261617fa052c6ab265e1b642e781e71cc9025610b8ca880c7018c48084c51205018e26084bf121d017e318929f0c161a0c118400d820612ca005c00b22ba0032025cb3d07022c52006c00d0a9a0322006c00b00c61d8c025887f00160034064804b0a92149c052810f00c604ec9c982e305ee1d8c04a805f026a04b4157813922a2098408e80d882730abc19d8cf5023b192c08e405f809602949c9809500c6002c00680c90d561524293810f05c61ba484d81250ec61a3c02f8135083e0edc09c410f80964e4c2a486e92136018c02a810f0676348a09dc33d0f5904e625e82910272137c1928b2f20ba0cb453e41358a9606ea052c095001a03242a486e9024a018c1718135014a523c0ba8927115a069a09cc175097a137c53980af1219029604a804b00161aac00680c90a920a4429381fd0dd21bd403182e30b1219045f6868f2702014425e80a50332396c82e905f285656ba09ac06300963a8484b931e819300340928095019207d2096c23d0b8a107a08ec2af15a2174a087c06305c60bdc02586ab0ec6189c02a8f050e9a3ccc192833d19ea128c32583cf0ba608f421040c98096018c3b182e30016003409f8139143a13a4a4b400d801a018e025887701921534087806305fa149c0fe90390dea01340fc410f8a920326005809500c603240fa812505f9032602588d90aa20254064812d1522018c17e812505ee0b9404a8f09010a06ac25540c9812a012c10d81d680c7018c2a980950ca6018c2a88291021e012c2a6948109ba50ac1ba931f0239018e005804b012a0324345813500c604b42a7854b0275018e04a804b001603243458135039e018c1728a910956062416182bb065a012c00586ab0db23b7414340638096018c00541358d564cc48e186370269073e04a812c827b003c20241358dc61742064c04b001632bc04a80c90a920a4414d810f05f6049409e91b714fd032604a80c9025b0e4454840c984ee0bea05cc2bf12dd012eac580b900960ac4025812d0a96153c2a982e3019204d400640c9801602e4652804a817304b4171809501723afc006854d024a07d205cc12d012a0c5c0fe82670a4e0a440648a7f017231ba064c25f019204b4006812505c60254af4824d039e0d44196832502ea2eac0d38935299624e212fc25f0aa6012a0fac29103e9097e09682e30096099c06483bf1e36003404e874c8193012c09682670a960b8c04a8527052200342b6812503fa0ae419693870ac21d3433a91cb009a03248b6825e857345b415c8b5684bf2d5c162896a839f2ebc67e94cb1169043e0878a72825b012c2a9800b0096152c1338527039e097c163804b012a04b4254839b21310b1e02593fb2ac21d3a12fc1cf04be0bf404a804b024a0b1a15cd16d14e624344b582bf06990ac6afd8e6084ef049415841cf839e07f404a8267052209dc09e8125057104ee0fe82b1024a0ae409d42c78a960ac61f6813d827a103c15d943284bf0254133829a846310dc1588230839f073c133804b012a149c14d825f0a9604b215cc2910a4e043c0cc88470955097e93e9461095208fc31e8844825b07f4148811d0a4e0bcc12f810f033212ac1bf812d1ee20be46f4429b8522))))) (q (q (q (ReplayFast.packedGroup 6 0xf840f982a904ce1544290823d001607f420f801b005a050415a441f846e035c290854f1b5221120f9cc6303e50c564f889f70bb627aa154c2a90aa2099c11e823924fa0c5417782a9001e19b42538377056e08dc32b801b005a00c43aa854d0bad103e2d584131f150aa600582a906190c5633882b70f9a08dc3df841c861b26fc181c9c905464b2215ac61f06cd0aa61cf837704ce08e4177823d001614848df8683056a129c154841f0a9219b48b086111ead0aa62b583b905520c2a15ac6710f9a1082133c3e10016278417782390016103c13382b5084a0c5215ac23905de103c133823d00165234750864d13ba08dc15a80d707b20c344ed85e31359099e116800b04ce16942d586730b0e0e8c183823684cf099c813899d0606001a133c42d0bbe27ac4d089cb066a14541de8266885b27c44d189cd06070cd40a98302881f0bbc11c800b081e109418a842d13e24f744d1442d8016109418a842d0bbe19b400589eb28a62682216c00b204e4f744ce4425884a26c42ed89ae884b17a42f189e4862b279c18a8adc881f169434185250d750c364fb89a513da2b7431283350b310bbe005830d05de1a9c200d48d02f50fbe4cf89df057e2502177c00b05de27644ed85db13bd0c562f485df13d907ce0f989e885df08e400582ef24fa0bcc4ed85df13b10bbe18a82b5042600b41bb800b047208f41cf86a724360d7c1f782ef13b10fbe35391c1266633a4290854d09a90bbe999802d003605041f785210f7e107425780a105120bbc4a043ef83fa0bcc84385df076a0d3218ac00b07c20c549e989e0862b002c007830d0d8a08f400593330d4e46a40bd82b7042608548e087cd062a409c29087bf09aa10742b28ca0862b0f74292908709960c5416543e180162f7a1e8c9a12716279a177c70f046b08d417743cd80365712199c3cd06660fc41f48c5686673de42018c528333196c24e41218a5e159a029c58327fe09a495e81990242014a003c3e114a6001c56283d106662b3c7788acd0b564ccc2768e4915690f460038ea115890cce0038ac507a22b1ca0986251d422b22003c007141e4b7c1e88ac70b2a0bcc567869f000e283c529833315960fbc4ae43338666388a1f7c59505e62b3c5299453049d001e529800715920f44563859505e64a745674007800e35d450640078b2a0bcc5678a5307a22b1c56585db0c3a22944ae80071c550f8600589aa87a34e4c1e882f3159e1854a098a5287a34e4c1f083d10b12002c4d58ac511de3ac450643ed8b12573c38393f687c30f442c48c8327ed0f461e88acd09a60c141798343159d0f465648a5307a22b3c1f08b6515950f861f08ac5001626ac1278a0c87c30f445678a530d52002c4d5858128b617421e8c89b05e50f3e27b85031d99050e00b8142879b230462e43cb9a020caa1b7c36f20f90f1680d84fb1ce50efe23c8388876b33f454543b39f7e2a3a1d8cda508390e7e005830c8737059c0b48c5c872b4d3c977866a87230fec9778cc8869b0d341f183fd18a50e36a4685ab009e538404480c32a81001e13482c9000e1a2c78942ed85da0f4a1c4c0e7052a3e421bdc3f10be50de61ef878286e342441b7cc0d1d1613dc742436d83b2076c9e9436ba6960844841865486cf301c3e8836710c605b460743678fa227045fb435f86d6373a1acc3b311c90d565ae8c08869b3dac1f88c50868b100c1f48cb0866f177c01243178cd2345a18ad1912a1d0c2e9ca84f4860f030c83c42fd9bce315c0b08e5885f723c40f88a5485f30f641eb80c5107d0bde24286548297052ca2f42f598663b8c6198d311ba1072647881c912490b9e1549350859f189436442c58af617fa034c0692a450ac61409036854b213ca7485a284f307c44884131926e04c45a9423580061f241418dfe84430dfc8cd41f393ea176c4f741eda7e227720ebc0d301aa195a0d3d22b111504962a98098823b154404cc00b0131027686e85bb2025026604e8ef1024a069c04c81d72be204742f3945122a625c20ebd5f1023a0ac20d3d5f1023a027477885f9024a069c0eb82210bce263c2ee85e703e651443ea87d703d907cea2888c883af069caf885e7023a177477885f90ffa23543fd81ed13ed069eaf8811d013a179c7788125134a51441108954823b57c42f58ef1024a165408e81d705e5047604e8ef1024a047431785892b9e0bfc9c081a7095219c415d81f3046a5214a288980846b2fbc6da89e283e73bc408e809d05fe57c42ee81f328a2253a0f9c1f31351069e77895f10bba17ac2f385f9291608b46ae81a728b235820d3c8cd136a1f843f181ec823b0274af885dd1de217e408e89211752177444b85e7112607b208ec5dd1de204944d194510442254a04ec09d2be23bc40d3811d046a17742f385950712207c521411d834e0274af885e71de217e4092811d04f21624152881f0bba179c5268813102a07b2152ca05154e291c19b8a850242093466f4279834e57c4092854b0549069e04e95f10bd616542878ef1024a075c254811d034e18bc2c48ed90ce24e0412682bb04f2452ca428a3884f3514413c8a93148e2a0a13cc2d11289069e09295f10bd616542878ef103ae04742ee81a70a9628d413c8aef172909e62ee8a471705069e2ee8a8a823b57c434c85e71de2049446b811d1276152c48e941f122d) (ReplayFast.packedGroup 6 0x1de41b484a0808f011c60f8ffc808f03c46ad807501f23c9407d8ff500de400c01084372002036c0238ffb020a11142248fff06c656ec1e8852f1dda06840e0815502fa041c08692331cd90556236805d0e3a479438987790e1a1c7c3db82bd03ed041621b900108da03e479280f11ab601bc801802107ce03047ae87770eea48043b586fd10ae37e40828009078213f41178e6c820b03c46ad80f91e4a215c6fc80db018202440bc819d034214bc042c5611dd9011e07c8f2501e2356c1f384372002036c22680431eba1ddc3ba92010eb61bf49ae8385008e024473684d71bf20674101406f804210dc80080db010a3ff402e846d02aa356c03780fb01f23fd479281051ff6113402181991ff2401c33083790eee1dd4900876b0dfa17040bc8c790a5e18aa0ccc0f91e4a03ec7fa807507ce10dc80080db052e07141b49248820b01bc20b80fb1fea0f9c21b9001200e19843398adc80df05546398d5b07ce119401080bd018a030c0828f2519f23fd43bb8437200202147fe846d07ce01ba082c1eb020905e606d80c110ae0244446845882ab008407880f3020904661a5881d11450416792843518e5021604282491ab502160628021200e4ec47fd83e7086e400406d844d020a3fd407f80fb1e4a31cc0bc80df20120214ace8a771ffe1b3c3d8865922d5037e2388198810b3fec21b9001089a021480380210182389408c84670dd6464498386410a5e150c2698eed160e4ce406f81551cd905e679287750dfa117c21941198a824642082c02127623fec21b9001089a0214062900707ce0aec3308179082231cc082811922ee02d42388fff201256742a08e2482f3381c3858add0b8e19c208cc3e7086e400406d9007111619848ba406b87ce069c3cc4021a00a05e47fe82491ab601ac79280f9023200847ff411981f231cc01b83f3086e400423783e726aa03fc7fa807500ba10dc800846f01b603140608445089a111c7fd8fef06c60a4c21e85f90336481491c922f267e073473681191dd9066e8728f9c80d701d402e843720020f9c0358231085e31cc07d83691fe901ae1f98437200211bc1f3842f18e603ec7fa829705263fe47f7806b0eee1dd4900876b0dfa11747ff835d08924b342d784290a063bb42978e6d063e066a22ec4372002111c9cb8f9c888f1114226883906c63fea217c06703d6030421743f3a0120fcc7fa80fb01fe10b6060843087e701d402e8437200211bc1f380db0532127c3b9879117e607460e8844686d31984803424981ea03c41244179886e4004802846f07e610b47ff836908ee356c07880f518e63fd414c829300d640247f787771072483422e817888ef40141f9842d1ffe0da423b8c7301f63fd414c829320123fbc41c86070a962c7223bc437200211bc23b8ff501fe3c9422f816b1bf111de1f3806b0eee1196906888a88bf019c0608476885b10dc800846f0182117c3bb8775241a1dac37e84651fea03d407f80fb1ab63c942248857085911de11787c088cb0f9c21b9001052e0a4c7fc8fef08ca356c23b8ffb1116307c6394477a60612542978531033a2424776446581e203cc6398f2502d61f049188df882f305e47fd445f87ce10dc80080db093611246ad80f500de3fd21f9c4372002401423783e70002356c07880f501e63fd40378c7300ae10dc800846f01b61dcc5f987c1042f42b4776406b87ce10dc0379000800310dc800900508de0f9c06d80c500ea0004736805903a21e4438887730f0a126c222844d08923fec7ff91690a5e156c27d8e152005000621b9001200a11bc1f380db018a030c05e80011e4a03e44338c731fea00dc03586f90ef201be4399006804331cc01b8437200211bc1f395f2800301d421b9001200a11bc1f383f30042015c0008c7301f63fd40378fff042e113e1418f9c80df015c639806f0e0d0fce1f384372002036c0628773093611342248ffb1ffe38543839003081605c463943e7886e400406283dd089e400c1f983e71ff642147fe44599bf2110c7ff444f886e4004062844f200e0fd470a8ffa889f10dc8008ffd07d2401a223ceed215a39b2221c19d03423bb40898e68886f03f40818248886b1f040b592371bf110b621687c08867215c6fc44319e4a31cc217c7c102d610b61178df8874f1a9ca2f90730db10a7e1b68200851b16ac1d385a50d163e94750948d27f6154c520939304f61654799845f08ca0a347848071001605140fe8821086210b414f83b3085d10c60a281fd0afe0ed4217cdd71bce37645fb8ded080600d2216c24d299605140fe88d3116a37b46eb8de71bb22fdc2f18034884b03f425c441f869e579466f440f801627bc20792e71269103e2a88b4d001639244f743e196860fea1ebd3f313690d561aa8c5887a31514ac343158d121a2c09142ef89e25532154c15304cf0f7413382f929d20f5c6f1802f0c3e1f1a133ceb913861bd4acf8f7f1c5a05ac66941f3881e19ca0f6c2ef055207cc0f68266856b277c2ed89d884cf002c18a8267134627b434f833511ed099e0058315045a0f442ed89a5138a467419a83510cfe131a0f6c2ef0016099c007822d056a07b44f889a913361a8cac041ed80160aa475081ed07c2504c4d143e18d36002c1548ea103da099c177800f056a06cc36542b5a91a208434582eb1b5d07ce00582a904ce)) (q (ReplayFast.packedGroup 6 0x514374909b270e28cc22985f911063fba000c0131e4a01440ec8ff903b640140ea8eed01aa010c736805900223fec6ad80e300ea0004311804f00e2400c803800b1f3a0f74205816309f63ff40248df900ba05141cb854926863ffc030c4491715017602080d501c606742a68dfb04b23ffc7f78363106901460098f2500020802024d00918f2196c12f40438026270c792402182220bba008c01107ea401a008c2471ab600440268f9d1bf2401c2cd844d00860124395875b070e00841c5404980263c9437f8495033a068c12e8eec802300040388d5b089a010c07190071f3a166c00890090cb6037c3bb92010eb61e2c3de838b0bee3ff428e8411200500460098f25200e003c00080710486011c6ad8f9d0b36002c226804309260124395875b070e0e2c008835709ae08ac7fe812f082237e47858d70809311340718832808f11c423790091a164012010c011025e08aa009c001004231cc0288e6d02ce057c8018df900c2011c02685091ffa3fec800835707be11b400580ed00ba3bb40098d5b034202a2009c0511cda057c6fc802118e6013400081672006011c7fd8509200201847fe835707be002c076805d1dda043403b805900260144736815f1bf20084639804d0002059c80180471ff6142480080611ffa0d5c1ef800b01da0174776810d00ee401c02c8f9d00920e1c3ab875f0dc221e42e0820b041a1a8428086808027401c0008445014609ec121926900263e747f783810706082453a4013a4d23e747f780490b360824009405d822605040a3819d0362135c6ad844d0ee10146856802118e61bd46fc816d2006000430f801900e210447fe805d0832400423680ed200e0f740178027005a011c7fd8eed1bf204240cf81c10152356c02891fb1ff1014603b832d1c3647847fa8fef054e0a14afe8d0904e1011e20b8254807f002c0a2402180ce07ac0b58df90dea1f02000c0c1008e00046ad80f1086100060359005086e400423783e701b6008424d87750dfa000404880411f39000601f8df9008e3c9400080c1033a0684042403f886e40040359005008e3c9423783e701b600fc0d280a91ff601445c2809080a3000421b9001018a111422493431ffd011e0288df901f231cc0238161020e39b2028c00100d640140ee8eed039a030406180c519e2356c03a80f918e600dc07f8ff5086e4004035900508de0f9c06d8f9d1116320414186f305320a4c37e90091fde30d404984471ffd0006297800100de3bb40288d5b03423c9407c80ff0481014603580470d1a14bc037854b0a92151c7768001033a02f40798f25033e37e408a80512bb205241718d0305ca10e409f406f818201bc6ad80f101e610c2037c0470002067408f80c103260c847f78079063a3fe414e806b200a074c0378c7301f23c940d280b31bf101be21b900100d6401423783e7006e2802000c437200201ac802804707ce036c0398d5b00ea000479280f901fe31cc7fa8057006e01bc0838e6d02aa570477681050232023c7fc80b10df505562328716823303e46398047063a06b40b08df8820f046c376406f80d640140e681d0800301cc6ad8437200201ac802846f008e0f9c06d80011ff222c473680a91ff6057c6fc816700de400a054c44d170a1252000c06b200a10dc80081eb00e6356c02380c100022bc41a58ff501f61f0408d8158800301ac80281c7086e400403a846f07ce036c38f87250ef61de42ae918509361b14363865908924024ab58fff0c0e0a74000879100ba3ff2039c437200201ac802846f008e036c07880f501e631cc7fa8f2500ae01cc4588ff906960a5c578871f17e6085a039c0f301e21f02035c107015201ac7928047018203c46ad8073034206947768df90f4602ce0268c8880e701cc7fd8437200203c46ad844d01f63fd4054804700d63c940c383e7092a1bec38287130ef202cc804811911620c743158e6d18ee3bb208cc0fb1fea02a4023806b1e4a1a2c34380c11ff20d2c47388bb02a639b2054c107033a01cc7fd804700d63c940c383e7086e400406d80fb01e23fd46ad844d092a1c0438287230ef202cc8048745255a3fe2039c04700d63c940c383e7086e400406d815518e603ec078804f1fea356c03a817920064ec420b8ffd00ba11b4054807300de37e40de803f020a023c37d81190f223fe414c8745201101ce0358f2502aa31cc02780f11ab605e480180a9082e03ec02383e7033222c40398e6c83333fd479292551ff102a602380c1033a06840d28eed1bf202a427893d0830f07140e18ff9116239b20bcc06b1e4a011c34586870182059c45d8e6c82ab019c083c42d00d7011c3458687018a030407c8c7300d63fec45d8e6d2166058494b8df909e24c1c293406b8182030c0628cf11ab603e463980bd19f23fd42278437200211340354105808e1a2c343868d018609ec13f8c551fdd01ce023810501f201cc7924105808e03040618c7302c237e408a805509e2051c171833e80e7057c6fc806f801604541774047808e31cc0379003216605bc0828df88043008421b900108923ffc22680731ff50416060822e808f00841f384372002036c06080f101f2356c79280471ff61134082819d034a06846fc8eed088615847ff852f08d6061c981410581e2356c21b9001008e3fec22680fb1fea0f9c06d84950e0a) (q (ReplayFast.packedGroup 6 0x5dc41589b882ef05244d68b5106fe05862a78052829305240aac50713c105262d68141006b27644e48107291a4ccc35383dd04f605ec62181531cf616ac7358417082630a401a8ec882834ccc09fc50b0a422724029942d1372154c08cd30f119d041e4a081070232276c09f89df02821a2c34185830b220ad44cf824b13c605ec4e4905906be054c73d817f1d71050609f89df0232276c4cf81491cf22784353899f028226b409f83ef0232276c08389c920b2054c98393330a16148402984bf2ace03c46428155047e45bc75082b51cbe30a40b591b682ab04fc1f7811913b63a3497682b482934e2c4f141418232276c4e483bd027e277c2f182a8827f39e44f08107008a04ee4f1899f021a047e2a68bef1b6904663f9811910fe046473c89e1020e19048d4832d133e0fbc1a74119820e39e44f08119023e1aa4a2687aa823f267c4f18941284e277a08cc615133e504c4f1410b8d52370c2d3410780ba277c4a089dd1cf2278408386a9133e2d944f1810b0c2a51dc36c410b93ba250402e89df021627644cf8577196603c40948fad2705042e9c9810793b639e44f0805d13be27244cf88492716054c07889e302524ccc467930f020e51e4029405d80ba03c44cf884913910176094805d13b6042c4f1899f021b3eb498c410b8fe621fa02ece7913c2042c4ec810d02321a9c02e91bf137220ac4d641198d4627744f1854917de0b3a086c6a300a6272425f930f1a36233c170812901e1042e73c89e113ba15ec4a087f3021603c412981cf0bfe278c30a8d148217042c02981290605042e73c89e1291a4f642d689dd12821fcc13b955d2ab226b41ca89c902a60ef4085825301e204a4680899f03fa3eb472a90ad23f60caa085c9c902a61fcc73f90ad23f6310c82383cb1b4d01762a9854b13a62774467805d01e205dc18c894080bb39e44f086a727461fcc02e833d094a042c6e08d3482171fcc73c880913c1017673c89e10d4e4e8c9e9805d03c2224202ece7913c2505c3f9805c821354fc07841078bc60ef413340f18016265407881059c92014a079c50b285903c600589950aa24b9c46f40ed81da23d449540ed8bbe178c49640df86e6255a068cf7f1eea0f9462e409393ae024c4e840b38a42002c4f085210aa202ca049c093137502ce9738926816304ac49340a98c5e0fb2052c54d1481024e93989dc81233254629408f82d607d2046cd4b1a86140c6874085801e1f743e188bf10aa0234444407989f644aa039c02d032101be9a9957703790186407834521ae0fc465a405d9a6a2022029ca6d00a6241402e800b137e07f40a2812b187d014e59580530d4a01cc59b806f00c22cec035854d167e54043d24061801626fc16d8061166a3a842a68b3929222cc2037cb37156e0ef402e806f12d201e459a8ea1051a0a942a68b391b722bf45988427223501e659b8ab7077a01bc4b4805d001626fc03085751676093c30a85bc80e7014c35486bb0a4a002c4df815300e63cac59f4073a7262cd40058079137d017600589bf00a6017459f93330a1629b40398b371c624e4c59d8b350bd22adc595815302e6241403cc54d0d4a2cc405284c52bc62ce2039c07300de25a455b85e30bbe2cec59a82d1051a0e341d64073801626fc029806f12d201ac59d8b2b0bb62cd475085ab0b4a0a3459c83a10ae6532c911824d16621534393405d94da0cd4a6d806f12d218541278a2b1675014e037885b10be2cf434c8053167e017459a8a6d066a0d3c1a186cb0d9a0d4414c847d01d6071c2f391ce80bb014c59e813b00f1014e00589bf00de25a40398085114e2cdc02e80531669021603985f9167a002c4df806f144a29b4af8832f242e0c141a8834f166a03ac8a585e7043e47b203cc343167d01ce7788b3c80df29b40378073144a0cbc1a78073144a0aec15f8b3b0cda18540428045195e2ce40dd8b3680e701cc037c00b137e2cf4778945100dd01ce0398b3b00f202166678b3e80f301cc59d806b1e0101ce15f827b001626fc1a99451166a3a8409481f1120901be7508b3480d72184035887f166d01ae0228a6d00162cac0358849144901ae4df8b390af60c3c35386bb0a162cac0a9806b1fe205cc482406b8d4e4e8c595886105a23ee419e92230db61594598405d80c22cec2ba886100d617742ef8b3d156e2cac35180d1098a5144598896900ba0b442a686a706223ee40fe9059067a063c2b281e880d71d6411189691aea0b4459c8c972afd018653685db0eb2089410f822316a215d442d885f05b61a8c06892e506b6042c373873f00c2289419782c680c321344b4830f2452532c59c82b91c561a2c15d949f1d61017659f869b14da093c30a941080a3123c242841a8093031c0f083150065011e8b988a30e8d010e14182990cba2012009c52f22c10046269840e8003004c79281fd00263c940db80131e4a00040088c728003000480080131e4a010c20c8ce903f9010e0098f25008635546fc4043a006004c7928163260239b2000c001002607f479240018002004c0dc8f24802337e40b089c31cd900060088ffb0086014406a800118e642cc70a8d5b00263c9402881d51dda076c8028ffd0002124c84480431cda140c0308fff00223fec63990b302c237e427881d91ff2090c063804701aa01640718075200e01240db8ff91dda) (ReplayFast.packedGroup 6 0x62a046c109291a069c0cc8ea127b2169434585ab1f1608fc9e983b7059a4e4c11b82d50d5e165432c85252ab213c41d180a30a9201840c48551065642b404681a30046053c0db8ed1060240c20dbc3b707e206b20a7c3b71c0210141f8814e835b053c700887480c30edc03041999f0e1af2030c19900c2008c2cc809d1c0206b20ccc825033106c61778fbc835b32e41f890f6834f4e4c0d385aa8357153ca8841a79d423e2c33984130cda121408481a7060e195c0d4c07f0a49069e7c5867308260e8c29241a5a3f20d9a046c825011906666c48cb910e243da084c1091d42026a08cc8d100a5029608c809b8b4a290434580a51f6e1614a46809b1a11029605282270b020294345856f049d029605285a50d161a0c7db808503321b6c19e8a6b05a619cc07b828e80f701ec0f08cda834319b436c8a130dad06666b3856881d7504c6da847d066a0b6c1a783511f0a467407581c70331065e00589cd25ce392448985511659027631a809c821708f4085419180a6002c01a93330a1616ac1ba8f2e82633a84778840f0322528c098419180fe014a098c07f1d423bc40cb8f8709c64f6c0988129034206448cd8b788343466c4b9419780163a847788ddf09b906462bd919b00d628c2098c2db12324f0c09840d9810a0364686866d05561b620c6c1e10655062e0298f2f00690226184818d01b101fe631807f0ce6153ca8880fd0cda18fc2d28587011101fe631807e81f719a436c86d703ce13fa03fc55100fe153c7c38085001a19ac31b8ea10342062c29583e101f655da0c5c0070d2e2b7a07ac0f5254616aa03fc5490a9e3e1c04281a11d42557421e83d3034e0694182807f15be153caae8f87010a003466a83050cd648b40c88cad032e169445785ab0b0e18140c581aa80ff01f42a48ef100fd069e7c3808502ee15442d441a583420e7a042c63d1af24b6a03fc07f037a02120d1c0a7080a0ccc20183e9192a30020d0cf870d7613b42d5417f9a42062c686408d83fa001c17d8c5b1f2e21c4046407580ea05fa086c0750219011e03a8046833f01d42db419b80ea3ed20ccc07526f9064e03a879082a3089c0a84127a60a08e4093418187924cc2097c1df03c24f4a093c6a7193d043e259950f232d01ae16e810e80bb002c02e91bf136601aa092c27f05063e9a01ec03d19b101ee241812680ef04bc029407580ea21f443784c500ee01ec29c40758016153403b8075006a06a43da411d824a04747414125823a049477881931de617742f38181116e258c7108afb16062c1400582ff136e234450f41818bce17740cc818100a506660cc81930336288c4b3832f0016107c4de419b83323bc435783810336186c5fe914b12922d8a0cdc3811e92186a0ccc05303020e0477886af0332186c5fe82ff16c506660c994ef0c35064e0059451006906463fb8926814f029c17e4099873e07f47af821901323d820c3d5310736061a0c7c87b02361a3a0c3cc2902e2397a0bfc05b2b6505e63ca94e907f5014602887ce82ef33cc5ea41618bb6177c56e4137801600d208ac02d026e045408b41558bce103a0a4c36d02ad0196032894e81d3052407480e317b5052662b80dd1a8d050633e85a0827f04bc9e3413b8a96159a099c293041247da085c5810215043619a948506a20b0408640d1869a034208fc0d5023d046e08d861e823f035c1a44119a91a16aca2182d11e123b74256410d85b6504c6da8f85233a11f40e3937c821352341278ea11dba510a083cba9066a2a2a079c4ed075500d609d803513b64e4c084803513b61aac08689df01e626e44ec86bb0a16041c2f489ad22aa014ca1689c8820f042401a89db0d56276435d810713ba15dc07989b9027e37844d64109820e3bc44f04107933e00d44ed810701e204249cf95ea820f00d44ed8589020e267c4538eb128a6278a079c55301e604344ef803513b64e4c4ec85e9135a179c4f09155061903ce07989d9023204944f0411981e6276409d8107006a276c08c89dd0a9e014c99581411359046632095eb114e098c1d34109806a276c4f1899f020e0464126826902110466a2995ec821b00d44ed810d0c5e093c083410d821a047c2a7803513b61c2408c8524823f00d44ed87090a1604644d689b9023e014c09984bf1391047e4ee89b9006a276c3f9887f0a9227244e98bef24e504664ee803513b61fcc43f89c9021a455402981190a9a154c4e98bef24e626e2086c7f3006a276c43f89e30cf62782079c0352726276a01ac035020e04ec07989e10bc2134c64889de81e700d409d93330a164c1c2d6810703da03cc2d5810d13be178c4d6827700a6272425f84c8821b16ac16881f304d903ce2d6930703da4ccc353810713b20ad42ef82d1135a49f433991bf1372104c20689c920b2014c0a983811ce216e47544035806a278c4cf80f30aa20432079c9e3133e047c0a4899e806b267c0aa86a7006a154c07989ad237e05267d681fd02ed03ce01a89c901e627640b093ef044103ce083828d006b05244ef8107192226e40aa86a70b5a05e44d691bf006a1aec4e480f300a505e64ee857b137205e46f089d882f30f740aa86a70292277c08385ad291a05ec2d582d104d905de0298145054637b20a4c10702ee27640a4828d137105260bb89d9029226b424c8ea118c227720bbc149135a)))) (q (q (ReplayFast.packedGroup 6 0x1f3409a854b05ad04b608e80170482001c2ef932b00a5049e00b948d1cad005e00b81f081973e9c6a9827f1f65009e97281c2802f005c09393050196060469a82390259005e31b80cb024e1aac8df85ad001619640408017004e01f4041800f028e53e43f48df71c6a391470280030502082410241278576470c19681f710fd032e43f81270c6e02f406584b30cd5049e43f81f1057625d48e1832d024e07de1a781f683e318dc33641cf83e2088c0f941a3867a012c06c40a5a83206ea049c1bb014a04742a785770a92089404981a3039e36d453c41a3a4460412052c5510149047608e81a284870474824409d823a0272045c11d0115037e08e80de8127047404940b3823a02ca10cc11d0431090608e840e846304744f9422b823a0dea112c11d0855088608e8c4c843f0474a49421b823a200210bc11d0f85083608e85f2841704742fb4203823a22aa100c11d10d507de08e882e83eb047454841f3823a25920f8c11d137507ae08e8b1483d304744d341e5823a26620efc11d0be9077608e896a83af04744bf41d5823a255a0e9c11d0fb9074608e8bae839f04745bf41cd823a2eca0e3c11d128d071608e8a28838704744a141c18bbe001a0dec11d28e506ee5d5811d9d32393c63186990d6a04749ac41b98722001a0dbc10512da26020d6c18b00ca067a064c2e1019106a62868006834f152408241a3834e24bc0d18b6e834f002c97389e88347002c4f48551273a2d1a0c5c1a303160fd41ef8d991fc20a0c840418b8316066c1f48d9305063f620d1c1a3034e0f8c83a8fd7050636420d3d08f1fce0a0c6cf41a39b2a41ec1418fdc833f067c7bc8f8f07c63dba0cfc19f1eea0fa47b5419f87ea0f7c7bf419b9faa0a0c6c64199987614c466040ed81da001a0c8c2cb000d062e83b83e920e10626353800b05d905fe2a6810480c30d040d9806082e73a947b38165197105862a5810482ab18c436b4153a91a1faa0a7cf5b000d04fe7248034820b041409b41098bc6001a082c1090aa2041209dc499000d0426005803525ce246a07ac00b1341033e00589ea81470a5457640118b720042047c5db02a9016e2e5919500620f52003ca550016001c02d89b525ce23ec2a9805b000e26d497388fb011e2b5c16185510145023e9c9808e80b7016c0758136811f2b6402dc08f00b6001c2d680f515ba2bac9f1832d0bca033c12682c5011e016c9c58a58819f033c003805b0b5a2bac56e83230d16169456b8161288e199207ac05b019e001c2d682d1279a093c242927f050d016e02d808f800e2b8202dc05b02122b74005938b1339016e084813b02c22b7430e869b019e09ec132805b011e03d209dcea115ad042634d80cf000e093c6ba86150bca1b2a067c0cf1d420422067cd3d021200cc56e80cf02760afc003800b271626d497388fb02521a4a09dc109019e001c4b08d3d00662b74005808f127d042656b80070212358456b8109019e043697283351e56057c1a84109819e002c00389b5127e042456e8161049504260058007136a0f5c8e38615290e19b207ac61d0d361b2c33186c903a6099433282a10335033e4a580cf15ae002ca28899c819f34f40198add000e297c30e869b0d9617942d28ea10d16416c52c400794aa02c469e93330a1604dc003815302e63262058c105026d028e2ca82f31582086c09f408fa7160432035c57b00d5023600594008097012c0468e4c8097023c2a586a716d2014c341804b1742168c1ba80a280971a9c5b48053011a012c8cd40a3811a466a047c08f0d4e535c046868300a62c5426e83750702168c5d0409d8aea15ec5df408f80a61a9c09b855327ca249a046c6a70521022e058803481130ee409a4049a9661b6a019c00b021200cc03f8190806700cc024808b0dd6332c66d4049811200cc0f280c7291a09dc1848567003200bc2a6814500921692044c03301aa4e4c09d8033019e155c259800d2a6901a627b8c5e80c30d540cb809d18d901769a591588067069c7c582cd291a042435785950cb24e4c11b803300c20f749fd80f51d4216942d58409082e104c3358069266e3f2402e80a303ae089c9a591f90112448c86e8cd3203e2f840cf8fe080bb01840d382d527a60a7c02e40898bee1e2c3bb808918a6461466640898bee1e3437c8871175a1d046a940619f160ebc030406980d244ac66888711b2d0186030808927261e5c019948d034e0b3411b8f8b05aa0424292955900e20234011808f23f2153c903408f8246380475d85ab09e210140d6808f1c51048e6688eb702ca3df2046c1a705aa3e2c292955900e202249c98797006619ac75085ab03ae13c48fc81a3000e20940a98eb680c3069c16a8f8b01124e4c75085ab2696149491a83a3096500cea4681a7059a4e4c11b8f8b05aa042435785950cb200cc75085ab0c4607f4719934b053e04a40dc81d90a9a028c0c48060806702340d3805d0112538c0ef80c706820b34327948d029e5564aae84cf1a0200cc2778122829f023402e8524811304240d4933280bb4e4c0d382cd05aa5234005810904ee4fec8fd814f260e1a9c8cb9333008a1b5c2d2823f0a164f64a1a85ab06ea0e84029817f0eda02243dd805c82ff0114999810902fe04a40078bf90809053e1138f8b01473a842d58413246902367c585ab0a16023429083750016) (q (ReplayFast.packedGroup 6 0x4444a878227020a11442ac8e9a805703f40158419035500ae8b1800b0066004435d86c306161524343823d10a61e8402686f526ae153c2a88d7f094e00bc089843b00560cb419281b2805707f40088567007200c40158e01076a368427e8e5c8063159c082836f006201140cd804b1fb63f7c2988ee8809707f4141859b1ec2350a022c1fd0ace01940db8f7c807300442b3865918620dc4490802b22323f7c80e91011b2e112c051402b805616e41e78ed109fa44fa018d0dd224e3ae40a88078805737ac28184f71ced00a6015803100523aea018c5b1079d00ae0348ebb09f644a2014c3c509f616cc893401f86fa001a008c011003d009e06880068047106c12880068023004401193cc80230044013804b0166004401386a70a55005e0bc80068023008c008866b002e18f402d4011804619ac33980270da200a40118e67009601fc35386870252005c19184bb047e0042014c02700961a1c34280231cce04a400b8c210a9213d408b866b00622252013c0231cce005c00593a300521a2c17493bb010a19cc013823f0d7a169402f8045115d009e0118e6702520214339802b05aa00a417580170072009c03e8cd510ca027c1c9801d011100e601180850cd6005c02d402b8b5205da013c01700521a340138247073e002c0118e67025200ac5fc802905d6083c33982d50cd60ba49dd80390daa530c0228d0c807304f4041402b80520bac10780230ce61a2c2d282d5010a399c00b868d004e0b649d18129026a00acafa8082805704d4733866b002e196436a8e0707ba14841dc806b0056343403d8565011a020409a959d001603a408c80390dee1e04043806305ea025c05a80ba810f15fc0ef8dec81030ed47b080630f26020404b406380c64c32040c59b080900a60118e6700524eec04286731f6e0b5469a8083067a0632014d48d004619cc01480231cce04a400b82d501060d7c0408087047608fc35e8011843202640fe800100223d52043c02d001604d484380870842459c1cf81b0810300a404180231cce04a42a7866b03460202043c0310036021c84340838dae1b6c19e8d0c810300c400d8323067233fa02dc84507c2001a011c0810046005c045812901064e8c0bd82e900b60cf40c2832480b7005c0bd8029034219a4042801b019a049c1bb80d9094a328468880fd000e016c84380c901a1020e011808b002e0ddc3438081009604a41888237005a0114194854903290206011801701021a1c57b882081034c540118017034219a476a402380460cf4040825b0136020c2a9941b0306481c34383270db2093430a8669017a02740dd40bd8d761064122409da8320472041c08100460cf406a80bd0a9e481c04e8669010603ea04ec33d04b6026c00b866d050e185412680c727a60272063c615002e1b3c8df809d848206ec04e85fe817b008c19e808100961b6436d86690aca1554231828e8103008c19e80c7010219a40d080838dba1a1c6b3408180460cf40698db304c204bc4484045867a034c44881e12751008e01180d70c7e4e8c19d804b09fe1b72011c0231b661ca40818d28804702040118045062e0912022c081008a040c12240458376008c2528017048232846868d292a1e125c6e986d7008a012a040c023094a328400b80fd1a1a34a4a878497021e1b5c12081bb0096374c022c549020a109c0f54023a62a008c10186a70d7610640a1402381024aa400780bd0106005c005812903fe0914011804500be517c39b87e91fe637b47028e451c6a17ec45a405f801e09040dd811d03a6086c2bd829a808b002c019807f043608049f28216803f002c00f86a700be041402280de8233311c6078301189d037e01a8af300a503267b083b5066e0192022c05f003e1a9c0228d6906da28542f84045803e1a9c35e80df09da007c00b86a7237e017c02294d9025e4f4c8c890630192001c9e682cb033e08fc9a9806f0231037e999801e808b007c35386bb09da007c0228313002e1a9c8df9063000e017c06f823f26a601c400d801919520a24a72806f0a9e043c0d641198316019206fc01f0626005c35391bf20c600cc09a80c98a9e043a035c0450d4e00cc00b800b1b360bbca0783b080bf017c00f86a7237e002c01a811901e1017e00f86a7075e1aea013d1c102f5007e01381bb003e017c0358683055901ae6d5826f019201ac19840c99b5609ac318860b0a96032436984892b7d03260aa806b8a92012a02fc01f004e06ec31881e3004e06ec733801f004e06ec22b805e804f002c01a8027003e06f40eb402781be007c00b82410af617e4005807f0096009c0e182310191009e03f8017048215ec00582dd0d4601ac013813080d7005c120804b00d5009e0ee802709b21a0206fc01f0016005c12081e5038e0b6ca28811d00fe04c410e81c4803f0b4400f82608117005c1bb8dab0d0616440bd401f8016049c08e801706ee0c4411b82151b5606eca21801f0576022ca2881d501be0d3a045c1e503864e440f4401f802e0ddc188808b288604b40938237042a36ac0dd82410cda18540c0811d1f0a088c00f41818cda18540dd800b002e090411882c4803f07cc00f817e828f4aac0dc408b802e0c4411b800b073e07f41e6821901163772096c54f0622005c11b8377024e012c01481a1042a36ac0dd8213005a04b4254927d0476) (ReplayFast.packedGroup 6 0x64c1b585cb110e3f22080d3011d2e055c0ec83012139019e033816b15b603ee37a8e1081c7002c071855101c6014c07d855329b903ee0298b6b0352466a071c0e31251037ea6f80b081b302c4290800c819f01fc71e8c0529d201cc70f40c9812e1e7c03c8a9b2b9502ee05886a7023e505a05cc48d1dd501de03b80348157037449140838f0e1e348f186f924f602ac491406da60a02c2030c02d0f5d01464b1813b12f9012e025804d00a2018403980cf1881018688285311e0d0146040807b03310136026808100f6331a026cce300e6442a025c0bb1916020c06c402980f201cc651402381be523a00bc51100a50036058854f0aa2069c36186bb26661a44354812103fa003407d801701e236a417b8b0b004600a4025804d0ab22a4c9c18980809b3e5c7a5865d1f31012e5d88837151d00a653c819700524c645be4029805218745b540299f363d3c2ed80b880473d841d983b500ca564c01485db0c3a229453c401781621aec2a881fd0d52008c00b8423108a13cc080402987660ed4ac9861d0099008e058854f0aa21aec361800d0d521a0c34381a70016169411e8061004600a402580b126661aec00686a90219012e05886150d7615440069333034e1aa434380c9065a041c191805127323a7c1ba8b51176100a6058800d26661aec3548551034e00a4086402381621aec00693330d521a1c011806d0095008e05886bb001a4ccc35480230097043405893330aa2069c014c1b30191008e05886bb0d0a153c2a881a70d0e1aa400686830d86169411e80611aca002c07d80290616008c9ab82af0c16012a014c0b10d761a142a78551034e1a1c354800d0d061b0c2d2823d00c23594999838f184204140ba810f098a14d401480e0821f02c4999810c820b02c435d800d26661aa467f832d020a043653c819716d64e2c5b341058162154499981a701935084ac9835115250186058933302420be4acf80232b5607bc060821129d656e41928060801b02c4361800d0ce6032411f8016819302c400686730d8608fc082404da942564a006c0b10aa207f40d393330242003427980c8801b02c4005810d0d761aa434386c32666154418582e7079a051c11f804d001a19b49ab811314f2043c1598cff065a09e41a8410f94f20ca4075410d8162154407d86c2820b02c435d86a90cd610842478844820717c402492a11dd503ee07d80b103fa13cc0d3854f2666048408180c9a2c6004c027818718e242b4064816f0175040e05886bb0d5207f41198017108a040606a81a481f702c42a8854f001603d417386bb0d5208cc0a340f58d8602c2078c0b104ee00cc258401781621aec354801681d703c4488884116d501ae1118a1702820bc4035867881d3034c8da40b1816204dc973958281c74b9c01a40499dd6012409040e1832e15645d440df86c256e206ccf11227a14c4899407f980a38f403f8e2681a33a5c85d816902ce329c9048f58819f335c2988ce2819b3e347c185311dc502c62a880b08197122c63d405f8916017a047c08f2169032671a8e430a623752063c0e301c2382205ece13017a382ca748e0d00fe02245fd8e1101fa07ba05ec07b00f238446f18e0c817733ac6618c44816b02d47bc8f8f00fe315a05ac0b5010a022462e40b598a602047bf4091814e10140408089012102966bd906505063f02049ce9702be3d62047d0bd0a623bf2022d3d3282e01140698eea80ab3d8403183b2809f013c04786a909da1aea027c04f00aa02ec110811c80ab013c02a8407071e104c20a808f06ea069c2a784b709b6040409c85ad092631ec7758093037647240e6821f23f2090c0918c271a3e4ae476040938a9e4ed40f5405581aa015411791630aa2031a02ad16301aa01548fc83670aa2463a02ac4130a55013e0528551012600640278055016a031406a81590a5607ec1b340b581260ea408e83a5003a029404784b31d8e002c05e40938a9e0294047849301264e4c08e409380160dd42ca95ab210e3414ae781a7037602d40088092818f07f41cf81f909e236b2052c39d0a9e0294047800b023a129c1c780bd89260dd40d38c7b2b9e06ec05ac5770b424ed40e740a5811e0e7408e855108c20b44145866d25ea093430a80a4811f02d405e80bb023a023c0e840bd802202f405a81cc817b02d400580bd03e902d605a80c7001600d4973855111d1031e00580bd821a00d205ac0b50022002c01a855125ce24a205ad06b016a10542a78413266604e46d4834723f2212c1ac8a8f066a2ec205dc39d20fd02d632c80b50212018c25883a3173502d6209839d266602d42ed8ba90bb62a2c6da81970ab2069a05ad333016a2a2499980bb01d62eea05dd33327164b9c2a88930816b03d400580cf27162792051c3dd0419027e1ee820a813b0f741e1409b87ba0f0204cc3dd078d02361ee81de800f0eec003408b87be001a044c3e9000d021e1f28006810b0fac003408387ee001a040c403000d01fe1f8800680fb0ffc003407b87ea001a03cc3e3000d01ce1fe800680d70fe40034069877a001a031c5e9000d017e297843e80bb14bc220405baa9e0172025c073022901160088af48087010402140398022052a018c5b9045500ae065802b1ac609f46b7402b824a0ac2006c0fd002200ac334823f04761af436186830832153cacf800d0a92))) (q (ReplayFast.packedGroup 6 0x3002029cc0b010a38b2016c05319d200b2029c02d001604fc029406d80d20ed2024c64b091a00f201dc0490075018613c8a78800303d403b806d0002567c030861e80ff040c0414077816601fa029c0b300a50006000806d012652342d587af00ee353a049c00100da03d4a4686bf0b5501de11b80c303dd00060058001005300d403b92e48003023407a80b300da00a417c80010a12458c04980991ea601e47af409980da03d4059802905f20004284809322c6026474880791d39026607a80290002142403680b302be02f2049ce9301263d52000c06d01ea02cc01482f90002026c858807b0131026e07a80b30112022c74e8f5f2156057c27880bc813303d474990a71eaa13c4049c15f1c1900a600580f5016636b439087cb0052000403d879c8053002c07a80b31b5a1c843e5806d17c600a43ce408f811e04ec2a78b00811f00445b3408d8aa207f2041c01102c212c203fc053001601dc0058035279203d203ac073236100e62f880d5007101ce2ac80e2808b01140584067831202c2019c0330161016e09780b080b305240584057815202c201cc0390161011e83180b08087310c058403fa82e02c201ed45f016100ee9e980b0806f4ccc0584031a2aa02c2010c6bb0161005e35c80b0801f1aa405840058d4e02c2001ce3d0162008471380050006102c6fa84110616387c61e859b1c72005c5b040058042389c602800500e6003a002c0b1180a015c0108e27000a382401d803126662114234848f2696089c71f8de71c2e19740234031800a382460280211c4e102470f8d5f0de21bdc9088781007a37f40188036807b00141168244807700147048c050042389c2d6802d0812387c6af86f70f02028c018c59b1be900b638480b08043001470483b7004200c403f402181620edc0028e09000208f40018dfd1bea0a542dc8bf10e721d9c3c680a3011a166c32c865d1c3e38fc20b93331c7200840cb80990d5211a423c815d01d238ea010c4fd09ee36dcad88e3a8007000411e8dfd1bea081c0028e09052a38f49a98003018e0a0c8298e3f001257e442885ad248a389a004c04105061ccc90786ef0e9608a40318730800b02c400082391bfa37d471e803b0de2478c9d08e3f0012081c11f8c05007a47e430f95b123f606fc0168e3b1c2e01d4150800508ea49ec35c8021031e38bc2d68603287d00f600082391bfa08fc6db83011c2e3c3c053403b8012000411f8c051bea00ec71e8923007a01fc007ce1f210a03549a591f9014d00260008e3d001e08e46fe823f180a036c0728de700123f9401f8db6806338f420e8e27180a00c46fe83bf071238ec23d95b11c7e36dc928803f8602385a018ce3d1c4e00fc0738df50076248c3789211006e00c42d6808d1bca19747178e3f06c6010c701845b1071010e8eb90e4806300040188df4806f00046fa8e3d014616b4018c1ed06ee464c0998e02804302c40198001004238242ca8e3d0d72301401b8e2700fe00fc05180310b5a16c46fe8e3f02a61004326403f81ce1e3437c8923007637d201bcc051c7a00dc0398e1f272653a201bc0b10066008470485951c7a301420492bd1c3e357c37b87810146027c2d6865d1c7e19342478c430ca2553c05340059c72270c0024021a726165471e8001004200dc60282391bfa37d4750803b040e00fc63290291c7e16cc04180a2807f000411c8dfd1bea081c01d827b059208a4397878d014600c42d98e270eca38fa01bc23f00010086000823f019d005608580b0801303fc02d400582e205bc6f34001801600147ac80010012005413a8fa301a1002601f80058002002c00a8ca702e205ac56d90bb1c220084088814f24661c1c856822f011e03540d3940f07a50006058800b002a329c00080052696270c74b827502d242ec290940f260a0ee2002c015194e019c7ac400180160054653841d084200047ac816b15b600847084001816242bc85f80050b6243042dc8001056e16b400a84210a420164007930726960dac0198673006e219c74b400581620054210852100b242bc20e90bf001e329c02185950732028c3c3878d0ebe1be4002809d001202ac4918d7b01b603947ac83090b4a016c27c81af0629001605890bf002a1084290805900861654051878d0df21e2438a841d073206748579307194e02dc056847908e6248c85e90b5000a0484ade817d1df901660058015194e07f40a28f5902d63842021c015084210740058ca7006e3a5c0108e1102d600fe4e18f58806f02c40ce8015084214840058ca7029a059413a8f59036a503c6128d7b088a037401b92d101550056058800b002a010c02c80931c22026c2908411007e5684a0790af022602c485f930702fe154c35e81210d5242f404780e1019616c4860409b8086005402c80930e06384202cc00b0086016470880770162010c290959e80b302c408895a10a4208bc0609576808700547ac90bb02ce05b407d8e96802b02c407c814903fa4d2caa781572602067400a81db03b23a5c77e90bd213a010c0da93531c22058c85d8623082242a485783570a0611e404d87350ec20c3c8be40439af6010c0208fc0808702c46bd93011d2e01640ab81d9213a076c85e934b01f2553c00a8efd037e07f40ce81490202000411d90bf1f82419461180a5251a010c14b81cb100a1bec86090410cb2) (q (ReplayFast.packedGroup 6 0x55740d38001011a004402b93cd0242004c051804d026e3d8445a944500c9004e00480c1000e000c01880d5000a42142a7855107a60074050800f240e1c2c08d81a70e0e000400b400d801a029a002c0010012000c00780210062153c90380368003002406a80c101a615440018031000a0214038854f003600740d5800101260f4c04183db23920d82004c54f001100360038551000600c404681c9080a02046164009801a00242a88003001e0084018808d002a00140d384ed263e004c00f807726a60264013868f0b1616342c4805d0046006403880c304e600cc012896300a2095a012c003006201dc9a9808d0056009403c80891edd009e001809307b5007e0d385510006003c0188015000a1c1c00f93530132009cadc802f0076204401a831b252100d62a881a7003e009cadc8003001e0084018800d26a6026405c8707002613b498f8009000e002c0468033019a072401a8051025608d2019c551000600c402a809a805f000c00780210062007c2a8800d26a602640d380b90e0e0edc276931f0012023401680a300c23d8409b806b00c900b6001800f004213b498f81a70aa200c4046807300c22d9c5b080630139009e0018031003200bc60e401f834e02e400180310e0e003c01084ed001a00240038551001602340258175215a029c0e48035008e04ac05740138006003c01084ed034e002400385510062023404280770e0e004c05c803d009642b4adc801905be024400bc36524a5004e00180310012003c01084ed00ee1c1c0d38551294a123c0178eeb2b72012a006c0090aa2000c007802100620014019801100ae153c0d380f30ce619ac090805f010a18e402580770e160bacadc40098aa2000c0188005005a00442a78307001a00249bc80f70966125ca888485050a51ac789400d805a000c01880fd010a06aa004c0030062003c2a78307004200b4008805708a202940798ccb034e124c2a88009076e41542408f45005e56e41a38013001a2f945b092731739004e001800f0042142c046925302e6141440d400d800e1544001800f0042142c018808d003e4ed404b8505122900260018031001e153c1838021005a004402b80a501e600140d38551011a009c0308d33001205d403a4009a82a2242003c003001e13bc0104003800603640068009010a001a004c0fd26dd001e00680d926a6000c1ec85510026001c00680d926a6000c1ec808d002e00e478e8f471ef2351c04980088073003406c935300060f640468005061e02246a18f191e86305402082830cc2024c7948f9f052a081c0998aed1102414c79b84451eee14fc7c04017801a03649a9800307b202347c78f7f1e9a3c846a6808b1eea07bc04980c31e6219cc05f8bd91f3601a40478654800f003406c935300060f6404680170126567c01c8f8f1efe3d347908d4d1dce3cc472f846d01de010414a820717b2001c3d94039a6a6023401c8f1d1e8e3de46a380099e5a0a54103800910d100e69a9808d00fa01ec0448d431ed63dec78c8f4300820a0c278866101261e7c40282951e51005e00680d926a6000c1ec8551002701841da8069002e3f846cc90810506004a00bc10903820ecc0198f6080270a3c032400381b21544006808d018a035403881ef2aee4d4c17c85ab0032153c0d3808502b256e40d580c90962072407680031d92057c7c7400d800a069c06c800d002e004c22a8de30e0e53a470383d905d6012c06a85512b71004e0068013006f13b403b4013802600b606c906a802703643cb8013011a42b40168037016a013c02281868027069c008812101b2004c6f1870729d2012a009c1a70022048406c808d005a00dc05a8013009e3e5c7c485311dcd00de0d380110242154401980d900c20ed47b0807300d20704895402d8aa2004401980d9034e02340438027076a07047b040158d0a13940104005805a00e404f8551006e07f40218005001600fc0168c6305da0054022931e80733a8401c404794ca04ec547404589e2011201fc0d701aa0cfc01f404580a6013c202402d813e00b42768036805b027c00880a9005a0114023906b0269011e04f804900cd00b6022809f005a16b40548011000a02149a980932bba4bdc2a8809500b2011c05d842480b30a2401280651a9a3cc47a68bd91e41011e04f8005008a024caee80a925ee02542a89353010a00b42d6801100b2015403d8f2d1a8e3d1c78e80471e75016604f80050152011404995dd26a6021401685ad0022154404a80551e4e3cd478b8f411a82011e8f4829304120022022c5510a9e027c01b84ef034e02a404f8011096207f40228043008e001408180c100b601640f7805280b3004425881fd03224d4c04b81c901da4432022c09f0152011c008800506ea01fc0c8805926a6153c0d381030182016c0379577019207240768f8f224601b40304039834e027c00280390206079c022407f813e004400288ed00fd02a606f809e814b153c07840878242009c0308073225644540438cea81473e347cb807b1ee50246026840480a7024402980a6813f06cc04f8a790aa203aa04fc00d0166038c0d3869d00e61b3204ec1211f2e157c929409b804a0192000c2330001005600a800081334fd40004093847a000200bc0170001021611f80008107003c0ad4077883a0642016c02d03f9014e02980890102) (ReplayFast.packedGroup 2 0x1600a40468003001e00c42a880070012030406a8001000a0f4c385854f003a046c90380a10022004c02d800c8027004400480c1000e000c01880d5000a42142a7855107a60074050800f240e1c2c08d81a70e0e00040468121005a0242008c0030062002406a800507a642142a792070aa2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36982 : (runProg 6 (evenMask 217) (s36982,get4 s36982 0) p36982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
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
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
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
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h27 h28 h30 h46 h48 h54 h58 h61 h64 h76 h82 h84 h91 h96 h107 h110 h112 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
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
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s36982 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4308,(R Z7592 u28 28),(R u1 Z3 1)⟩,⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R Z5515 u96 96),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1836,Z6741,Z1836,Z1836⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7112,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4628,(R Z7716 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R (R Z5624 u96 96) u107 107),Z1082,Z1082⟩,⟨(R u71 Z2010 71),Z6817,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7232,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z369 71),(R Z5012 u107 107),Z7800,(R u71 Z369 71)⟩,⟨(R u27 Z1358 27),(R (R (R Z5718 u48 48) u107 107) u112 112),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2204,Z6894,Z2204,Z2204⟩,⟨Z3376,Z7364,Z3376,Z3376⟩⟩,⟨⟨Z625,(R (R Z5297 u48 48) u112 112),Z625,Z625⟩,⟨Z1729,(R (R Z5817 u48 48) u112 112),Z1729,Z1729⟩,⟨(R u121 Z2535 121),Z7001,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3754,Z7473,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4440 u96 96),Z7618,(R u65 Z25 65)⟩,⟨Z881,Z5540,Z881,Z881⟩,⟨(R Z1869 u116 116),Z6758,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2832,Z7148,Z2832,Z2832⟩⟩,⟨⟨Z295,(R (R Z4663 u48 48) u112 112),(R Z7738 u28 28),Z295⟩,⟨(R u7 Z1146 7),(R Z5646 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2056 u48 48),(R Z6840 u28 28),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z3032 57),Z7259,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5037 u48 48) u112 112),Z7824,(R u65 Z431 65)⟩,⟨Z1490,Z5744,Z1490,Z1490⟩,⟨Z2282,Z6917,Z2282,Z2282⟩,⟨Z3470,(R (R Z7409 u82 82) u116 116),Z3470,Z3470⟩⟩,⟨⟨Z654,(R Z5346 u96 96),Z654,Z654⟩,⟨Z1754,(R (R Z5841 u48 48) u112 112),Z1754,Z1754⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7031,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4056,(R Z7495 u82 82),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4494,(R Z7647 u28 28),(R u1 Z41 1)⟩,⟨(R u84 (R Z1017 u82 82) 84),Z5576,(R u84 (R Z1017 u82 82) 84),(R u84 (R Z1017 u82 82) 84)⟩,⟨Z1922,Z6774,Z1922,Z1922⟩,⟨Z2862,(R Z7168 u116 116),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z320 71),Z4720,(R Z7762 u28 28),(R u71 Z320 71)⟩,⟨Z1202,Z5671,Z1202,Z1202⟩,⟨(R u57 Z2089 57),Z6857,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7280,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z5201 u48 48) u112 112),Z7850,(R Z487 u76 76)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5774,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2332,Z6938,Z2332,Z2332⟩,⟨Z3522,Z7436,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z707 7),Z5377,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1787,Z5860,Z1787,Z1787⟩,⟨Z2651,(R Z7054 u82 82),Z2651,Z2651⟩,⟨Z4112,(R (R Z7526 u28 28) u82 82),Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4564 u48 48) u112 112),(R Z7683 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1051,(R Z5598 u96 96),Z1051,Z1051⟩,⟨Z1963,(R Z6794 u82 82),Z1963,Z1963⟩,⟨Z2897,(R Z7203 u82 82),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z337 7),Z4977,Z7782,(R u7 Z337 7)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5692 u48 48) u112 112),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6874,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3317,Z7301,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z548 12),Z5257,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u65 Z1689 65),(R (R (R Z5796 u48 48) u107 107) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2427,Z6973,Z2427,Z2427⟩,⟨Z3644,Z7455,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5401 u48 48) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1820,Z6719,Z1820,Z1820⟩,⟨Z2671,Z7074,Z2671,Z2671⟩,⟨Z4265,(R (R Z7550 u82 82) u116 116),Z4265,Z4265⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4392,(R Z7596 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R Z5520 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1846,Z6745,Z1846,Z1846⟩,⟨Z2764,Z7123,Z2764,Z2764⟩⟩,⟨⟨Z262,Z4644,Z7722,Z262⟩,⟨(R (R Z1125 u82 82) u118 118),(R (R (R Z5632 u48 48) u96 96) u112 112),(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨(R u71 Z2018 71),Z6822,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),Z7244,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),Z5017,Z7808,(R u1 Z392 1)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u155 155),(R Z5724 u107 107),(R (R (R u27 Z1366 27) u28 28) u155 155),(R (R (R u27 Z1366 27) u28 28) u155 155)⟩,⟨(R Z2213 u171 171),Z6898,(R Z2213 u171 171),(R Z2213 u171 171)⟩,⟨Z3384,(R Z7375 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z635,Z5305,Z635,Z635⟩,⟨Z1736,(R (R Z5821 u48 48) u112 112),Z1736,Z1736⟩,⟨(R u121 Z2544 121),Z7006,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3794,(R Z7477 u116 116),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4452 u96 96),Z7622,(R u65 Z29 65)⟩,⟨(R Z887 u20 20),Z5549,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1893,(R Z6762 u116 116),Z1893,Z1893⟩,⟨Z2849,Z7154,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4667 u48 48) u112 112),(R Z7743 u28 28),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R Z5652 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2068,(R Z6844 u28 28),Z2068,Z2068⟩,⟨(R u121 Z3046 121),Z7265,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z450,(R (R Z5041 u48 48) u112 112),Z7829,Z450⟩,⟨(R (R Z1498 u94 94) u125 125),Z5752,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6923,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3489,Z7416,Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5351 u96 96),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1758,(R (R Z5846 u48 48) u112 112),Z1758,Z1758⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),(R Z7039 u82 82),(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩,⟨Z4076,(R Z7506 u82 82),Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4524,Z7654,(R u1 Z45 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5582,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1928,Z6781,Z1928,Z1928⟩,⟨Z2866,Z7179,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z325 71),Z4934,Z7770,(R u71 Z325 71)⟩,⟨(R u84 Z1209 84),(R Z5676 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2102 57),(R Z6861 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7285 u116 116),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z491,Z5234,Z491,Z491⟩,⟨(R Z1605 u91 91),Z5779,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z6942,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3546,Z7440,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5383 u48 48) u107 107) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1791,Z5866,Z1791,Z1791⟩,⟨Z2657,Z7059,Z2657,Z2657⟩,⟨(R Z4220 u107 107),(R Z7533 u82 82),(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4580,(R Z7696 u28 28),(R u12 Z152 12)⟩,⟨Z1058,(R (R Z5608 u96 96) u107 107),Z1058,Z1058⟩,⟨Z1977,(R Z6800 u82 82),Z1977,Z1977⟩,⟨Z2914,(R Z7211 u82 82),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4984 u48 48) u96 96) u112 112),Z7787,(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),Z5697,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u110 Z2169 110),(R Z6879 u116 116),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3322,(R Z7313 u82 82),Z3322,Z3322⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z5270 u48 48) u112 112),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1698 65),(R (R (R Z5800 u48 48) u107 107) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6980 u116 116),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3661,(R Z7459 u116 116),Z3661,Z3661⟩⟩,⟨⟨Z754,Z5406,Z754,Z754⟩,⟨Z1824,Z6724,Z1824,Z1824⟩,⟨Z2678,Z7078,Z2678,Z2678⟩,⟨Z4276,(R Z7561 u82 82),Z4276,Z4276⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4408,Z7602,(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z5524,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1853,(R Z6750 u82 82),Z1853,Z1853⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7132 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z269,(R (R Z4652 u48 48) u112 112),Z7727,Z269⟩,⟨Z1129,(R (R (R Z5636 u48 48) u96 96) u112 112),Z1129,Z1129⟩,⟨(R u71 Z2023 71),Z6828,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,(R Z7249 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5022 u48 48) u107 107) u112 112),(R Z7813 u116 116),(R u65 Z415 65)⟩,⟨Z1461,(R (R Z5733 u48 48) u112 112),Z1461,Z1461⟩,⟨(R u12 Z2246 12),(R Z6903 u82 82),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3390,(R Z7390 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z644,Z5312,Z644,Z644⟩,⟨Z1741,Z5829,Z1741,Z1741⟩,⟨(R u121 Z2551 121),Z7011,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3818,Z7482,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4468 u96 96),(R Z7630 u116 116),(R u65 Z33 65)⟩,⟨(R u84 Z944 84),(R Z5557 u107 107),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1900,Z6766,Z1900,Z1900⟩,⟨Z2853,Z7159,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z310 7),Z4688,(R (R Z7752 u28 28) u116 116),(R u7 Z310 7)⟩,⟨(R u71 Z1169 71),Z5661,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2077 u112 112),Z6849,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7272,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z459,Z5046,Z7834,Z459⟩,⟨Z1556,(R (R Z5761 u48 48) u112 112),Z1556,Z1556⟩,⟨Z2310,Z6927,Z2310,Z2310⟩,⟨Z3498,(R Z7421 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z683,Z5358,Z683,Z683⟩,⟨Z1762,(R (R Z5851 u48 48) u112 112),Z1762,Z1762⟩,⟨Z2619,Z7045,Z2619,Z2619⟩,⟨Z4092,(R Z7513 u82 82),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4540,Z7659,(R u65 Z66 65)⟩,⟨Z1028,(R Z5588 u96 96),Z1028,Z1028⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6785,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2874,Z7193,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z329 71),Z4947,(R Z7774 u116 116),(R u71 Z329 71)⟩,⟨(R u84 Z1221 84),(R (R Z5680 u48 48) u112 112),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2126 121),Z6866,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3255,(R Z7290 u116 116),Z3255,Z3255⟩⟩,⟨⟨(R u27 (R u12 Z499 12) 27),(R Z5241 u96 96),(R u27 (R u12 Z499 12) 27),(R u27 (R u12 Z499 12) 27)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5783,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z6950 u82 82),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3608,(R Z7444 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z723 7),(R Z5388 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1803,Z5871,Z1803,Z1803⟩,⟨(R Z2661 u116 116),Z7063,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4236,(R (R Z7537 u82 82) u116 116),Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4596 u48 48) u107 107) u112 112),Z7705,(R Z189 u76 76)⟩,⟨Z1070,(R Z5614 u96 96),Z1070,Z1070⟩,⟨(R u7 Z1987 7),Z6807,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7219,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4995 u48 48) u112 112),Z7791,(R u71 Z361 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5701,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2177,Z6886,Z2177,Z2177⟩,⟨Z3351,Z7326,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z564 12),(R Z5282 u107 107),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u65 Z1704 65),(R Z5806 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2453 u107 107),Z6986,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3670,Z7464,Z3670,Z3670⟩⟩,⟨⟨(R u12 Z770 12),Z5411,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1828,Z6728,Z1828,Z1828⟩,⟨(R Z2689 u20 20),(R Z7084 u82 82),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨(R (R Z4287 u48 48) u112 112),Z7569,(R (R Z4287 u48 48) u112 112),(R (R Z4287 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4416,Z7612,(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z5530,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1862,(R Z6754 u28 28),Z1862,Z1862⟩,⟨Z2827,Z7141,Z2827,Z2827⟩⟩,⟨⟨Z289,(R (R Z4656 u48 48) u112 112),(R Z7734 u28 28),Z289⟩,⟨(R u7 Z1139 7),(R Z5641 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2042,Z6833,Z2042,Z2042⟩,⟨(R u57 (R u27 Z3022 27) 57),(R Z7253 u28 28),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5027 u107 107),Z7820,(R u65 Z424 65)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5738,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2256,Z6911,Z2256,Z2256⟩,⟨Z3446,(R Z7404 u82 82),Z3446,Z3446⟩⟩,⟨⟨Z650,Z5338,Z650,Z650⟩,⟨Z1750,Z5837,Z1750,Z1750⟩,⟨Z2564,(R Z7020 u116 116),Z2564,Z2564⟩,⟨Z3825,Z7487,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4486 u48 48) u112 112),Z7637,(R u1 Z37 1)⟩,⟨(R u84 Z1001 84),(R (R Z5571 u48 48) u112 112),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1914,Z6770,Z1914,Z1914⟩,⟨Z2857,Z7163,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z316 7),Z4704,(R (R Z7757 u28 28) u116 116),(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),Z5666,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2081 u112 112),Z6853,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3107,(R Z7276 u116 116),Z3107,Z3107⟩⟩,⟨⟨Z476,Z5054,(R Z7844 u116 116),Z476⟩,⟨Z1577,(R (R Z5770 u48 48) u112 112),Z1577,Z1577⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6933,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3506,Z7428,Z3506,Z3506⟩⟩,⟨⟨(R u110 Z693 110),(R (R Z5366 u48 48) u112 112),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1766,Z5855,Z1766,Z1766⟩,⟨Z2623,Z7049,Z2623,Z2623⟩,⟨Z4100,(R (R Z7520 u82 82) u116 116),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4556 u107 107),Z7674,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,(R Z5594 u96 96),Z1044,Z1044⟩,⟨Z1954,Z6789,Z1954,Z1954⟩,⟨Z2878,Z7197,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z333 71),Z4967,Z7778,(R u71 Z333 71)⟩,⟨Z1235,(R (R Z5688 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2140,Z6870,Z2140,Z2140⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7297 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5246 u96 96),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u1 Z1666 1),Z5787,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2413,(R (R Z6957 u82 82) u116 116),Z2413,Z2413⟩,⟨Z3633,(R Z7448 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5397 u48 48) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1816 u107 107),Z6715,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2665,Z7069,Z2665,Z2665⟩,⟨Z4244,(R (R Z7544 u82 82) u116 116),Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4616 u107 107),Z7712,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1075,(R (R (R (R Z5618 u48 48) u96 96) u107 107) u112 112),Z1075,Z1075⟩,⟨(R u7 Z1995 7),Z6811,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),Z7224,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z365 71),Z5000,Z7795,(R u71 Z365 71)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5707,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2195,Z6890,Z2195,Z2195⟩,⟨Z3359,Z7347,Z3359,Z3359⟩⟩,⟨⟨Z615,(R (R Z5292 u48 48) u112 112),Z615,Z615⟩,⟨Z1718,(R Z5812 u107 107),Z1718,Z1718⟩,⟨(R u57 Z2515 57),(R Z6995 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3696,Z7469,Z3696,Z3696⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5509 u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1832,Z6735,Z1832,Z1832⟩,⟨Z2719,(R Z7097 u28 28),Z2719,Z2719⟩,⟨Z4300,(R Z7588 u28 28),Z4300,Z4300⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4372 u96 96),(R Z7593 u28 28),(R u1 Z4 1)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z5516 u96 96),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1837,Z6742,Z1837,Z1837⟩,⟨Z2757,Z7113,Z2757,Z2757⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4632,Z7718,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R (R (R Z5625 u48 48) u96 96) u112 112),Z1088,Z1088⟩,⟨(R u71 Z2012 71),Z6818,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2955 121),Z7239,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z370 71),Z5013,(R Z7801 u116 116),(R u71 Z370 71)⟩,⟨(R (R (R u27 Z1362 27) u28 28) u155 155),(R Z5720 u107 107),(R (R (R u27 Z1362 27) u28 28) u155 155),(R (R (R u27 Z1362 27) u28 28) u155 155)⟩,⟨Z2207,Z6895,Z2207,Z2207⟩,⟨Z3378,Z7367,Z3378,Z3378⟩⟩,⟨⟨Z628,Z5298,Z628,Z628⟩,⟨Z1730,(R (R Z5818 u48 48) u112 112),Z1730,Z1730⟩,⟨(R u121 Z2538 121),Z7002,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3756,Z7474,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4442 u48 48) u96 96) u112 112),Z7619,(R u65 Z26 65)⟩,⟨Z882,(R Z5542 u107 107),Z882,Z882⟩,⟨(R Z1870 u116 116),Z6759,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2833,(R Z7150 u116 116),Z2833,Z2833⟩⟩,⟨⟨Z296,(R (R Z4664 u48 48) u112 112),(R (R Z7739 u28 28) u116 116),Z296⟩,⟨(R u7 Z1148 7),(R Z5648 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2057,(R Z6841 u28 28),Z2057,Z2057⟩,⟨(R u57 (R u27 Z3033 27) 57),Z7261,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨Z436,(R (R Z5038 u48 48) u112 112),(R Z7825 u116 116),Z436⟩,⟨(R (R Z1495 u94 94) u125 125),Z5745,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z6918 u82 82),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3472,Z7411,Z3472,Z3472⟩⟩,⟨⟨Z657,(R Z5347 u96 96),Z657,Z657⟩,⟨Z1755,(R (R Z5842 u48 48) u112 112),Z1755,Z1755⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7032 u116 116),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z4060,(R (R Z7502 u28 28) u82 82),Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4504,(R Z7651 u28 28),(R u1 Z42 1)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),Z5578,(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R u84 (R Z1018 u82 82) 84) u116 116)⟩,⟨Z1923,Z6776,Z1923,Z1923⟩,⟨Z2863,(R Z7170 u116 116),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z321 71),Z4724,(R Z7763 u28 28),(R u71 Z321 71)⟩,⟨(R Z1203 u20 20),(R (R (R Z5673 u48 48) u107 107) u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2093 57),Z6858,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7281 u116 116),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z488 u76 76),Z5206,(R Z7851 u116 116),(R Z488 u76 76)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5775,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2334,Z6939,Z2334,Z2334⟩,⟨Z3524,Z7437,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z710 7),Z5378,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1788,Z5861,Z1788,Z1788⟩,⟨Z2652,Z7055,Z2652,Z2652⟩,⟨Z4116,(R (R Z7528 u28 28) u82 82),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4568,(R Z7688 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1053,(R (R Z5599 u96 96) u107 107),Z1053,Z1053⟩,⟨(R u110 Z1965 110),(R Z6795 u82 82),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7204 u82 82),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z338 7),Z4978,Z7783,(R u7 Z338 7)⟩,⟨(R u121 Z1268 121),Z5693,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6875,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3318,Z7302,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z5261 u48 48) u112 112),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u65 Z1692 65),(R (R (R Z5797 u48 48) u107 107) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2441,Z6975,Z2441,Z2441⟩,⟨Z3645,Z7456,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5402 u48 48) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1821,Z6720,Z1821,Z1821⟩,⟨Z2672,Z7075,Z2672,Z2672⟩,⟨Z4267,(R Z7552 u82 82),Z4267,Z4267⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4396 u48 48) u112 112),Z7598,(R u1 Z13 1)⟩,⟨(R u1 Z819 1),Z5521,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1848,(R Z6746 u116 116),Z1848,Z1848⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7129 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z265,(R (R Z4649 u48 48) u112 112),Z7723,Z265⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z5633 u48 48) u96 96) u112 112),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2019 71),Z6823,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z7245,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z396 1),Z5018,Z7809,(R u1 Z396 1)⟩,⟨(R u84 Z1435 84),(R (R Z5725 u48 48) u112 112),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2242,(R Z6899 u116 116),Z2242,Z2242⟩,⟨Z3385,Z7377,Z3385,Z3385⟩⟩,⟨⟨Z637,Z5308,Z637,Z637⟩,⟨Z1738,(R (R Z5822 u48 48) u112 112),Z1738,Z1738⟩,⟨(R u121 Z2547 121),(R Z7007 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3795,Z7478,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4456 u96 96),Z7624,(R u65 Z30 65)⟩,⟨(R Z888 u20 20),Z5550,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1894,Z6763,Z1894,Z1894⟩,⟨Z2850,Z7155,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4668 u48 48) u112 112),(R (R Z7746 u28 28) u116 116),(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),Z5655,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2069,(R Z6845 u28 28),Z2069,Z2069⟩,⟨(R u121 Z3055 121),Z7266,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u12 Z452 12),Z5042,(R Z7830 u116 116),(R u12 Z452 12)⟩,⟨(R Z1499 u125 125),(R (R (R Z5754 u48 48) u107 107) u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6924,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3491,Z7417,Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5354 u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1759,(R (R Z5848 u48 48) u112 112),Z1759,Z1759⟩,⟨(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),Z7040,(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122)⟩,⟨Z4080,(R Z7508 u82 82),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4526 u48 48) u112 112),Z7656,(R u65 Z62 65)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),Z5584,(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,⟨Z1931,Z6782,Z1931,Z1931⟩,⟨Z2868,Z7182,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z326 71),Z4935,Z7771,(R u71 Z326 71)⟩,⟨Z1212,(R Z5677 u107 107),Z1212,Z1212⟩,⟨(R u121 Z2115 121),Z6863,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z7287,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R Z492 u76 76),(R Z5235 u96 96),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1614,Z5780,Z1614,Z1614⟩,⟨(R u126 (R u110 Z2382 110) 126),Z6943,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3547,Z7441,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z719 7),(R Z5384 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1792,Z5867,Z1792,Z1792⟩,⟨Z2658,Z7060,Z2658,Z2658⟩,⟨Z4224,(R Z7534 u82 82),Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4584,Z7698,(R Z164 u20 20)⟩,⟨Z1062,(R Z5609 u96 96),Z1062,Z1062⟩,⟨(R u7 Z1981 7),(R Z6802 u82 82),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R Z7213 u82 82) u116 116),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4989 u96 96),Z7788,(R u7 Z342 7)⟩,⟨(R u121 Z1280 121),Z5698,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2171,(R Z6881 u116 116),Z2171,Z2171⟩,⟨Z3323,(R Z7314 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u12 Z557 12),Z5275,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u65 Z1700 65),(R (R (R Z5801 u48 48) u107 107) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2450 u107 107) u112 112),(R Z6982 u28 28),(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3663,Z7461,Z3663,Z3663⟩⟩,⟨⟨Z758,Z5407,Z758,Z758⟩,⟨Z1825,Z6725,Z1825,Z1825⟩,⟨Z2680,Z7079,Z2680,Z2680⟩,⟨Z4284,(R (R Z7562 u82 82) u116 116),Z4284,Z4284⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4409,(R Z7603 u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R (R Z5525 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1855,Z6751,Z1855,Z1855⟩,⟨(R Z2771 u125 125),(R (R Z7135 u28 28) u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z270,(R (R Z4653 u48 48) u112 112),(R Z7728 u116 116),Z270⟩,⟨(R u7 Z1132 7),(R (R (R Z5637 u48 48) u96 96) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,Z6830,Z2030,Z2030⟩,⟨(R u57 Z3019 57),(R Z7250 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5024 u107 107),Z7814,(R u65 Z418 65)⟩,⟨Z1464,(R (R Z5734 u48 48) u112 112),Z1464,Z1464⟩,⟨Z2250,Z6905,Z2250,Z2250⟩,⟨Z3441,Z7392,Z3441,Z3441⟩⟩,⟨⟨Z646,Z5328,Z646,Z646⟩,⟨Z1744,Z5830,Z1744,Z1744⟩,⟨Z2556,(R Z7014 u116 116),Z2556,Z2556⟩,⟨Z3821,Z7483,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4478 u107 107),Z7631,(R u65 Z34 65)⟩,⟨(R u84 Z947 84),(R Z5558 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1903,Z6767,Z1903,Z1903⟩,⟨Z2854,Z7160,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z312 7),Z4692,(R Z7753 u28 28),(R u7 Z312 7)⟩,⟨(R u71 Z1171 71),Z5662,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2078 u112 112),Z6850,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7273,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z460,Z5048,(R Z7835 u116 116),Z460⟩,⟨Z1557,Z5766,Z1557,Z1557⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6928,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3500,Z7425,Z3500,Z3500⟩⟩,⟨⟨(R u110 Z685 110),Z5361,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1763,(R (R Z5852 u48 48) u112 112),Z1763,Z1763⟩,⟨Z2620,Z7046,Z2620,Z2620⟩,⟨(R (R Z4094 u48 48) u112 112),(R Z7515 u82 82),(R (R Z4094 u48 48) u112 112),(R (R Z4094 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4544,Z7661,(R u65 Z68 65)⟩,⟨Z1032,(R (R Z5589 u96 96) u107 107),Z1032,Z1032⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6786,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2875,Z7194,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z330 71),Z4948,Z7775,(R u71 Z330 71)⟩,⟨Z1224,Z5681,Z1224,Z1224⟩,⟨(R u121 Z2128 121),(R Z6867 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3256,(R Z7292 u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u27 (R u12 Z503 12) 27),(R Z5242 u96 96),(R u27 (R u12 Z503 12) 27),(R u27 (R u12 Z503 12) 27)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5784,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z6952 u82 82),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3610,(R Z7445 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5390 u48 48) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1813 u107 107),Z5872,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2662 u116 116),Z7064,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4240,(R Z7538 u82 82),Z4240,Z4240⟩⟩⟩,⟨⟨⟨Z194,(R Z4600 u107 107),Z7706,Z194⟩,⟨Z1072,(R Z5615 u96 96),Z1072,Z1072⟩,⟨(R u7 Z1990 7),(R Z6808 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7220,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4996,(R Z7792 u116 116),(R u71 Z362 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5704,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u110 Z2180 110),(R Z6887 u82 82),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3352,Z7337,Z3352,Z3352⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u140 140),(R Z5283 u107 107),(R (R (R u12 Z569 12) u28 28) u140 140),(R (R (R u12 Z569 12) u28 28) u140 140)⟩,⟨Z1706,(R Z5808 u107 107),Z1706,Z1706⟩,⟨Z2507,Z6988,Z2507,Z2507⟩,⟨Z3689,Z7465,Z3689,Z3689⟩⟩,⟨⟨Z772,Z5413,Z772,Z772⟩,⟨Z1829,Z6731,Z1829,Z1829⟩,⟨(R Z2690 u20 20),(R Z7089 u82 82),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨(R (R Z4288 u48 48) u112 112),Z7572,(R (R Z4288 u48 48) u112 112),(R (R Z4288 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4420,Z7614,(R u65 Z22 65)⟩,⟨(R Z859 u82 82),Z5531,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R Z1865 u116 116),Z6755,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2828,Z7145,Z2828,Z2828⟩⟩,⟨⟨Z290,(R (R Z4658 u48 48) u112 112),(R Z7735 u28 28),Z290⟩,⟨(R u7 Z1141 7),(R Z5642 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2052 u48 48),Z6834,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3029 57),(R Z7254 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5029 u48 48) u112 112),(R Z7821 u116 116),(R u65 Z427 65)⟩,⟨Z1484,Z5739,Z1484,Z1484⟩,⟨(R u12 Z2257 12),Z6912,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3447,(R Z7405 u82 82),Z3447,Z3447⟩⟩,⟨⟨Z651,Z5339,Z651,Z651⟩,⟨Z1751,(R (R Z5838 u48 48) u112 112),Z1751,Z1751⟩,⟨Z2576,Z7022,Z2576,Z2576⟩,⟨Z3854,(R Z7488 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4487 u48 48) u112 112),Z7639,(R u1 Z38 1)⟩,⟨(R u84 Z1002 84),Z5572,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1919,Z6771,Z1919,Z1919⟩,⟨Z2858,Z7164,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z317 7),Z4708,(R Z7759 u28 28),(R u7 Z317 7)⟩,⟨Z1182,Z5667,Z1182,Z1182⟩,⟨(R Z2082 u112 112),(R Z6854 u116 116),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7277,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z483,Z5055,Z7845,Z483⟩,⟨Z1594,(R (R Z5771 u48 48) u112 112),Z1594,Z1594⟩,⟨(R (R Z2321 u61 61) u173 173),Z6934,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3517,Z7429,Z3517,Z3517⟩⟩,⟨⟨(R u110 Z696 110),Z5371,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1768,Z5856,Z1768,Z1768⟩,⟨Z2632,Z7050,Z2632,Z2632⟩,⟨Z4102,(R (R Z7522 u28 28) u82 82),Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4561 u48 48) u112 112),Z7675,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,(R Z5595 u96 96),Z1046,Z1046⟩,⟨(R u110 Z1955 110),Z6790,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2884,Z7198,Z2884,Z2884⟩⟩,⟨⟨Z334,(R Z4970 u107 107),Z7779,Z334⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5689 u48 48) u112 112),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2151,Z6871,Z2151,Z2151⟩,⟨(R (R Z3260 u125 125) u128 128),Z7298,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z5247,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u1 Z1668 1),Z5788,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2423 u48 48),(R Z6961 u28 28),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3635,(R Z7449 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5398 u48 48) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1817 u107 107),Z6716,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2667,Z7070,Z2667,Z2667⟩,⟨Z4245,(R Z7546 u82 82),Z4245,Z4245⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4622 u48 48) u112 112),Z7713,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R (R Z5619 u96 96) u107 107),Z1076,Z1076⟩,⟨(R u7 Z1996 7),Z6812,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),(R Z7225 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z366 71),Z5001,(R Z7796 u116 116),(R u71 Z366 71)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z5708 u107 107),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨Z2196,(R Z6891 u28 28),Z2196,Z2196⟩,⟨Z3372,(R Z7356 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z620,(R (R Z5294 u48 48) u112 112),Z620,Z620⟩,⟨Z1723,(R Z5814 u107 107),Z1723,Z1723⟩,⟨(R u57 Z2518 57),(R Z6996 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3750,Z7470,Z3750,Z3750⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5511 u96 96),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1833,(R Z6738 u28 28),Z1833,Z1833⟩,⟨Z2735,Z7101,Z2735,Z2735⟩,⟨Z4301,(R Z7589 u28 28),Z4301,Z4301⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4380,(R Z7594 u28 28),(R u1 Z5 1)⟩,⟨Z811,(R Z5518 u96 96),Z811,Z811⟩,⟨Z1838,Z6743,Z1838,Z1838⟩,⟨Z2758,(R Z7116 u116 116),Z2758,Z2758⟩⟩,⟨⟨Z247,Z4636,Z7720,Z247⟩,⟨Z1105,(R Z5629 u96 96),Z1105,Z1105⟩,⟨(R u71 Z2013 71),(R Z6819 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2956 121),Z7241,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z386,(R (R Z5014 u48 48) u112 112),Z7803,Z386⟩,⟨(R (R (R u27 Z1363 27) u28 28) u155 155),(R Z5722 u107 107),(R (R (R u27 Z1363 27) u28 28) u155 155),(R (R (R u27 Z1363 27) u28 28) u155 155)⟩,⟨(R Z2210 u171 171),Z6896,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3380,Z7371,Z3380,Z3380⟩⟩,⟨⟨Z631,Z5300,Z631,Z631⟩,⟨Z1734,(R (R Z5819 u48 48) u112 112),Z1734,Z1734⟩,⟨(R u121 Z2541 121),Z7003,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3757,Z7475,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4444 u48 48) u96 96) u112 112),Z7620,(R u65 Z27 65)⟩,⟨Z884,(R (R Z5544 u48 48) u112 112),Z884,Z884⟩,⟨Z1871,Z6760,Z1871,Z1871⟩,⟨Z2836,Z7152,Z2836,Z2836⟩⟩,⟨⟨Z297,(R (R Z4665 u48 48) u112 112),(R Z7740 u28 28),Z297⟩,⟨(R u7 Z1149 7),(R Z5650 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2059,(R Z6842 u28 28),Z2059,Z2059⟩,⟨(R u57 (R u27 Z3034 27) 57),Z7262,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨Z440,(R (R Z5039 u48 48) u112 112),Z7827,Z440⟩,⟨(R (R Z1496 u94 94) u125 125),Z5748,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6920,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3475,(R Z7413 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z663,(R Z5349 u96 96),Z663,Z663⟩,⟨Z1756,(R (R Z5844 u48 48) u112 112),Z1756,Z1756⟩,⟨(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),Z7037,(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122)⟩,⟨Z4068,(R Z7503 u82 82),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4508,Z7652,(R u1 Z43 1)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),Z5579,(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R u84 (R Z1019 u82 82) 84) u116 116)⟩,⟨Z1924,(R Z6777 u116 116),Z1924,Z1924⟩,⟨Z2864,(R Z7172 u116 116),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z322 71),Z4732,(R (R Z7764 u28 28) u116 116),(R u71 Z322 71)⟩,⟨(R Z1205 u20 20),(R Z5674 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2095 57),Z6859,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3211,Z7282,Z3211,Z3211⟩⟩,⟨⟨(R Z489 u76 76),(R Z5222 u96 96),(R Z7852 u116 116),(R Z489 u76 76)⟩,⟨(R Z1603 u96 96),Z5776,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2336,Z6940,Z2336,Z2336⟩,⟨Z3525,Z7438,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z713 7),Z5379,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1789,Z5862,Z1789,Z1789⟩,⟨Z2655,Z7056,Z2655,Z2655⟩,⟨Z4200,(R Z7531 u82 82),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4570,(R Z7692 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,(R (R (R Z5601 u48 48) u96 96) u112 112),Z1054,Z1054⟩,⟨(R u110 Z1968 110),(R Z6797 u82 82),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z7205 u28 28) u82 82),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4979 u96 96),Z7784,(R u7 Z339 7)⟩,⟨(R u121 Z1270 121),Z5695,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u110 Z2163 110),(R Z6876 u116 116),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z3319,Z7303,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z551 12),Z5266,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u65 Z1694 65),(R (R (R Z5798 u48 48) u107 107) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2443,Z6976,Z2443,Z2443⟩,⟨Z3649,Z7457,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z749 71),Z5403,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1822,Z6722,Z1822,Z1822⟩,⟨Z2674,Z7076,Z2674,Z2674⟩,⟨Z4268,(R (R Z7555 u82 82) u116 116),Z4268,Z4268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4400,Z7599,(R u1 Z14 1)⟩,⟨(R u1 Z821 1),Z5522,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1849,Z6748,Z1849,Z1849⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7130 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z267,(R (R Z4650 u48 48) u112 112),Z7724,Z267⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z5634 u48 48) u96 96) u112 112),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R u71 Z2021 71),Z6824,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),(R Z7246 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),Z5019,(R Z7810 u116 116),(R u1 Z398 1)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),Z5730,(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨Z2244,Z6900,Z2244,Z2244⟩,⟨Z3386,Z7383,Z3386,Z3386⟩⟩,⟨⟨Z638,Z5310,Z638,Z638⟩,⟨Z1739,Z5825,Z1739,Z1739⟩,⟨(R u121 Z2548 121),Z7009,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3799,Z7480,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4460 u96 96),Z7627,(R u65 Z31 65)⟩,⟨Z917,(R (R (R Z5552 u48 48) u107 107) u112 112),Z917,Z917⟩,⟨Z1895,Z6764,Z1895,Z1895⟩,⟨Z2851,(R Z7156 u116 116),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4670 u48 48) u112 112),(R Z7748 u28 28),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),(R (R Z5656 u48 48) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2072,(R (R Z6846 u28 28) u116 116),Z2072,Z2072⟩,⟨(R (R Z3069 u91 91) u107 107),Z7267,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u12 Z453 12),Z5044,Z7831,(R u12 Z453 12)⟩,⟨Z1553,(R Z5756 u107 107),Z1553,Z1553⟩,⟨(R (R Z2294 u76 76) u112 112),Z6925,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3495,Z7418,Z3495,Z3495⟩⟩,⟨⟨Z679,(R (R Z5356 u48 48) u112 112),Z679,Z679⟩,⟨Z1760,(R (R Z5849 u48 48) u112 112),Z1760,Z1760⟩,⟨Z2613,(R Z7043 u28 28),Z2613,Z2613⟩,⟨Z4084,(R (R Z7510 u82 82) u116 116),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4528 u48 48) u112 112),Z7657,(R u65 Z63 65)⟩,⟨Z1023,Z5585,Z1023,Z1023⟩,⟨Z1937,(R Z6783 u28 28),Z1937,Z1937⟩,⟨Z2872,Z7185,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z327 71),Z4940,Z7772,(R u71 Z327 71)⟩,⟨(R u84 Z1215 84),(R Z5678 u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2117 121),Z6864,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7288 u116 116),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z493,(R Z5236 u96 96),Z493,Z493⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z5781,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z6944 u116 116),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3550,(R Z7442 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z720 7),(R Z5385 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1794,Z5868,Z1794,Z1794⟩,⟨Z2659,Z7061,Z2659,Z2659⟩,⟨(R (R Z4228 u48 48) u112 112),(R Z7535 u82 82),(R (R Z4228 u48 48) u112 112),(R (R Z4228 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R (R Z4594 u48 48) u107 107) u112 112),Z7699,(R u84 Z183 84)⟩,⟨Z1064,(R (R (R Z5610 u48 48) u96 96) u112 112),Z1064,Z1064⟩,⟨(R u7 Z1984 7),(R Z6803 u82 82),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7217 u28 28),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4990 u96 96),(R Z7789 u116 116),(R u7 Z343 7)⟩,⟨(R Z1282 u91 91),Z5699,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u110 Z2173 110),Z6884,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3326,(R Z7322 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u12 Z559 12),(R (R (R Z5278 u48 48) u107 107) u112 112),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u65 Z1701 65),(R Z5804 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2451 u112 112),Z6983,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3666,Z7462,Z3666,Z3666⟩⟩,⟨⟨Z761,Z5409,Z761,Z761⟩,⟨Z1826,Z6726,Z1826,Z1826⟩,⟨Z2683,(R Z7080 u116 116),Z2683,Z2683⟩,⟨(R (R Z4285 u48 48) u112 112),(R Z7563 u82 82),(R (R Z4285 u48 48) u112 112),(R (R Z4285 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4411,Z7604,(R u65 Z19 65)⟩,⟨(R u65 Z853 65),Z5526,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1857,Z6752,Z1857,Z1857⟩,⟨Z2825,Z7139,Z2825,Z2825⟩⟩,⟨⟨Z271,(R (R Z4654 u48 48) u112 112),Z7729,Z271⟩,⟨(R u7 Z1135 7),(R Z5638 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2033,Z6831,Z2033,Z2033⟩,⟨(R u57 Z3020 57),(R Z7251 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5025 u107 107),(R Z7815 u116 116),(R u65 Z421 65)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5736 u48 48) u112 112),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u12 Z2251 12),Z6906,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3443,(R Z7398 u82 82),Z3443,Z3443⟩⟩,⟨⟨Z647,(R (R Z5333 u48 48) u112 112),Z647,Z647⟩,⟨Z1746,Z5831,Z1746,Z1746⟩,⟨Z2560,Z7017,Z2560,Z2560⟩,⟨Z3823,(R Z7484 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z35,Z4484,Z7634,Z35⟩,⟨(R u84 Z950 84),(R (R Z5567 u48 48) u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1905,Z6768,Z1905,Z1905⟩,⟨Z2855,(R Z7161 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z314 7),Z4696,(R Z7754 u28 28),(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),(R Z5663 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2079,Z6851,Z2079,Z2079⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7274,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z472,Z5049,Z7837,Z472⟩,⟨(R u27 Z1560 27),(R (R Z5768 u48 48) u112 112),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6930 u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3501,Z7426,Z3501,Z3501⟩⟩,⟨⟨Z689,Z5362,Z689,Z689⟩,⟨Z1764,Z5853,Z1764,Z1764⟩,⟨Z2621,Z7047,Z2621,Z2621⟩,⟨(R (R Z4095 u48 48) u112 112),(R Z7516 u82 82),(R (R Z4095 u48 48) u112 112),(R (R Z4095 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4548,Z7667,(R u65 Z70 65)⟩,⟨Z1038,(R (R (R Z5591 u48 48) u96 96) u112 112),Z1038,Z1038⟩,⟨Z1951,Z6787,Z1951,Z1951⟩,⟨Z2876,Z7195,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z331 71),Z4949,Z7776,(R u71 Z331 71)⟩,⟨(R u84 Z1227 84),Z5684,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2131 u107 107),Z6868,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3257,(R Z7293 u82 82),Z3257,Z3257⟩⟩,⟨⟨(R u27 Z509 27),(R Z5244 u96 96),(R u27 Z509 27),(R u27 Z509 27)⟩,⟨Z1659,Z5785,Z1659,Z1659⟩,⟨(R (R u110 Z2396 110) u112 112),(R Z6953 u82 82),(R (R u110 Z2396 110) u112 112),(R (R u110 Z2396 110) u112 112)⟩,⟨Z3613,(R Z7446 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z733 71),Z5394,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1814,Z6713,Z1814,Z1814⟩,⟨(R Z2663 u116 116),(R Z7066 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4241,(R Z7539 u82 82),Z4241,Z4241⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4602 u107 107),Z7707,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1073,(R Z5616 u96 96),Z1073,Z1073⟩,⟨(R u7 Z1992 7),Z6809,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),Z7221,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4997,Z7793,(R u71 Z363 71)⟩,⟨Z1317,Z5705,Z1317,Z1317⟩,⟨(R Z2186 u122 122),Z6888,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3353,(R Z7341 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z599,(R (R Z5285 u48 48) u112 112),Z599,Z599⟩,⟨Z1712,(R Z5809 u107 107),Z1712,Z1712⟩,⟨(R u57 Z2509 57),(R Z6990 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3690,(R Z7466 u116 116),Z3690,Z3690⟩⟩,⟨⟨(R u12 Z775 12),Z5415,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1830,Z6732,Z1830,Z1830⟩,⟨(R Z2691 u20 20),(R Z7090 u82 82),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z4292,(R Z7578 u28 28),Z4292,Z4292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4423 u96 96),Z7615,(R u65 Z23 65)⟩,⟨Z869,Z5532,Z869,Z869⟩,⟨(R Z1867 u116 116),Z6756,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2830,Z7146,Z2830,Z2830⟩⟩,⟨⟨Z292,(R (R Z4660 u48 48) u112 112),(R Z7736 u28 28),Z292⟩,⟨(R u7 Z1143 7),(R Z5644 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2053,Z6835,Z2053,Z2053⟩,⟨(R u57 Z3030 57),(R (R Z7255 u28 28) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z428 65),Z5033,Z7822,(R u65 Z428 65)⟩,⟨Z1485,Z5740,Z1485,Z1485⟩,⟨(R u12 Z2258 12),Z6913,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3449,(R Z7406 u82 82),Z3449,Z3449⟩⟩,⟨⟨Z652,(R Z5340 u96 96),Z652,Z652⟩,⟨Z1752,(R (R Z5839 u48 48) u112 112),Z1752,Z1752⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7025 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z3866,(R (R Z7491 u28 28) u82 82),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4488 u48 48) u112 112),(R Z7641 u116 116),(R u1 Z39 1)⟩,⟨(R u84 Z1004 84),Z5574,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1920,Z6772,Z1920,Z1920⟩,⟨Z2859,(R Z7165 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u71 Z318 71),Z4712,(R Z7760 u28 28),(R u71 Z318 71)⟩,⟨Z1191,Z5669,Z1191,Z1191⟩,⟨Z2083,Z6855,Z2083,Z2083⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7278,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z485,Z5056,(R Z7846 u116 116),Z485⟩,⟨Z1595,(R (R Z5772 u48 48) u112 112),Z1595,Z1595⟩,⟨(R u110 Z2323 110),(R Z6936 u28 28),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3519,(R Z7432 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R Z699 u94 94),(R Z5373 u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1773,Z5857,Z1773,Z1773⟩,⟨(R Z2634 u179 179),(R Z7051 u116 116),(R Z2634 u179 179),(R Z2634 u179 179)⟩,⟨Z4104,(R (R Z7524 u28 28) u82 82),Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4562 u48 48) u112 112),(R Z7676 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1047,(R Z5596 u96 96),Z1047,Z1047⟩,⟨Z1957,(R Z6791 u116 116),Z1957,Z1957⟩,⟨Z2885,Z7199,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z335 7),Z4971,(R Z7780 u116 116),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),(R (R Z5690 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6872 u116 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7299,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5249 u107 107),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u1 Z1672 1),(R (R (R Z5789 u48 48) u107 107) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2425 u48 48),Z6962,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3641,(R Z7450 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5399 u48 48) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1818,(R Z6717 u82 82),Z1818,Z1818⟩,⟨Z2668,(R Z7072 u28 28),Z2668,Z2668⟩,⟨Z4248,(R Z7547 u82 82),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4623 u48 48) u112 112),Z7714,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R (R Z5622 u96 96) u107 107),Z1077,Z1077⟩,⟨(R u7 Z1997 7),Z6813,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),Z7227,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z5005 u48 48) u112 112),Z7798,(R u71 Z367 71)⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R Z5710 u48 48) u112 112),(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,⟨Z2198,Z6892,Z2198,Z2198⟩,⟨Z3373,(R Z7357 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z621,(R (R Z5295 u48 48) u112 112),Z621,Z621⟩,⟨Z1724,(R Z5815 u107 107),Z1724,Z1724⟩,⟨(R u57 Z2524 57),(R Z6998 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3752,Z7471,Z3752,Z3752⟩⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R (R Z5512 u96 96) u107 107),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨Z1834,Z6739,Z1834,Z1834⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7102,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4303,(R Z7590 u28 28),Z4303,Z4303⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4384,(R (R Z7595 u28 28) u116 116),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R Z5519 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1845,Z6744,Z1845,Z1845⟩,⟨Z2761,Z7122,Z2761,Z2761⟩⟩,⟨⟨Z261,Z4640,(R Z7721 u116 116),Z261⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R Z5630 u96 96),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R u71 Z2016 71),Z6820,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),Z7242,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,Z5016,(R Z7806 u116 116),Z387⟩,⟨(R (R (R u27 Z1364 27) u28 28) u155 155),(R Z5723 u107 107),(R (R (R u27 Z1364 27) u28 28) u155 155),(R (R (R u27 Z1364 27) u28 28) u155 155)⟩,⟨(R Z2212 u171 171),Z6897,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3382,Z7372,Z3382,Z3382⟩⟩,⟨⟨Z632,Z5301,Z632,Z632⟩,⟨Z1735,(R (R Z5820 u48 48) u112 112),Z1735,Z1735⟩,⟨(R u121 Z2542 121),Z7005,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3793,Z7476,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4448 u96 96),(R Z7621 u116 116),(R u65 Z28 65)⟩,⟨(R Z885 u20 20),Z5548,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1879,Z6761,Z1879,Z1879⟩,⟨Z2848,Z7153,Z2848,Z2848⟩⟩,⟨⟨Z298,(R (R Z4666 u48 48) u112 112),(R Z7741 u28 28),Z298⟩,⟨(R u71 Z1158 71),(R Z5651 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2062,(R Z6843 u28 28),Z2062,Z2062⟩,⟨(R u121 Z3045 121),(R Z7263 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z446,(R (R Z5040 u48 48) u112 112),(R Z7828 u116 116),Z446⟩,⟨(R (R Z1497 u94 94) u125 125),Z5750,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z6922 u28 28),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3488,Z7415,Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5350 u96 96),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1757,(R (R Z5845 u48 48) u112 112),Z1757,Z1757⟩,⟨(R (R (R Z2610 u82 82) u116 116) u122 122),Z7038,(R (R (R Z2610 u82 82) u116 116) u122 122),(R (R (R Z2610 u82 82) u116 116) u122 122)⟩,⟨(R Z4072 u96 96),(R Z7505 u82 82),(R Z4072 u96 96),(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4520 u107 107),Z7653,(R u1 Z44 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),Z5580,(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨Z1925,Z6780,Z1925,Z1925⟩,⟨Z2865,Z7173,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4930 u48 48) u112 112),Z7769,(R u71 Z324 71)⟩,⟨(R Z1207 u20 20),(R Z5675 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2100 57),Z6860,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3231,Z7284,Z3231,Z3231⟩⟩,⟨⟨(R Z490 u76 76),Z5233,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5777,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R Z2347 u125 125),Z6941,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3545,Z7439,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z714 7),Z5380,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1790,Z5864,Z1790,Z1790⟩,⟨Z2656,(R Z7058 u28 28),Z2656,Z2656⟩,⟨(R Z4204 u96 96),(R Z7532 u82 82),(R Z4204 u96 96),(R Z4204 u96 96)⟩⟩⟩,⟨⟨⟨Z141,Z4572,(R Z7693 u28 28),Z141⟩,⟨Z1056,(R Z5606 u96 96),Z1056,Z1056⟩,⟨(R Z1973 u118 118),(R Z6799 u82 82),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7209 u82 82),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4982 u96 96) u107 107),(R Z7785 u116 116),(R u7 Z340 7)⟩,⟨(R u121 Z1271 121),Z5696,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2166,Z6878,Z2166,Z2166⟩,⟨Z3321,(R Z7305 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u12 Z553 12),(R Z5268 u107 107),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u65 Z1695 65),(R (R (R Z5799 u48 48) u107 107) u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2448 u107 107) u112 112),Z6978,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3651,Z7458,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z751 71),Z5405,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1823,Z6723,Z1823,Z1823⟩,⟨Z2677,Z7077,Z2677,Z2677⟩,⟨Z4272,(R (R Z7559 u82 82) u116 116),Z4272,Z4272⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4404,Z7601,(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R Z5523 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1851,Z6749,Z1851,Z1851⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7131 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z268,(R (R Z4651 u48 48) u112 112),(R Z7725 u116 116),Z268⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z5635 u48 48) u96 96) u112 112),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R u71 Z2022 71),Z6826,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7248 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z405 1),(R Z5021 u107 107),Z7812,(R u1 Z405 1)⟩,⟨Z1447,(R (R Z5732 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2245,Z6902,Z2245,Z2245⟩,⟨Z3388,(R Z7386 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z641,Z5311,Z641,Z641⟩,⟨Z1740,Z5826,Z1740,Z1740⟩,⟨(R u121 Z2550 121),Z7010,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3800,(R Z7481 u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4464 u96 96),(R Z7628 u116 116),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R Z5556 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1897,(R Z6765 u82 82),Z1897,Z1897⟩,⟨Z2852,Z7158,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z309 7),Z4676,(R Z7749 u28 28),(R u7 Z309 7)⟩,⟨(R u71 Z1167 71),Z5659,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2075,(R Z6847 u28 28),Z2075,Z2075⟩,⟨Z3071,(R Z7270 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z456 12),Z5045,Z7833,(R u12 Z456 12)⟩,⟨(R u27 Z1554 27),(R Z5759 u107 107),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2295,Z6926,Z2295,Z2295⟩,⟨Z3496,Z7420,Z3496,Z3496⟩⟩,⟨⟨Z680,Z5357,Z680,Z680⟩,⟨Z1761,(R (R Z5850 u48 48) u112 112),Z1761,Z1761⟩,⟨Z2617,Z7044,Z2617,Z2617⟩,⟨(R Z4088 u107 107),(R (R Z7512 u28 28) u82 82),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4532,(R Z7658 u116 116),(R u65 Z65 65)⟩,⟨Z1025,Z5586,Z1025,Z1025⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6784,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2873,(R Z7192 u28 28),Z2873,Z2873⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4945 u48 48) u112 112),Z7773,(R u71 Z328 71)⟩,⟨(R u84 Z1220 84),(R Z5679 u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2119 121),Z6865,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3254,Z7289,Z3254,Z3254⟩⟩,⟨⟨(R u27 (R u12 Z496 12) 27),(R (R (R Z5240 u48 48) u96 96) u112 112),(R u27 (R u12 Z496 12) 27),(R u27 (R u12 Z496 12) 27)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5782,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 (R u110 Z2391 110) 126),(R (R Z6949 u28 28) u82 82),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3551,Z7443,Z3551,Z3551⟩⟩,⟨⟨(R u7 Z722 7),(R Z5387 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1797,Z5869,Z1797,Z1797⟩,⟨(R Z2660 u116 116),Z7062,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4232,(R Z7536 u82 82),Z4232,Z4232⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R (R Z4595 u48 48) u107 107) u112 112),Z7701,(R u84 Z186 84)⟩,⟨Z1067,(R Z5611 u96 96),Z1067,Z1067⟩,⟨(R u7 Z1986 7),Z6806,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7218,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4993 u107 107),Z7790,(R u7 Z344 7)⟩,⟨Z1288,Z5700,Z1288,Z1288⟩,⟨(R u110 Z2175 110),Z6885,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3327,Z7323,Z3327,Z3327⟩⟩,⟨⟨(R u12 Z561 12),(R Z5279 u107 107),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u65 Z1703 65),(R Z5805 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2452 u107 107) u112 112),Z6985,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3668,Z7463,Z3668,Z3668⟩⟩,⟨⟨(R u12 Z764 12),Z5410,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1827,Z6727,Z1827,Z1827⟩,⟨(R Z2688 u20 20),(R Z7083 u82 82),(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨(R (R Z4286 u48 48) u112 112),(R Z7568 u28 28),(R (R Z4286 u48 48) u112 112),(R (R Z4286 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4412,Z7606,(R u65 Z20 65)⟩,⟨(R u65 Z854 65),Z5529,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1859,Z6753,Z1859,Z1859⟩,⟨Z2826,Z7140,Z2826,Z2826⟩⟩,⟨⟨Z285,(R (R Z4655 u48 48) u112 112),(R Z7730 u116 116),Z285⟩,⟨(R u7 Z1137 7),(R Z5640 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2036,Z6832,Z2036,Z2036⟩,⟨(R u57 Z3021 57),(R Z7252 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5026 u107 107),Z7818,(R u65 Z422 65)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5737 u48 48) u112 112),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u12 Z2252 12),Z6909,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3445,(R Z7403 u82 82),Z3445,Z3445⟩⟩,⟨⟨Z649,Z5337,Z649,Z649⟩,⟨Z1749,Z5835,Z1749,Z1749⟩,⟨Z2563,Z7019,Z2563,Z2563⟩,⟨Z3824,(R Z7486 u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4485 u48 48) u112 112),Z7636,(R u1 Z36 1)⟩,⟨(R Z969 u91 91),(R (R Z5570 u48 48) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1909,(R Z6769 u28 28),Z1909,Z1909⟩,⟨Z2856,Z7162,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z315 7),Z4700,(R Z7755 u28 28),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),(R (R Z5665 u48 48) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2080 u112 112),Z6852,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7275,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z473,Z5052,(R Z7842 u116 116),Z473⟩,⟨(R u27 Z1566 27),(R (R Z5769 u48 48) u112 112),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6932 u82 82),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3505,Z7427,Z3505,Z3505⟩⟩,⟨⟨(R u110 Z691 110),(R Z5364 u107 107),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1765,Z5854,Z1765,Z1765⟩,⟨Z2622,Z7048,Z2622,Z2622⟩,⟨(R (R Z4096 u48 48) u112 112),(R Z7518 u82 82),(R (R Z4096 u48 48) u112 112),(R (R Z4096 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4554 u107 107),Z7673,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1041,(R Z5592 u96 96),Z1041,Z1041⟩,⟨(R u110 Z1952 110),Z6788,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2877,Z7196,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z332 71),(R Z4966 u96 96),Z7777,(R u71 Z332 71)⟩,⟨(R Z1232 u96 96),(R (R Z5687 u48 48) u112 112),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2136,Z6869,Z2136,Z2136⟩,⟨(R (R Z3258 u125 125) u128 128),Z7295,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5245 u96 96),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u1 Z1663 1),Z5786,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2401,(R Z6955 u82 82),Z2401,Z2401⟩,⟨Z3632,(R Z7447 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z736 71),Z5395,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1815 u107 107),Z6714,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2664 u116 116),(R Z7068 u82 82),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4243,(R Z7541 u82 82),Z4243,Z4243⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4604 u107 107),(R Z7710 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1074,(R (R Z5617 u96 96) u107 107),Z1074,Z1074⟩,⟨(R u7 Z1993 7),Z6810,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),Z7223,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4999,(R Z7794 u116 116),(R u71 Z364 71)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),Z5706,(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨Z2194,Z6889,Z2194,Z2194⟩,⟨Z3357,Z7344,Z3357,Z3357⟩⟩,⟨⟨Z609,Z5290,Z609,Z609⟩,⟨Z1713,(R Z5810 u107 107),Z1713,Z1713⟩,⟨(R u57 Z2512 57),(R Z6992 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3691,Z7468,Z3691,Z3691⟩⟩,⟨⟨(R Z782 u48 48),Z5416,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1831,Z6733,Z1831,Z1831⟩,⟨(R Z2692 u20 20),(R (R Z7093 u82 82) u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z4296,Z7582,Z4296,Z4296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4428 u96 96),(R Z7616 u116 116),(R u65 Z24 65)⟩,⟨Z873,(R Z5533 u107 107),Z873,Z873⟩,⟨(R Z1868 u116 116),Z6757,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2831,Z7147,Z2831,Z2831⟩⟩,⟨⟨Z294,(R (R Z4661 u48 48) u112 112),(R Z7737 u28 28),Z294⟩,⟨(R u7 Z1145 7),(R Z5645 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2055 u48 48),(R Z6839 u28 28),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 (R u27 Z3031 27) 57),Z7258,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5036 u48 48) u112 112),Z7823,(R u65 Z430 65)⟩,⟨Z1487,Z5741,Z1487,Z1487⟩,⟨(R u12 Z2262 12),Z6914,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3469,(R Z7407 u82 82),Z3469,Z3469⟩⟩,⟨⟨Z653,(R (R (R Z5345 u48 48) u96 96) u112 112),Z653,Z653⟩,⟨Z1753,(R (R Z5840 u48 48) u112 112),Z1753,Z1753⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7029 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z3868,(R Z7492 u82 82),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4491,(R Z7646 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z1013 84),Z5575,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1921,Z6773,Z1921,Z1921⟩,⟨Z2860,Z7166,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z319 71),Z4716,(R (R Z7761 u28 28) u116 116),(R u71 Z319 71)⟩,⟨Z1197,Z5670,Z1197,Z1197⟩,⟨(R u57 Z2086 57),Z6856,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7279,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z486,Z5196,(R Z7849 u116 116),Z486⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5773 u48 48) u112 112),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u110 Z2330 110),Z6937,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3521,Z7435,Z3521,Z3521⟩⟩,⟨⟨Z705,(R (R Z5375 u48 48) u112 112),Z705,Z705⟩,⟨Z1777,Z5858,Z1777,Z1777⟩,⟨(R Z2635 u179 179),Z7053,(R Z2635 u179 179),(R Z2635 u179 179)⟩,⟨Z4108,(R (R Z7525 u28 28) u82 82),Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4563 u48 48) u112 112),Z7677,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1049,(R Z5597 u96 96),Z1049,Z1049⟩,⟨(R u110 Z1961 110),(R Z6793 u82 82),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2888,(R Z7200 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4972 u48 48) u112 112),Z7781,(R u7 Z336 7)⟩,⟨(R u57 Z1245 57),(R (R Z5691 u48 48) u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6873,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R Z3263 u125 125),Z7300,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z5251 u48 48) u112 112),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u1 Z1677 1),(R Z5794 u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2426 u48 48),Z6965,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3642,(R (R Z7451 u28 28) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5400 u48 48) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1819,Z6718,Z1819,Z1819⟩,⟨Z2669,Z7073,Z2669,Z2669⟩,⟨(R Z4264 u96 96),(R Z7549 u82 82),(R Z4264 u96 96),(R Z4264 u96 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4624 u48 48) u112 112),Z7715,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R (R Z5623 u96 96) u107 107),Z1079,Z1079⟩,⟨(R u71 Z2007 71),Z6815,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),Z7231,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z368 71),Z5010,Z7799,(R u71 Z368 71)⟩,⟨(R u27 Z1352 27),Z5715,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2200,Z6893,Z2200,Z2200⟩,⟨Z3375,(R Z7359 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z623,(R (R Z5296 u48 48) u112 112),Z623,Z623⟩,⟨Z1726,(R Z5816 u107 107),Z1726,Z1726⟩,⟨(R u57 Z2525 57),(R Z7000 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3753,(R Z7472 u116 116),Z3753,Z3753⟩⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R (R (R Z5514 u48 48) u96 96) u112 112),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1835,Z6740,Z1835,Z1835⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7107,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4304,(R Z7591 u28 28),Z4304,Z4304⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36982 ok36982)
