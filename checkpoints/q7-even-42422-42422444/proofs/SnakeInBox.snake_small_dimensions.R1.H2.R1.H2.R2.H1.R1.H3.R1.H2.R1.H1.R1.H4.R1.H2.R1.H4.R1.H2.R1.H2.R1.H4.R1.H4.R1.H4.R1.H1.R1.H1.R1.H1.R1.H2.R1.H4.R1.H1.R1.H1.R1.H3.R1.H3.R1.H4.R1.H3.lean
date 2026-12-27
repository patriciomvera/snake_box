import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s16475 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 8486484168583169130568) (lf 548871) (lf 548871)) (node (lf 11879694480) (lf 130856782774366) (lf 11879694480) (lf 11879694480)) (lf 1585320401457348696) (lf 1026904284635267083)) (node (node (lf 918813498284261508) (lf 123153758896224) (lf 918813498284261508) (lf 918813498284261508)) (lf 15235342531) (lf 69826438324271) (lf 126453166358630)) (node (node (lf 18143619768329) (lf 81373255860236) (lf 18143619768329) (lf 18143619768329)) (lf 1695947) (lf 3326221) (lf 136347495432236)) (node (node (lf 1351717) (lf 7305658340891777351716) (lf 1351717) (lf 1351717)) (lf 1777753) (lf 3424597) (lf 918834387998048310))) (node (node (node (lf 7158066364012550996100) (lf 9150539935839179931724) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 105015777091751) (lf 15504007363) (lf 125351036813323)) (node (node (lf 1695919) (lf 8190984947447971807240) (lf 1695919) (lf 1695919)) (lf 125908377247941) (lf 1859795) (lf 7527091320773662916632)) (node (node (lf 7969822190145161576596) (lf 7453340366678639755276) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 6107603027) (lf 3244315) (lf 1117004865827602476)) (node (node (lf 127005875364007) (lf 999900283486847014) (lf 127005875364007) (lf 127005875364007)) (lf 16711950553) (lf 3457381) (lf 1026920779055136822))) (node (node (node (lf 13221666949) (lf 112158642618444) (lf 13221666949) (lf 13221666949)) (lf 16644513944) (lf 13208400242012121219142) (lf 116557561364544)) (node (node (lf 1812127763) (lf 7453205256490795139080) (lf 1812127763) (lf 1812127763)) (lf 48933166964805) (lf 2023607) (lf 8486403077401597247512)) (node (node (lf 2080595991) (lf 122055723565076) (lf 2080595991) (lf 2080595991)) (lf 51133264076821) (lf 3522869) (lf 1035951066443415596)) (node (node (lf 11476942986) (lf 104465416306736) (lf 11476942986) (lf 11476942986)) (lf 52232909905995) (lf 3408249) (lf 112157300195392))) (node (node (node (lf 900799099506311300) (lf 1117009263874359380) (lf 900799099506311300) (lf 900799099506311300)) (lf 105015575691422) (lf 61030076801099) (lf 109959619084299)) (node (node (lf 1237015) (lf 96766150443016) (lf 1237015) (lf 1237015)) (lf 120410282221763) (lf 1720444884563509310) (lf 900819985864507436)) (node (node (lf 53330676293649) (lf 972878684917268506) (lf 53330676293649) (lf 53330676293649)) (lf 14564352151) (lf 3522881) (lf 1008906378532094006)) (node (node (lf 4228243495) (lf 107764890763326) (lf 4228243495) (lf 4228243495)) (lf 6510321741) (lf 3383707) (lf 123153758814272)))) (node (node (node (node (lf 1106053) (lf 1008916274808094792) (lf 1106053) (lf 1106053)) (lf 2523156) (lf 15101321433) (lf 1116976279532273688)) (node (node (lf 1187975) (lf 125352782151780) (lf 1187975) (lf 1187975)) (lf 46734412161093) (lf 13503584176538181550126) (lf 819738698689380376)) (node (node (lf 119307280507029) (lf 6272586616372495335436) (lf 119307280507029) (lf 119307280507029)) (lf 13893198023) (lf 3260687) (lf 981894675969933356)) (node (node (lf 827429) (lf 7305703376888051138596) (lf 827429) (lf 827429)) (lf 66526426865737) (lf 3391835) (lf 8486457137089800208438))) (node (node (node (lf 1409392645) (lf 981896876067078220) (lf 1409392645) (lf 1409392645)) (lf 105015642742935) (lf 1603340847750594596) (lf 136347495268363)) (node (node (lf 3288473613) (lf 5682272789415183171592) (lf 3288473613) (lf 3288473613)) (lf 7822338331541218279556) (lf 2023543) (lf 8412535036313332006936)) (node (node (lf 14698111123) (lf 7231799298206673846292) (lf 14698111123) (lf 14698111123)) (lf 1745107) (lf 3244321) (lf 1026937269984591916)) (node (node (lf 1035927981531652230) (lf 108862791794726) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 16711884953) (lf 3391851) (lf 1116992771602710582))) (node (node (node (lf 188423) (lf 9150566961834990714964) (lf 188423) (lf 188423)) (lf 172627486654490) (lf 135805726941351) (lf 125353386082368)) (node (node (lf 14161240211) (lf 6494001586253917896712) (lf 14161240211) (lf 14161240211)) (lf 13490512069) (lf 206716307161176) (lf 8412670144302153367576)) (node (node (lf 6375596055) (lf 90170020102166) (lf 6375596055) (lf 6375596055)) (lf 12544182333624451366932) (lf 3522871) (lf 1035953265466703916)) (node (node (lf 24741897609229) (lf 122057602613296) (lf 24741897609229) (lf 24741897609229)) (lf 12765570287955624935450) (lf 3506553) (lf 1026937269984591936))) (node (node (node (lf 106507) (lf 1008926171754922074) (lf 106507) (lf 106507)) (lf 175926222913568) (lf 13355938164705535279146) (lf 1026943867054456843)) (node (node (lf 10256632915856606773254) (lf 104462731952136) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1679437) (lf 3219847) (lf 1026920777309929516)) (node (node (lf 1008894837821472912) (lf 91270202834976) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 16577667271) (lf 3260743) (lf 1116992771199598646)) (node (node (lf 11879702695) (lf 8191246189211708604484) (lf 11879702695) (lf 11879702695)) (lf 69825498701903) (lf 3539327) (lf 125352782102592)))) (node (node (node (node (lf 1204359) (lf 1035937872572366920) (lf 1204359) (lf 1204359)) (lf 34638307581975) (lf 1859683) (lf 109955994976263)) (node (node (lf 1302667) (lf 1117019159881777254) (lf 1302667) (lf 1302667)) (lf 125907571876035) (lf 1949872) (lf 981868287690637336)) (node (node (lf 101715094462601) (lf 91268860657676) (lf 101715094462601) (lf 101715094462601)) (lf 1695945) (lf 3227925) (lf 109958276907052)) (node (node (lf 15302172834) (lf 12349374500) (lf 15302172834) (lf 15302172834)) (lf 53332287234073) (lf 3342687) (lf 8412697182392592056374))) (node (node (node (lf 4630814725) (lf 1008918473831350348) (lf 4630814725) (lf 4630814725)) (lf 9076626847213796245654) (lf 125909316706469) (lf 900819990360948790)) (node (node (lf 1187981) (lf 7231799291609604079624) (lf 1187981) (lf 1187981)) (lf 56629748359235) (lf 8523800679) (lf 954846689523925016)) (node (node (lf 1269901) (lf 91269397528596) (lf 1269901) (lf 1269901)) (lf 1728659) (lf 3522857) (lf 116556688949292)) (node (node (lf 3288637449) (lf 130853024677926) (lf 3288637449) (lf 3288637449)) (lf 119311307448473) (lf 3309935) (lf 1026930672914726976))) (node (node (node (lf 1237127) (lf 9150593983432754987092) (lf 1237127) (lf 1237127)) (lf 4362592303) (lf 1071983720075411622) (lf 136348770959424)) (node (node (lf 5704425477) (lf 7453232278088559411208) (lf 5704425477) (lf 5704425477)) (lf 13490495625) (lf 16712122552) (lf 1008889886529028120)) (node (node (lf 12819095707) (lf 12349259798) (lf 12819095707) (lf 12819095707)) (lf 119311307415701) (lf 3473723) (lf 1117019159478976556)) (node (node (lf 11068532859376786292772) (lf 13154844740) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 122060489244874) (lf 3375485) (lf 116556688949312))) (node (node (node (lf 1155211) (lf 119855224012890) (lf 1155211) (lf 1155211)) (lf 5033746499) (lf 7315742797) (lf 123154363039840)) (node (node (lf 12282175639) (lf 107761266884616) (lf 12282175639) (lf 12282175639)) (lf 13758931085) (lf 3285391) (lf 109955995140140)) (node (node (lf 11476967587) (lf 8191237162221244547104) (lf 11476967587) (lf 11476967587)) (lf 14161600663) (lf 3195211) (lf 900819988146356278)) (node (node (lf 16040452267) (lf 130855037943876) (lf 16040452267) (lf 16040452267)) (lf 15101321375) (lf 83565836697611) (lf 136347898544192)))) (node (node (node (node (lf 1335435) (lf 8043735291414593568844) (lf 1335435) (lf 1335435)) (lf 1396180759362191382) (lf 6913024035) (lf 123151745122315)) (node (node (lf 1433735) (lf 6272523563778688778248) (lf 1433735) (lf 1433735)) (lf 117111747322053) (lf 203417570787410) (lf 1116976278525018136)) (node (node (lf 119309428007061) (lf 96766418878476) (lf 119309428007061) (lf 119309428007061)) (lf 1843401) (lf 3227927) (lf 981896874993221676)) (node (node (lf 3691372583) (lf 93469628776486) (lf 3691372583) (lf 3691372583)) (lf 14564368585) (lf 3514795) (lf 1008906379203444790))) (node (node (node (lf 13221568645) (lf 1026932873683042380) (lf 13221568645) (lf 13221568645)) (lf 12416630936) (lf 15369535652) (lf 1116992772475125814)) (node (node (lf 1450129) (lf 7305604282303086018568) (lf 1450129) (lf 1450129)) (lf 15503794375) (lf 2040055) (lf 1116976278525181976)) (node (node (lf 2214846491) (lf 107762072190996) (lf 2214846491) (lf 2214846491)) (lf 51132995625029) (lf 3391797) (lf 119853881704492)) (node (node (lf 58827026554915) (lf 12349423658) (lf 58827026554915) (lf 58827026554915)) (lf 9150593986187708924056) (lf 3391859) (lf 954875276826345536))) (node (node (node (lf 4899086345) (lf 9150611997831264501844) (lf 4899086345) (lf 4899086345)) (lf 105015575691422) (lf 61030211084363) (lf 1035937874518523976)) (node (node (lf 14295441557) (lf 93467615510536) (lf 14295441557) (lf 14295441557)) (lf 1663051) (lf 25502253148) (lf 9150620972045170425880)) (node (node (lf 1318945) (lf 118757322850326) (lf 1318945) (lf 1318945)) (lf 117112082825364) (lf 3375425) (lf 136347898544172)) (node (node (lf 4228259887) (lf 13557497930) (lf 4228259887) (lf 4228259887)) (lf 6510321755) (lf 3473789) (lf 119855223881792))) (node (node (node (lf 1155085) (lf 1026943868799320160) (lf 1155085) (lf 1155085)) (lf 14161584323) (lf 7315497005) (lf 125352782102539)) (node (node (lf 1253401) (lf 111059801817096) (lf 1253401) (lf 1253401)) (lf 7449731147) (lf 3178765) (lf 123151745286188)) (node (node (lf 15235080355) (lf 118757993938976) (lf 15235080355) (lf 15235080355)) (lf 1108007568621060246) (lf 3457357) (lf 8043699250522946633782)) (node (node (lf 1450033) (lf 130855172161606) (lf 1450033) (lf 1450033)) (lf 53332690051161) (lf 954846692946640920) (lf 8043735289215570313288))))) (node (node (node (node (node (lf 155659) (lf 981894677043822664) (lf 155659) (lf 155659)) (lf 12282388643) (lf 12986944728738600517664) (lf 1035911486239457304)) (node (node (lf 647185) (lf 1117015861346893920) (lf 647185) (lf 647185)) (lf 15235375299) (lf 69826438291535) (lf 136348770959466)) (node (node (lf 48930482233367) (lf 6272568601973985820684) (lf 48930482233367) (lf 48930482233367)) (lf 1695943) (lf 3162383) (lf 8456241196)) (node (node (lf 6778298403) (lf 91270471270436) (lf 6778298403) (lf 6778298403)) (lf 53332287332425) (lf 3490133) (lf 8043735279319965663286))) (node (node (node (lf 1089541) (lf 954875279644983372) (lf 1089541) (lf 1089541)) (lf 105015777091735) (lf 15504007331) (lf 126450682658827)) (node (node (lf 7600842271574581133446) (lf 76974940848136) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 117111747289221) (lf 1859763) (lf 7822239225953552613400)) (node (node (lf 1269787) (lf 108861046964236) (lf 1269787) (lf 1269787)) (lf 5704933443) (lf 3277083) (lf 112158642372652)) (node (node (lf 819750800901554310) (lf 12349390886) (lf 819750800901554310) (lf 819750800901554310)) (lf 15101272217) (lf 3539301) (lf 1035927976967716918))) (node (node (node (lf 13221798021) (lf 1117004866230616140) (lf 13221798021) (lf 13221798021)) (lf 4228210715) (lf 13208400242012121219110) (lf 119852807749643)) (node (node (lf 5570256915) (lf 87970057289736) (lf 5570256915) (lf 5570256915)) (lf 40136939708425) (lf 2039929) (lf 900803495471939608)) (node (node (lf 4228112411) (lf 130851816718356) (lf 4228112411) (lf 4228112411)) (lf 48933972254741) (lf 3359031) (lf 123152416636972)) (node (node (lf 26941055131685) (lf 107763951239216) (lf 26941055131685) (lf 26941055131685)) (lf 52232909840411) (lf 3424633) (lf 1117004865827602496))) (node (node (node (lf 900803497552822404) (lf 116556689129556) (lf 900803497552822404) (lf 900803497552822404)) (lf 35738356162593) (lf 61030076604459) (lf 1008922873824018516)) (node (node (lf 84022336846697872777953286) (lf 891813890416492552) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8043708269824413548682) (lf 1720444884026638398) (lf 918834384642424876)) (node (node (lf 10625612834976808763408) (lf 999900282681540634) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 14967054535) (lf 3547567) (lf 1026920777310011446)) (node (node (lf 7449468967) (lf 108864402407486) (lf 7449468967) (lf 7449468967)) (lf 6241820749) (lf 3408255) (lf 1035953265466703936)))) (node (node (node (node (lf 1204357) (lf 1008916276150272072) (lf 1204357) (lf 1204357)) (lf 20669825044) (lf 15101321377) (lf 83571944439832)) (node (node (lf 1302673) (lf 1117018060370149476) (lf 1302673) (lf 1302673)) (lf 55530505183301) (lf 16040911023) (lf 83567179038744)) (node (node (lf 88520954929289) (lf 7453178237092054122508) (lf 88520954929289) (lf 88520954929289)) (lf 14966972619) (lf 3293455) (lf 1008916274136809516)) (node (node (lf 6778363941) (lf 96768029491236) (lf 6778363941) (lf 6778363941)) (lf 48933972287513) (lf 3490139) (lf 954863183674900534))) (node (node (node (lf 4630618117) (lf 9150566957436944203852) (lf 4630618117) (lf 4630618117)) (lf 7010591510958326464662) (lf 1603336999258325028) (lf 136348770959404)) (node (node (lf 2214731785) (lf 5903633718300100444168) (lf 2214731785) (lf 2214731785)) (lf 8412634141899923931268) (lf 8523817079) (lf 819738702179123224)) (node (node (lf 981871590588432522) (lf 82473304375316) (lf 981871590588432522) (lf 981871590588432522)) (lf 14698586323) (lf 3277089) (lf 1035944469373550636)) (node (node (lf 3288653861) (lf 111061815083046) (lf 3288653861) (lf 3288653861)) (lf 123709622493385) (lf 3441003) (lf 954873077803057216))) (node (node (node (lf 319495) (lf 981901275455766612) (lf 319495) (lf 319495)) (lf 21072527386) (lf 135805189808295) (lf 125353654517824)) (node (node (lf 7748434236364146507923) (lf 828753600028393480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 110514274869385) (lf 25233924184) (lf 8486457120597125791768)) (node (node (lf 6375858207) (lf 91269531746326) (lf 6375858207) (lf 6375858207)) (lf 12544200349672429617172) (lf 3359035) (lf 125351439925292)) (node (node (lf 59926403964941) (lf 972881985465417790) (lf 59926403964941) (lf 59926403964941)) (lf 12765561280206010400794) (lf 3539321) (lf 1035944469373550656))) (node (node (node (lf 221195) (lf 9150621008329054142554) (lf 221195) (lf 221195)) (lf 4765294659) (lf 13355929156955920744490) (lf 1035951068658057312)) (node (node (lf 100615582834835) (lf 7305793433487435923464) (lf 100615582834835) (lf 100615582834835)) (lf 12249124504285601153092) (lf 3227907) (lf 100062672109612)) (node (node (lf 2886000675) (lf 96767761055776) (lf 2886000675) (lf 2886000675)) (lf 14564253847) (lf 3342663) (lf 7822320307239519846454)) (node (node (lf 12819243183) (lf 111063828348996) (lf 12819243183) (lf 12819243183)) (lf 69825498701855) (lf 83571943604235) (lf 1117019159478976576)))) (node (node (node (node (lf 1335431) (lf 1035937873914544200) (lf 1335431) (lf 1335431)) (lf 1396149973036613654) (lf 6913040483) (lf 109960223064108)) (node (node (lf 1433739) (lf 136347898544234) (lf 1433739) (lf 1433739)) (lf 117111747289283) (lf 974947) (lf 1026904284635430936)) (node (node (lf 119309428007063) (lf 828755799320117260) (lf 119309428007063) (lf 119309428007063)) (lf 1679561) (lf 3277077) (lf 1117002666804314156)) (node (node (lf 125355399856260) (lf 108862657576996) (lf 125355399856260) (lf 125355399856260)) (lf 66526963769369) (lf 3408225) (lf 981884781439172662))) (node (node (node (lf 9463472261) (lf 9150593979034708475980) (lf 9463472261) (lf 9463472261)) (lf 9076653869361651826838) (lf 15369781444) (lf 954863185889493046)) (node (node (lf 11879456905) (lf 7305586267904576503816) (lf 11879456905) (lf 11879456905)) (lf 56630151028807) (lf 8523800631) (lf 1026904284635594776)) (node (node (lf 1319053) (lf 93468420816916) (lf 1319053) (lf 1319053)) (lf 14698569923) (lf 3440941) (lf 1008926169741606956)) (node (node (lf 162730271342600) (lf 96768432144426) (lf 162730271342600) (lf 162730271342600)) (lf 136903762026649) (lf 3342703) (lf 1035937872303685696))) (node (node (node (lf 1368199) (lf 1008922873220038740) (lf 1368199) (lf 1368199)) (lf 8523358271) (lf 1108012517094375590) (lf 8456241163)) (node (node (lf 10182981044251920580612) (lf 91268592222216) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 119310502109321) (lf 136905708208312) (lf 1008889887871205400)) (node (node (lf 14966579355) (lf 8191237156723686408214) (lf 14966579355) (lf 14966579355)) (lf 118761551708356) (lf 3506491) (lf 126452293746732)) (node (node (lf 11068532857727317475340) (lf 999907981276201030) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 122060489244826) (lf 3391869) (lf 1008926169741606976))) (node (node (node (lf 1269899) (lf 1117012562812010586) (lf 1269899) (lf 1269899)) (lf 5570617411) (lf 7315742765) (lf 123153758814219)) (node (node (lf 12282159251) (lf 7453376393276635529224) (lf 12282159251) (lf 12282159251)) (lf 112713499443340) (lf 3449251) (lf 112155286831148)) (node (node (lf 12013838499) (lf 107762877497376) (lf 12013838499) (lf 12013838499)) (lf 14966907031) (lf 3260747) (lf 9150485880549023481910)) (node (node (lf 12819226791) (lf 8191327255104513048646) (lf 12819226791) (lf 12819226791)) (lf 14967070879) (lf 819738704125280280) (lf 8412634141893413404744)))) (node (node (node (node (lf 1335443) (lf 8265096220299510841420) (lf 1335443) (lf 1335443)) (lf 105015777091763) (lf 15504023779) (lf 123154631229484)) (node (node (lf 1695879) (lf 6493884492663606050824) (lf 1695879) (lf 1695879)) (lf 125907840344261) (lf 2023651) (lf 83571339788312)) (node (node (lf 119309428072601) (lf 909828289194442764) (lf 119309428072601) (lf 119309428072601)) (lf 1646737) (lf 3277079) (lf 1008918473160097836)) (node (node (lf 6912663591) (lf 828759099599880230) (lf 6912663591) (lf 6912663591)) (lf 16711885013) (lf 3539297) (lf 9150593966940080570422))) (node (node (node (lf 11074117765) (lf 9150621000632472748108) (lf 11074117765) (lf 11074117765)) (lf 16644513974) (lf 1892455) (lf 100064014286859)) (node (node (lf 1543675923) (lf 7453178234893030866952) (lf 1543675923) (lf 1543675923)) (lf 15503777987) (lf 16712130743) (lf 83571339952152)) (node (node (lf 2214846487) (lf 108861583835156) (lf 2214846487) (lf 2214846487)) (lf 51132995624981) (lf 3424565) (lf 1117012562409111596)) (node (node (lf 7181000739) (lf 107763548586026) (lf 7181000739) (lf 7181000739)) (lf 1794139) (lf 3424627) (lf 981896874993221696))) (node (node (node (lf 4899151881) (lf 1026937271729553492) (lf 4899151881) (lf 4899151881)) (lf 12819284142) (lf 61030211084331) (lf 109960223342664)) (node (node (lf 117108257235077) (lf 828759097586614280) (lf 117108257235077) (lf 117108257235077)) (lf 58829979623499) (lf 69826438225983) (lf 1035911485635477528)) (node (node (lf 53330676293663) (lf 122055857782806) (lf 53330676293663) (lf 53330676293663)) (lf 118761551593620) (lf 3408193) (lf 918834384642506806)) (node (node (lf 7449485359) (lf 14497022040) (lf 7449485359) (lf 7449485359)) (lf 6241869909) (lf 3506557) (lf 1026943867054456896))) (node (node (node (lf 9887797105876965343236) (lf 9150621011627589025888) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 15235326147) (lf 1957999) (lf 126450951569419)) (node (node (lf 18143619768341) (lf 118756383326216) (lf 18143619768341) (lf 18143619768341)) (lf 6375989319) (lf 3195149) (lf 125351036977196)) (node (node (lf 12013887651) (lf 122056528871456) (lf 12013887651) (lf 12013887651)) (lf 1108004269683425430) (lf 3277139) (lf 8265060179407863906358)) (node (node (lf 4362477615) (lf 118760812511306) (lf 4362477615) (lf 4362477615)) (lf 53332690051105) (lf 981868290710913048) (lf 8486457146985404858440))))) (node (node (node (node (node (lf 548883) (lf 981894678385999944) (lf 548883) (lf 548883)) (lf 12282388627) (lf 1585320401457315872) (lf 83569997447179)) (node (node (lf 81605370723245044590002182) (lf 9150621013826612281444) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 8338874188302428700867) (lf 69826438291503) (lf 8456585227)) (node (node (lf 18143619751945) (lf 7010438364923710062604) (lf 18143619751945) (lf 18143619751945)) (lf 1827023) (lf 3211535) (lf 918844280247222316)) (node (node (lf 368677) (lf 93469494558756) (lf 368677) (lf 368677)) (lf 66526963769429) (lf 3539285) (lf 8265096208204882935862))) (node (node (node (lf 872488965) (lf 8265123241897275113548) (lf 872488965) (lf 872488965)) (lf 101717107859607) (lf 1876069) (lf 9329000492)) (node (node (lf 1140957193) (lf 7305577260705321746440) (lf 1140957193) (lf 1140957193)) (lf 125907840311429) (lf 1728691) (lf 8043600154838469885976)) (node (node (lf 10404368998033136959498) (lf 118756651761676) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 5704933395) (lf 3178785) (lf 981901273039798316)) (node (node (lf 1035923583015338118) (lf 104464745218086) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 16711885001) (lf 3424615) (lf 1116992771199942710))) (node (node (node (lf 1105927) (lf 8265123246295321624660) (lf 1105927) (lf 1105927)) (lf 21072691242) (lf 131407143526567) (lf 123151745286155)) (node (node (lf 10134659219) (lf 828752500516749320) (lf 10134659219) (lf 10134659219)) (lf 48933166964745) (lf 206716307161176) (lf 9150485864056349065240)) (node (node (lf 6375596059) (lf 87970996813846) (lf 6375596059) (lf 6375596059)) (lf 12544200349672429731908) (lf 3408183) (lf 1117015860944044076)) (node (node (lf 26941055131661) (lf 108863462883376) (lf 26941055131661) (lf 26941055131661)) (lf 12765570287955625001034) (lf 3449251) (lf 981901273039798336))) (node (node (node (lf 900803498022609030) (lf 1117009264277127252) (lf 900803498022609030) (lf 900803498022609030)) (lf 175926223028272) (lf 13355938164705535475786) (lf 1035944471588290644)) (node (node (lf 10256524826167014998022) (lf 12349145096) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 927853687049044106) (lf 3187075) (lf 954863182198259756)) (node (node (lf 10625756950164884619280) (lf 12349292570) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 16577716441) (lf 3211591) (lf 1035927976698970166)) (node (node (lf 7449600047) (lf 118760007204926) (lf 7449600047) (lf 7449600047)) (lf 1826911) (lf 3441023) (lf 125351439925312)))) (node (node (node (node (lf 1335429) (lf 1026930673317609544) (lf 1335429) (lf 1335429)) (lf 20669825044) (lf 15101272225) (lf 100059182366731)) (node (node (lf 1433745) (lf 1117019159479009382) (lf 1433745) (lf 1433745)) (lf 55531042054213) (lf 131407076245678) (lf 900803493190008856)) (node (node (lf 101715631349911) (lf 7010501415318493364236) (lf 101715631349911) (lf 101715631349911)) (lf 16040845519) (lf 3326223) (lf 1026930672914726956)) (node (node (lf 6778298373) (lf 855785095276511268) (lf 6778298373) (lf 6778298373)) (lf 66526426865689) (lf 3277151) (lf 9150539923744552026166))) (node (node (node (lf 2483200005) (lf 981896877409255500) (lf 2483200005) (lf 2483200005)) (lf 9076653869361651925158) (lf 13134568224772871192612) (lf 8456077323)) (node (node (lf 3288604689) (lf 6124994647185017716744) (lf 3288604689) (lf 3288604689)) (lf 8412670170696942895236) (lf 8121147495) (lf 819738703521300504)) (node (node (lf 1319067) (lf 7231844334202947633172) (lf 1319067) (lf 1319067)) (lf 1794259) (lf 3408169) (lf 116555346772012)) (node (node (lf 2617548809) (lf 118758396592166) (lf 2617548809) (lf 2617548809)) (lf 136904298930389) (lf 3457387) (lf 981894675969933376))) (node (node (node (lf 581639) (lf 8412724220483030745172) (lf 581639) (lf 581639)) (lf 1564735) (lf 1108016365720846534) (lf 7114063883)) (node (node (lf 1220629) (lf 7231871349203642138632) (lf 1220629) (lf 1220629)) (lf 13490512009) (lf 136905775325369) (lf 954846691000483864)) (node (node (lf 14966595743) (lf 7231916392896497319958) (lf 14966595743) (lf 14966595743)) (lf 119311307530437) (lf 3391803) (lf 1117018059967332396)) (node (node (lf 26941055082509) (lf 12752191550) (lf 26941055082509) (lf 26941055082509)) (lf 122610245001371) (lf 3187075) (lf 116555346772032))) (node (node (node (lf 352267) (lf 1035947769519194202) (lf 352267) (lf 352267)) (lf 5033730115) (lf 13355938164155175485482) (lf 123152416636939)) (node (node (lf 10268893331) (lf 7453367386077380771848) (lf 10268893331) (lf 10268893331)) (lf 13758980293) (lf 3252619) (lf 1116992771199516716)) (node (node (lf 6644097059) (lf 999900283084193824) (lf 6644097059) (lf 6644097059)) (lf 16577667223) (lf 3457353) (lf 8265042165009354391606)) (node (node (lf 16040468655) (lf 118760409858116) (lf 16040468655) (lf 16040468655)) (lf 12913153249393756454942) (lf 126452897726475) (lf 126452293746752)))) (node (node (node (node (lf 1597575) (lf 109959619362888) (lf 1597575) (lf 1597575)) (lf 1396180759832092710) (lf 7181475939) (lf 116553870049291)) (node (node (lf 1695883) (lf 5534653800828964536328) (lf 1695883) (lf 1695883)) (lf 125907840311491) (lf 974931) (lf 1035911484024389656)) (node (node (lf 101715631349909) (lf 7010528436916257636364) (lf 101715631349909) (lf 101715631349909)) (lf 1843405) (lf 3162391) (lf 109959619084332)) (node (node (lf 15302172804) (lf 118758262374436) (lf 15302172804) (lf 15302172804)) (lf 66526426767385) (lf 3440993) (lf 8412724203990356328502))) (node (node (node (lf 10000343173) (lf 1008918475173527628) (lf 10000343173) (lf 10000343173)) (lf 9076653868811560468630) (lf 15369781412) (lf 1008906381418037302)) (node (node (lf 1187977) (lf 7453160220494521352200) (lf 1187977) (lf 1187977)) (lf 98531217785703672605851654) (lf 7986798647) (lf 1035911484024553496)) (node (node (lf 1220749) (lf 96766955749396) (lf 1220749) (lf 1220749)) (lf 14698569875) (lf 3457325) (lf 1026940568519524396)) (node (node (lf 162730942431240) (lf 855785095679164458) (lf 162730942431240) (lf 162730942431240)) (lf 136904298930377) (lf 3482023) (lf 1117002666804314176))) (node (node (node (lf 1630343) (lf 8486529211176512684116) (lf 1630343) (lf 1630343)) (lf 69823350956087) (lf 1108016365720617126) (lf 954873081225707592)) (node (node (lf 117108257235091) (lf 7305676339897124077576) (lf 117108257235091) (lf 117108257235091)) (lf 14564270217) (lf 16711876792) (lf 1026904285038542872)) (node (node (lf 12819095703) (lf 107762206408726) (lf 12819095703) (lf 12819095703)) (lf 118761551708308) (lf 3522875) (lf 136347495776300)) (node (node (lf 1433647) (lf 13289062470) (lf 1433647) (lf 1433647)) (lf 122060489179290) (lf 3416479) (lf 1026940568519524416))) (node (node (node (lf 1400971) (lf 1026943867457142880) (lf 1400971) (lf 1400971)) (lf 13356277955) (lf 7315693645) (lf 1035953267681312868)) (node (node (lf 12282224791) (lf 7969885227341442498568) (lf 12282224791) (lf 12282224791)) (lf 5302214727) (lf 3547567) (lf 116553870213164)) (node (node (lf 15235063971) (lf 108862389141536) (lf 15235063971) (lf 15235063971)) (lf 1108007568621060294) (lf 3293515) (lf 900819989488533558)) (node (node (lf 16040452263) (lf 118760544075846) (lf 16040452263) (lf 16040452263)) (lf 1008928926708908190) (lf 83571943931928) (lf 918844282260521032)))) (node (node (node (node (lf 1597587) (lf 8412670172889455689804) (lf 1597587) (lf 1597587)) (lf 101717107957927) (lf 15369789635) (lf 125351036813319)) (node (node (lf 1433759) (lf 7231754255613330292744) (lf 1433759) (lf 1433759)) (lf 125908377215173) (lf 2023635) (lf 819738699360550936)) (node (node (lf 119309428007049) (lf 999900281742016524) (lf 119309428007049) (lf 119309428007049)) (lf 1008919579920498832) (lf 3326231) (lf 1026932871938015276)) (node (node (lf 30239724199971) (lf 7305703377987562766374) (lf 30239724199971) (lf 30239724199971)) (lf 14564368537) (lf 3391845) (lf 1008906380545622070))) (node (node (node (lf 13221601413) (lf 1035940072937799756) (lf 13221601413) (lf 13221601413)) (lf 136351858475160) (lf 61029808136231) (lf 109960223064128)) (node (node (lf 1812111379) (lf 84671522357256) (lf 1812111379) (lf 1812111379)) (lf 8486430125394151096454) (lf 2023655) (lf 7527172385566955733016)) (node (node (lf 4228128799) (lf 111060607123476) (lf 4228128799) (lf 4228128799)) (lf 46734814781461) (lf 3473717) (lf 119855223881772)) (node (node (lf 95668988559498) (lf 118758665027626) (lf 95668988559498) (lf 95668988559498)) (lf 52233044189259) (lf 3252619) (lf 1008918473160097856))) (node (node (node (lf 110511187370117) (lf 9150621005030519259220) (lf 110511187370117) (lf 110511187370117)) (lf 12819284126) (lf 59930565173291) (lf 1117002667811340360)) (node (node (lf 14295408773) (lf 7231916385199915925512) (lf 14295408773) (lf 14295408773)) (lf 99739700883462732043010058) (lf 1720444884563640414) (lf 1116976278928293912)) (node (node (lf 53328528744465) (lf 130851950936086) (lf 53328528744465) (lf 53328528744465)) (lf 14967054547) (lf 3440961) (lf 954863182198341686)) (node (node (lf 3154468903) (lf 14899675230) (lf 3154468903) (lf 3154468903)) (lf 6241869901) (lf 3539325) (lf 123152416636992))) (node (node (node (lf 9887797121270329483274) (lf 1035951068054077536) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 13624729795) (lf 69826438324327) (lf 126453166194790)) (node (node (lf 13745439023113) (lf 122054918258696) (lf 13745439023113) (lf 13745439023113)) (lf 7449731143) (lf 3244301) (lf 126450682822700)) (node (node (lf 15235113123) (lf 130852622024736) (lf 15235113123) (lf 15235113123)) (lf 1108007568620961942) (lf 3375445) (lf 8412634131997808754742)) (node (node (lf 4362477613) (lf 122060286967896) (lf 4362477613) (lf 4362477613)) (lf 53332690018337) (lf 1008889888475185176) (lf 954873079279550536))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8486511190180933402696) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 2523172) (lf 1585320401323098144) (lf 83572212711448)) (node (node (lf 1187979) (lf 1035953267077333092) (lf 1187979) (lf 1187979)) (lf 1613893) (lf 13503516619794991923246) (lf 136348771008632)) (node (node (lf 101715094462613) (lf 82472767504396) (lf 101715094462613) (lf 101715094462613)) (lf 1958095) (lf 3244303) (lf 954873077803057196)) (node (node (lf 6778363941) (lf 828759099465662500) (lf 6778363941) (lf 6778363941)) (lf 53332287332377) (lf 3359067) (lf 8412670160794827784246))) (node (node (node (lf 1409359877) (lf 8412697194487219961932) (lf 1409359877) (lf 1409359877)) (lf 135802102669479) (lf 1603340847750594628) (lf 136348502523948)) (node (node (lf 2214731789) (lf 81372987424776) (lf 2214731789) (lf 2214731789)) (lf 125908377182341) (lf 135255098540210) (lf 8264961083723387158552)) (node (node (lf 14698143899) (lf 130851279847436) (lf 14698143899) (lf 14698143899)) (lf 12470404363979179180050) (lf 3211553) (lf 1008922871206674476)) (node (node (lf 1035927981061849222) (lf 107763280150566) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14564270233) (lf 3359083) (lf 100064014712886))) (node (node (node (lf 73735) (lf 8412697198885266473044) (lf 73735) (lf 73735)) (lf 21072691226) (lf 127008828350631) (lf 123154631229504)) (node (node (lf 10403111059) (lf 90169080578056) (lf 10403111059) (lf 10403111059)) (lf 1477229061188648968) (lf 25233924214) (lf 900803496814116888)) (node (node (lf 4228112407) (lf 6125057705276382412822) (lf 4228112407) (lf 4228112407)) (lf 12544200349672429731860) (lf 3424567) (lf 123153758814252)) (node (node (lf 59926672416811) (lf 118759067680816) (lf 59926672416811) (lf 59926672416811)) (lf 12765570287955625000986) (lf 3473785) (lf 1008922871206674496))) (node (node (node (lf 1138699) (lf 9150593986731289870426) (lf 1138699) (lf 1138699)) (lf 175926223028256) (lf 13355938164705535475754) (lf 1117009264881107028)) (node (node (lf 10256632915856673923078) (lf 7305766411889671651336) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 981897982089117834) (lf 3195139) (lf 981884780365135916)) (node (node (lf 15100813465) (lf 7453340374375221149722) (lf 15100813465) (lf 15100813465)) (lf 14967054487) (lf 3227975) (lf 100062672191542)) (node (node (lf 11879702699) (lf 122058542137406) (lf 11879702699) (lf 11879702699)) (lf 69825498701915) (lf 3506559) (lf 1117018059967332416)))) (node (node (node (node (lf 1597573) (lf 1026930674659786824) (lf 1597573) (lf 1597573)) (lf 1499191) (lf 123709958062240) (lf 4295327755)) (node (node (lf 1695889) (lf 126452293779558) (lf 1695889) (lf 1695889)) (lf 55531042086981) (lf 1958065) (lf 954846689523761176)) (node (node (lf 119307817394327) (lf 7453232280287582666764) (lf 119307817394327) (lf 119307817394327)) (lf 1695949) (lf 3178773) (lf 1035937872303685676)) (node (node (lf 11074289796) (lf 891813892295540772) (lf 11074289796) (lf 11074289796)) (lf 66526963769417) (lf 3318163) (lf 954863185017077814))) (node (node (node (lf 4630683653) (lf 8412724216084984234060) (lf 4630683653) (lf 4630683653)) (lf 9076653869361651925142) (lf 1603340847750348836) (lf 100059853537291)) (node (node (lf 9731940489) (lf 6272568599774962565128) (lf 9731940489) (lf 9731940489)) (lf 8412670172895966150788) (lf 8121147447) (lf 900803493190172696)) (node (node (lf 1269909) (lf 87970862596116) (lf 1269909) (lf 1269909)) (lf 1728707) (lf 3457321) (lf 1117009263874179116)) (node (node (lf 3288653833) (lf 122056931524646) (lf 3288653833) (lf 3288653833)) (lf 123709622493337) (lf 3285391) (lf 1008916274136809536))) (node (node (node (lf 1122439) (lf 1008922871877861460) (lf 1122439) (lf 1122439)) (lf 4362592311) (lf 1108016365720846502) (lf 136348502523968)) (node (node (lf 5704458261) (lf 7305658325498614562824) (lf 5704458261) (lf 5704458261)) (lf 14564270277) (lf 16712122584) (lf 954846692342661144)) (node (node (lf 10671579287) (lf 999900282413105174) (lf 10671579287) (lf 10671579287)) (lf 119311307530389) (lf 3440955) (lf 125352782102572)) (node (node (lf 59926672416805) (lf 999906881764573252) (lf 59926672416805) (lf 59926672416805)) (lf 120410684874907) (lf 3219847) (lf 1117009263874179136))) (node (node (node (lf 614411) (lf 1117012562409242714) (lf 614411) (lf 614411)) (lf 5570601027) (lf 7315742821) (lf 1117015861950873696)) (node (node (lf 100615985504407) (lf 8191237149027105013768) (lf 100615985504407) (lf 100615985504407)) (lf 13758980237) (lf 3260675) (lf 100064014286892)) (node (node (lf 11208532131) (lf 8781505950983259668512) (lf 11208532131) (lf 11208532131)) (lf 14967005383) (lf 3162443) (lf 8486403093894271664182)) (node (node (lf 12819226795) (lf 122058944790596) (lf 12819226795) (lf 12819226795)) (lf 15101321435) (lf 83571943768088) (lf 136347495776320)))) (node (node (node (node (lf 1204363) (lf 1117002667207360584) (lf 1204363) (lf 1204363)) (lf 1396180759832092694) (lf 7181492323) (lf 116557561364524)) (node (node (lf 1302663) (lf 6124949611188743929864) (lf 1302663) (lf 1302663)) (lf 125908377182403) (lf 811091) (lf 83569997611032)) (node (node (lf 119307817394325) (lf 8191120057635816423436) (lf 119307817394325) (lf 119307817394325)) (lf 1679505) (lf 3211543) (lf 954875276826345516)) (node (node (lf 1368103) (lf 130852890460196) (lf 1368103) (lf 1368103)) (lf 15101272277) (lf 3490145) (lf 8486511180285328752694))) (node (node (node (lf 11074084997) (lf 1026932872340865100) (lf 11074084997) (lf 11074084997)) (lf 136901614297241) (lf 125909249589412) (lf 1116992772206690358)) (node (node (lf 11879587985) (lf 82472499068936) (lf 11879587985) (lf 11879587985)) (lf 12027736546106338197510) (lf 16712130791) (lf 83569997774872)) (node (node (lf 87971266199692) (lf 12349243412) (lf 87971266199692) (lf 87971266199692)) (lf 1744981) (lf 3375413) (lf 1035947767908483116)) (node (node (lf 7181017131) (lf 972878685991010346) (lf 7181017131) (lf 7181017131)) (lf 136904298930329) (lf 3359091) (lf 109959619084352))) (node (node (node (lf 1677860873) (lf 1026937270387376212) (lf 1677860873) (lf 1677860873)) (lf 8523341879) (lf 61030211084387) (lf 1008916276754251848)) (node (node (lf 14295408787) (lf 7453250292487068925960) (lf 14295408787) (lf 14295408787)) (lf 972888033719779464) (lf 893021) (lf 1026904286380720152)) (node (node (lf 14966579351) (lf 108861718052886) (lf 14966579351) (lf 14966579351)) (lf 972894631594852500) (lf 3350935) (lf 8456585260)) (node (node (lf 3288719399) (lf 999910180299456586) (lf 3288719399) (lf 3288719399)) (lf 120410617757850) (lf 3441021) (lf 1117012562409111616))) (node (node (node (lf 1663115) (lf 9150612004428334268512) (lf 1663115) (lf 1663115)) (lf 13624713411) (lf 7315693613) (lf 1035953265466703883)) (node (node (lf 6715326495144419672198) (lf 108860778528776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 6375989323) (lf 3383707) (lf 119852807749676)) (node (node (lf 12013854883) (lf 111061412429856) (lf 12013854883) (lf 12013854883)) (lf 999917878626533526) (lf 3342667) (lf 7822338321638029361206)) (node (node (lf 16040583343) (lf 122059079008326) (lf 16040583343) (lf 16040583343)) (lf 1843297) (lf 900803497686532120) (lf 918844283602698312)))) (node (node (node (node (lf 1597603) (lf 954875278302806092) (lf 1597603) (lf 1597603)) (lf 101717107957911) (lf 15369789603) (lf 125353386082348)) (node (node (lf 1695903) (lf 7305541231908302716936) (lf 1695903) (lf 1695903)) (lf 125907571875973) (lf 2023603) (lf 7379517368183718068248)) (node (node (lf 7969714099905612644488) (lf 12349177868) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1728595) (lf 3195163) (lf 112157300195372)) (node (node (lf 127005875298467) (lf 96768163708966) (lf 127005875298467) (lf 127005875298467)) (lf 15101272265) (lf 3424613) (lf 1026920777712959542))) (node (node (node (lf 11074183301) (lf 1117004865827848268) (lf 11074183301) (lf 11074183301)) (lf 136351858475160) (lf 65427854647335) (lf 109960491499584)) (node (node (lf 5570207763) (lf 7305631303900850290696) (lf 5570207763) (lf 5570207763)) (lf 1646665) (lf 16577781943) (lf 8265042148516679974936)) (node (node (lf 6375612447) (lf 118757188632596) (lf 6375612447) (lf 6375612447)) (lf 51133264076869) (lf 3506485) (lf 1026943867054456876)) (node (node (lf 11678343306) (lf 12349472816) (lf 11678343306) (lf 11678343306)) (lf 51133398278171) (lf 3375481) (lf 1026932871938015296))) (node (node (node (lf 684626317392527492) (lf 1035944470984310868) (lf 684626317392527492) (lf 684626317392527492)) (lf 12819218590) (lf 59930564976683) (lf 109960223506504)) (node (node (lf 954846693886673028) (lf 7305703361494888349704) (lf 954846693886673028) (lf 954846693886673028)) (lf 99740291179273090748661770) (lf 1720444884563640382) (lf 100059853537324)) (node (node (lf 53330676293657) (lf 909828290133966874) (lf 53330676293657) (lf 53330676293657)) (lf 14564352199) (lf 3506497) (lf 981884780365217846)) (node (node (lf 4228243499) (lf 15973417070) (lf 4228243499) (lf 4228243499)) (lf 6510321749) (lf 3359103) (lf 1117015860944044096))) (node (node (node (lf 13758472325) (lf 1117015860944126048) (lf 13758472325) (lf 13758472325)) (lf 14161600707) (lf 69826438324303) (lf 1117019160485757030)) (node (node (lf 48929945346069) (lf 130851011411976) (lf 48929945346069) (lf 48929945346069)) (lf 7449862223) (lf 3260685) (lf 7114063916)) (node (node (lf 8338730055520019054755) (lf 828753601907441700) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1108007568218308758) (lf 3391829) (lf 918834386655871030)) (node (node (lf 4362477585) (lf 130856380121176) (lf 4362477585) (lf 4362477585)) (lf 53332555800609) (lf 1026904286984699928) (lf 954873080621727816))))))
set_option maxRecDepth 524288 in
private def p16475 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xaa2568c5830b6d2b3e0ac840e959b0cac1aa4a9988de2a62565c329072e0d52564c25304912b1e1508358958b11cc2a485a708d12b0e0fa848c958303c455fc4c106fd0d5e14e832906ad2af612a821684f3128421a8433008609e41544abb86520d5255cc5c10a9a2a8a55bc2a1086d2ad6551854f145a0822559c3e507a52ac614e8432955f107c01043c987ce0f222c0c581068d2ab625584c49557170426245958b2616542bf85c3068e12542624aa981ba0d62553c41f083a0082552c32d07a52a8e035806d04950f2e1ed83ca954329d41334a9f872e103a54ec4730cf52a6e2a4854b04952a66037806d15292a5e53884c4952b105423543cb86420f2a549c00b031d2a460a3821101c52a3e19683ef07a12a1616a8064806700cc09b427f850209fc253430386060af2509c32906a5178654581d082af055c07b45dd83da08022edc2010af3028418e429987320ca414c452782ca01ec27d852685d715e417545d987c61362288c51109f9175e51b82448bab056409b45d3840e293c2ad82648b9f298c28d80068b9b0d0c069451f94c62a14092450f8a3e143a289c513000d1716009818e8b7b031407b45bb8ac213622dac0b105e202022d9c4fd0a32298a13dc27b04f2129a28fc51f14c516c62a185368467165c200422d898208b2115c22b093e08ca074c0c101d1000603780008273029c09c437786ee0de22d7c13b1425039609d80e48b4b00fc0c7412580d6049215ac04d05690b7e03782de856f013415b40e9809203a2073c04901cd038e02480e285bb01bc16e407b80d201ea03ec06900f9167e2e285ba8b3317142d245478b8a151a2bdc5c50b3d15be2ea857a89cf16f427345118b7a1442281c5cd0a05158e2e6856e8ac3158c2b045558ac615522a0c5630a8114c62b185308b2f16642cb458b8b32162a2c1c5990b0516b62da85ac8af316d42bc456d8b6a15b22d0c5b50b4112662f084988b4f17842d345578aae16ca2c8c5570b21163e2c785b0864f16bc193452b8b5e14aa057c5cf015d13662ee84d88b6f176c26c457b8ba61362277c5d909b113ae2eb84d8893316dc24c43278af60c9a003c4ef000d139e2758006815f139c0034033815e00cc278408180e202020d1c05303450b9603b82e4834f014c0d341a580a606920d4c053035106f603a81bc837f01d40df41c180ea070215ec055057903de02880f680cb013c0324061809e0182546c4b7099d2a2e29e85358b6a14d2544c3a509392a1e1fa8a15865a0f5a2bbc5570aed284e05d80fb01c516360c48a128a130ae41bd4085810a14242d7858d07d915c603a8a1483e307c42464565809e00dc03045138b5e144a28ac5650b9e15c2272c4e50a290b9e03b82e68a17014c0f480a289130214285858f0b621222286c50d01090396023810101c9140e28180848b7317542dc8498950b1464290456b8aae15aa541c1eb04bd2a065368a7f8b8214e62ea853894fb07f41344a7b84a6099253cc5e30a9b17542a64a778ab617542a6824694eb170c2ae4a73898e29c626c85c10baa174a297c5b50a5d29be10485410ac6172c536c4ab098d16262ea85888b8717142e14a6b8a160212534c39b048115fe2ea857e94cf095c12345df8bc2177c529410b8216017a532c30d07e9017e027805e82ab01440aa822301ed017e05a805e94c7012407244ed809213b2530c207146e091a2a5c5e10a9529761038a5194a2131a29cc539040d13ee2e784fa942f126426c8a170b6d15ce27b84e08acf13dc52941398272021403d85030b9a13e2283c507010914962de85668a47148c04245198b7a1462291c5190b7a141a276c0850a0e13b428c80e88a3f173428a450580922972278c04f00bd13a62e7851e8003049428f852309d213c42828573010a000416e44e589ca14940b24a5f8116080252ec0c10b53021428384ed0a3203920cac5d50b5106460c8800d0329018e027806294b70d4406f4a598956137c505ca0b0989295e0078a1f803e063a506c039143d174625884df09ef177c27b85498ba21362095c073025509762558a0c84b7097404e825a85330a641a944f589ea152251bca370a9505de0bb8179094d295625684c494a712ac2704a319462152a528c5c1149f175429c44f38b8613cc2ae8264949b080c0104a4b8982133a524c23709a5291e0ba8020948b12cc2704a4382be099a520c267042e28fe2ac85438bc2150a51ec4010afe17542c94a3b86520e7406c83548a7714ec13384f30ab928e62ef8a378bc214da51ac20914431364510853a850b0aec1424a33833608522ddc5bb093116062e285808b0f17842c34a318bc216fa517c4f30a8e085a516c5c50a7528ae2598255042928a6005801d0551289e03b830904fa0b9a28dc5af0a35289604a809b0041288e26c859f144317142eb417582e605d42534377897a0ddc02a83090579127625c84ce86fb0df424e837685c701dc13b82e285930c0c02a82c904ea0af250fc04f016a0b440304a1d829a102c182c30507e90b8e176830105c5286e26c82650ba617542ad44c9895e0e4c2644a1987ba0b6c23883c509b2161c50bc5e10ba128560f881be9427131c2148a118b8216762ea859c941f0f7423c81d109b214d42da85d8941b131c26f8a0b8b7e28262f085de940f0e3c2654a05895e1322501c24f0489) (q (ReplayFast.packedGroup 6 0xb1449f893912622504204831d05d20bb449e85150cd610f433fcb49128518de17a802488b312e41d084ce82db05b424c40e787ee039c22c85e6800715a4292851b0a0e000c53145e7809e229a22cc3f701ce08ac22c897907020e3c1c185e70cce19fc4d784c10c6e08340cd853d0a5e06ca4bcc97913e608ac12049f381ce279602788e492f3039c02788e50232039c47dc04f11f5255e20a846f085124be265860888b3039c22c4675883610d222cc46108b11996250849b06f5118604c808904011166029804f022b2ccc46940e788b2084411580e708c2165408a85e7871e0e0c33384bd135d165615f809b01120b0c16289ed13fa0c7417482ed0a2a27ea230c05300aa114415f822b168a118416189a7091e06bc4e1446180a6015422889a9091e06bc4e2411580aa27cc25e892e81cf116410881150456039c1c783830722199c06c860881cf0154028895700a626a4115804513ea046456389750156040430186090bd6295425685bf1412182c52984dd0906039a08ac45904220afc115805300a2011416182c508c204544f689a702322b1c4b980ab0202165430485eb087a0acc073825d0c150456162845904220afc1158b450cca25e408a85e68ccb0b1411582bf042211645a2809b01120c741788925014a0bb44fd82f500de014c4d689fd00a20b0c23080450202039c4f2892f09822cfa2cac67f0c06165406c866488c325645a2895488b30afc115809b0112014c22a82c3058a24c44a08939063a0bb4174893d05ea09c428a8b4b1286078c21e85750cfe11642308595099619942e082a10b3a109c33a4b4b80a624c45a4c48f035e24d25a3ca4f0419145613882f50136025c21d83f50776145415b445580aa24ea228c45509361142563c11b0bcd27464e882c313a9084602980090026268c0d6818f1321066602a89d4804b01a4012807b09fa13e428c85030332038a0f0c329158d039e10881e101cd2d1608c83510771145628a82dc9687094c5294b4184e20b72128c097002204aa0b1c321068a15f42a5816304a2091259fc099012e098259ec189040d2bd657a84ca8a2301ec28880d2960311dc5804b3187b215ca500c3df068926765008ae093030154029804f119e26040d8899c965f272c1034a01897224be04d809700aa014449783f4845708ac24e49af80aa0144194837a925f0cb41bd422b845603e42f3839b00a226bc497810501fa2512497c22b073603e42f385f5135e24bc0288b30935f03e42fa804f114e03e42f3804f1186014402780fb116d17d6008800901bd179e04b808902d115664d789f7087a2802115c3a90ab208ac2f985fd0c160e042fa8255148a179c1cd8597165e17e2115c099012e014c028825f04552cee29c85e28ab3182c2668558967309545228b3784ca2cd62b085e88ab315642fa4b33835623822acc25300aa014c59982650ab2282427084e3096211ec22a8602966707f42f742338bce0f841194b31820204144954b2f87be10024c3c1af035a261a596c05500a62cae20d8452931f015402788e3035a263a0bfc4a1094a05fa594c96b035e25a2593c08f011a1232592c177034515d616f84870b1e15d2074c14101d129ae024814914d5147e0a080c101f6147a591caa10995169e2d385369643048c1234b1f8b8216742134b1d86522c6e26084a6806b00d40314b199396082258bc585162b15041054b13851a2c4620a842695ef03c42608af7065a0f4415e837e867b125c19e842c961f106c2194ad3886a10cc0218ad2961b13041ba4b0b87b20f9c1e2429185220a7c0104b09875e2b32583c41b160b0ae42294b0387be095c0be4b01830e10ba57fc4b909a12bf603b807307a92bee2e6840295f3165c2034af7874e0de257ac5c115e7293c1044a41841215042e584c487570eac1a94a2f8852272e2d0853c936f12f428449b5945a081a4b0c25704b919460c286479442081a31fc415085118e61c3834786420d1a234c1b708d118c603b80730c6118d610485410b0918c619583d689eb16b423342598836129a086c4af0219043e51785e4821b085c26284f50b95042603b80731429041e00b809101ee03840848107021a043c048809304b1090e29c855a821f090c51d8631021e19041c283890c8e0c6431f410f895e01c4039824f021e085c0ac8545026e293c319c0cd041118c651d8633070a0e2431a83190c61090e03a807312c226dc12189ca821f12bc1278a40821b005c04880f7020e04240498259021d041e0388073021a041c09b410f80ea135431c86510c56093c4da81b70d05042603880730212043c09b45818b0213aa578cad1068917460f48aee8a9311cc23e85d082fb11cc0db85490a9609120bdc17b02fa129a577c16f03492bb605b820095d70be4138843d056d2ba655282e695cf12c426f45df8bbe16fa572ca11098d2b860288ae095c710542164ae180aa0df256fc03f01bd2b760f582008b9b165c2db45a9805e17320f7c07503de028a291c0490b510af618482bc81cf04ec29180e68b2b0f7c2ca8400873f0e5c1cf82a895b728b42ae4ad99412137256bc41308512a761db840e8cf712ec268467786560d4a311c06b00de01a403686230496154429a85ad153a074c0c0818b0cee10d433d8ad5882211aa15ec27d057902c62bd85aa810302c40404ad384ee) (ReplayFast.packedGroup 6 0x2ac01383810176026c0448053008a0c7417480ff022e0bb409989111356034c28882f504e213f427c84ff09ce158c281852b05be0b740b281b907b2058a099c06900de243a08bc053134d03fe04d8089063a014c17889a681bf15fc1a24025804a000c06f80fd00560b0c01382c501760334028804f008a045c08f85eb0a2a03fc56583ef0bf2182c2fd832107b60d142be8587078a0f1c17a82710282298c28b851d015e15ac15b84b10832126208bc199004903fe01582c513f9009628a802b004a04cc06f82c5000603f40668051009e08ac304811f02b210142cd856102b2193c53e8626804b00ac012851501be0b1402989ad0b2a10fc3354025857e026c044831d05d200ac06f82c5000603f405d80cd00a6011426585c90b2e045c4d68261068627ec49282f504e2029407184050292009206fc00311f6033407f819900aa01441be8abb07ca08ac06f8383071219ba07fc0ff019a0154028804f023e0df41f2851907de0b041a182510a1d14662fe822b071e1822287c0cd026d102e0eb8211815a148a0cec04f04222392071c02900d202ec09d80d3014e13f427c851909ce140c0ce80e2869f04ec2d980d2868700242da43378292298a136c1af1351098600a800905da0b8c56682a88333102c570416b881a2b1a080c2530a09039605d80e4805700ac02a84610022250c4c081ad131100ae02a804f0006014400488e3116602ec01588bf01f604ec53185190a5205ac0cc80a70202227a0ccc3f7009e015402888b3027603ec0b2416b809e015402888b30006238c01588bf027602ec07d8a630a2e0afc04d8089063a0ba427d804f00aa014445988bf0176014c4678099008a004c08c889f05e20bbc47588f3005e09b40ae81bd11a90576036816b015d046601480d3814e01ea015c055009e00ac47a8ac700aa013c015840d11e900ae15f80d3066e00540048055009e0d0c47582a905d20e0c02888b301fe02ec04c8119113e00a4015812d11720504531851709f601ec054815c8057013c02a889f117e029c0154133933a19ba08cc2bf002a002417882a881a7033408c804f00aa014445980ff01a6227c1c080cd0266047c55d85f881a7013c02a8051116602ec12888b90282143c069415d95da237a08cc38100aa0144566837d07ca0fbc11580df8cc60e3c33340d38052034a015c04f00aa0144459813b0176014c4678099012e01140b285290a3216bc548820f04c2239a008c0090b89001625083588007015402780050b4a000c00880df033200ac452811914d217d2015c04f11e20afc17d809b01120c74174805300a2013c022826b114e22dc08c8ac70292230c469815d091e23840eb8135114604bc034802b027222f20aec05500a6013c22888ff008a078c21e866b0c0617b415b852502ba141a11ec32906b1066600889e481bf004402788e50022037c2d24101862a020206fc04f123a229a008c05500a6037c4d480df0b4a004408080090026063c4c7410180aa247449d4011857e037c00185a5000a01544e8805512760f9408c8011073617d2008c11900aa014400840e78b8e132a06fc0e701be0b0c00185a500a210340cc8929020224b20ccc5a501ce037c07c863681cf037c16180030b4a01440738199020225520cccac712e5039e02a89d081bf000c02a89d10b4a000c16180df023224e206fc0030586015402989a7035e270c247845101ce27c2008c3b9069e0dfc260823c8007169400182bf002a002404d8089073e0c72001c0030b4a004400480df000a06642f382fb00a60144498892b05da0bc40a4893d120223e4575867e91f3029403780531262026402280130a4a141c0ee81bd126519c60db8a0288ab015402884a109360dfa0ccc0030b4a19c422a40038332279400282fb057e005400488f905520bc40298051126e25444d1891f0292029400181af137d000e02989a300a2254400a800905520bb44ec8045091e277c2fa81e315d603e400148f98b4a0d4449b45a5800a14561f28ae0822f0b0c16289ec800b145408b800511f20b1402980130b4a26540d689ac885f272c21748f9800a145402a8053135206b447c8992928707e40d789808a0b177c53640e7887a180a002c0e70a2a045c5708943000a013c4a788a2800b014c02788d311f6015402782c111ee01a42058051009e011445b88c3020604ec0538505091e23fc0f182fd087a0012282c04f11c2013c20588c3014e014445b8103025e14141f782e28583015402788f7058223c2002c5230006001415b494f8012020247cc0130b4914160298051009e22dc46988c311f222f40eb813b00de0bd42824943862a039a4a0ca510411045e073804f022e102447e434787b60d1a48ec1190c6d045e0738515022e0e5c1618055081224744e9411781ce145420481168c6f0e5c2fa41178c6e250408b83510be9045e08c811712d9250620689708ce30d4448e463780aa0044004863713d2274c06fc3510232037a31bc671057e0e5c31b89cf123b04642fa46378156014c0288045002a002415482e905da0bc42fa8119025e258c4d0894f13ae247406081410c6d19c6008800901f2296c0288409081a254c0808970887f08ac337843f087a13142df8ad90ce1039e073822b0cde29bc338493f857e026c044831c8a2b115407382bf0136022402985e70586))) (q (q (ReplayFast.packedGroup 6 0x2a52071c0f101c50f06259825509bd0ebe25e83748023105c2568010873f0e2440241e3882e12c40f1434f84a629b45188244869b06f400f82e686870cc401043379472137a17ec29b161d0bc653f84ca81fb12ac07e85aa85bf14dc10342dd81ee0dfa162cb470b810b061908b0a856f0cc425342b386fe0dd407683b885630cc40798abe819703cc19880ca84d7003c0c9423d849628dc10341e383c608f2128c5df098908f620b847d08d908ae5508a0483c7167c2d541e18ade170453641d7962e0d2a0dcc0030ca906762558a96833329c4265416d82b2143a0b5c32d15ed05961ed863882c711bc589415582ce2a720a4c3d9079100ae0a9802a828f11bc571413984aa291208bc399142503fe0c581d281fb170c26340f982de068a071c3a706f9034e0c3847715ad03260b781a68177128c22940af93b2277c23189b8815712fc20d844c81370cac1e94055894e09ec028c4230041011625580e2805f03241e7812a80570c2c1e683f48053031c0aa4027897a1132012c475084d00562568413163e131a008c4c70b721702001c051005600940018011058a2562008c04f00a222da001c025005601440278003058622da001c19d002a2b1c028804f004a00ac00182bf013602640448053008a004c00888ad11560154458831d06860ba41768895116a00a417a827101a613e42b182dd07760944454813903ba00ba008c05100a6252c0d6801112910056012802b000602bc204840d00a20054013813f12b5009e0288944802b103402889450586014400a895500a20d0c4834015820a02ac01383f700a2014c29382e908c2004400a81af0362251a00ac2c300a20054004839f129902be028804f004a22da02ac09900a2013c009806d005f06f44574025804a06740b5802f000602bc07e85eb00560b0c02a80250176033415f805301f208f41dc822b12e6269c0a482fb015606bc29189c303c6123c4f840f9800602bc07e802b0586015401283f7081225cc0558116815f0094001819d01f203ec05740f980aa00bc0128003057e03e40a383b9045603fc1f28454828f033411e40ff809e0e6c2fc84330bfe0a3447840f9805e009407c83a10c1103e60128381005e015426585c70ada17045278003019a2b2c2fc82c7051a17fc204845502ba10da072c3db06420d1202ac025033a000c07c805501fa02be027816b1185015601280af0736067401280af099a03e4143802f0702015402885f9074217f411583df07ca0dfc18f83450afe164c20340af805e17ac07c82bf050e00941c080030176067401580150012182407282ad05520ee407f84c50b8e16fc2b6860b02c62cb430182b105660b1c01380af0292051c28240af87ee014c0228a630a2e14742c880af02d60bb4204896912f625dc0b683c107d9058e0178609002a002415f80e5055a03fc0128381098a1704527849b02ba10d2072c02f01f200941c0800301760154028834d01ca17f449785c10b9215342cb8405080e0f940a4833707b20dfc28b84c109d217cc305812514cd03e6143802f004a0e0400180cd057e03ec07c83f702c60ee449785c10b3a05940f085ff160217ba0b2c0f907ee24fa0b1c0f907ee000c07d82bf050e00bc0128381033a015402880150012133411583e507f60e6c22a837f055a17e421a831f068a16142a0815d8302081a07cc00301f600bc01285fd0742000c07d802f0bfa0afc09d8287004a0e0405d802b002a002430480e5055a17e4531851d0b2203fc07c84c505f60fb408dc5c101bf0f6c19080de81ff12a42568b2d0c0503e60178025000603ec30485eb02760a1c1c080bb005613142e385bf0ada282430584e109ba0bf40f2852301560b1a072c0830005038e50584dc81070334565402f8006067401280e5005e020c15f811b01f203fc17480e28267173420340e3809e230c01480bb069d020e0278343114500be0728025033a046c07c8003017600ac15f809b0112013c230815d026604ec041831d05d20bbc017889d0b660462017c2bf0136022418e82ef05d204ec05d804f005e058c27d80d31145020e07c811b02ca04cc05d83f70812075c135802f033204ec02782e905de038c04182fb0a4e2282071c053009e01140dc88c901c6226a0dcc13b0176014c02780ad0a4e225c0dc88a083af04ec029804f119a237447781d7015a0bec291419981360054172415d80560094072819d023603e400180bb0132014c02780450026066446088d111da04ec135802f02c605740de88d6842304ec1084261831e10da0ccc02b033a0094072816508c2046c07c8003017606620dcc149081506660278133027606e40cc80ad11c106e6029804f11c2075c469419985ea148a0b2c06900da0264027801302ca06f444c416580d601bc02780090262020417788ba82c7145c5314133809e230a072c0e5004a067408d805312d211840728025033a046c0d7896a81ff026c044801500120c741d782a881cb00ac1618003004a0afc04d80990112004c07f81af02660c7417480e506860bbc0b1848f13d627c417a8271087a078c2ba8463037a26ea0b1c3431385039615f809b01120c7417481af004e039428b84fb01a6118448c4133815603e400a800907ee10241d78117062a0aa208bc13b0176139419b89ee81ff00ac161800301f2009415f83a30276) (ReplayFast.packedGroup 6 0x4043aa847d0ea1137645f86fe8467011439084dd04661d1231cc7470eb21d4c33788cb0c7100463ac875700221d4a4aac32d07a1236e3a283e70e7520f641e88da8e3f0c0438f4953860e0c724a7c205004125364e088e9035e26924a5c1f50349138e1868a87013a123226ec4dd09c612c412987ea9293107c21a494784ae1da24a1c3910db924fe12984e114f20922497c4710f790aa6154841d08691d96022850504ae16963b3847d0ec913de49787ef0fbe1fac3e185a507c211c427b492f94da17042a6824a91970f7c1f08822907b06c40d588ca904b08ec4ed433189820cc410284a684c727244f3826312f5202e47289bf035e268a3ecc5950fb21f7a3cdc92f101620f2077c0ef023d0ee656083b88f1b1e6c3c647af8f5e1ed43e783830fbd1ebe4128389070a1eba497c81710ca0e0c441480b87120e1440547b78fe21edc1c487d08fdb094c52c47d9927e24ba3afc943155a17042bf80e512c21d7a08dc7f10fda1f443ec811b14a92516129824491b7266c4c388da928725843ae493f8fae0f9c3ef493d8a8e179249cc12b026d24de10382530bad24ce59d83c0925f1f0c3eb87cf114a1ed2496c25315cd24ae19a83d2873f0e7c42545f384aa29622d9c5b30be524a625585eb067e078248eca3b0d35243e4878389071a1a32487c707072a1a3a483c90707120e3436149078ffa0e5436648fb8f8a0e243d648f9897a113a217c42f040d055e1bd815706e9184e001861288d70b6423548f583161d42479c41508c91de61ed83e30ef123c61ee8a96802b0a1c00a484984721342415cb3509bd208641583db07ba2082415c84907c620aa32dc3b7047110a6214865a91df062c274428585260a12214c38106aa033451a4421965e10a2028c42100a10946255825091db039c21448eb965e051a473c381157523861cc8aba8a4f149c32340e78b42039a2cdc4af0b35214e23b846f0e59164e2c9885291bf0f7c1ec884a91bb0e6c55d48d7830a07f450748d5896e234611b84d0919f12e41cd84ce919b0f7c2f648c9967604e2460c0d907660d5245fc47d0df922f620a84669177062431f48b9831618fe597863e89eb13bc20a84f4916f290c45acadb041122ce0c58635840e14f42d08147050e18d2458c0cf146922be0af869289f70a0c27d48ad83ea2c92455c4330086063a1dec32f094d03f61de80fc9153057c57d48a585120e0c51e80e491430a44219489f8086227650f82a8913715bc2f184e291330cb4253430b86160b9244bc18505e122561f2840090d3106c0134165819e0592422c4bd1609068e0fa81a28cc7198c0ce40278572009a38cc15f04d116562ca87188dc71b8c23c84710dd51b8e3bf84730dc5206e40d847908e21cb240dc81f08e61c5a40cc00d003e0aa238cc71907c20f6440c471990360f7442240df81be198e331847108e61c62428c85108e211cc38d4851906211e43a1484187ce1bda41fc41f031d20f6429838f0ffd1b3e42983930d9d1e6e3cd83830ee520de2578214906b0f7c1ed8866904b20943e3482d830a1c9a414c1fd04c9209e433832110a120961c787aa900b1e141c4876c88ab0f7c1ed87d2812f025c1fa84548817102c17947a787ba1c6a392c54107c2136238fc2a104ef09dc172467f89562902337c66f08e211cc391466f8eae11e4420466b87260e3c51d86c68ccf199c23884730e41199e3aa8479107d198e39c8479105118ce18f86328cbf2cdc26f4635865218d21deca6d03c216fc50483bd0b4918ce31983588cbb0614103465b895e2a5a32ac41b086d193e25584af0f4d18e62568a96858b0b14265463787362a3231ac39b06a5189e24584510c1707a424846098c120f741ec88328c13219c1f0882a8c07180c1ec83e11059180e41a83dd10d117ee2fd87bd07ba1f4a2fdc3d907c21eea105ca2d0af6082c2fd842c89ff284426242ab80820aaa07ec0fd09fd17fe0c287468bfb12ac256883c89d313a40a34055897a01522c3c46f0b0d17ee14380cd06b10f3612a83cd07fe0fe41338b3514890f3612a8a05079a16fc1fd8a09148917e643c83e1107117d612a8a1a8be7212c1ee88228bdf11c4237881c8bdb1c941ec87268b5f11bc2d744f389e6131a2e9c2550ba517ae2378ae51621179e2d080d28bbf0f6c1f188268b9b288c58845c587060a341a245b387b60f8c41645af882a062421445a588fa12c426e459b8b722aaa2cac3db07c60f7c412459387b60f7c4344591870a1e522c3c4730df515f624f84a3089915d631a834a8ad711942d585ad145a167c277833b0411158e25a84988a5710e421a82a5155d14a61d4849c84b3130412c4527882a12cc103853d0a6e168424c8339028d14760fc84908a33098421343b5876a133a28bc4ad098d14561c28a968a232c5426c450f830219d2141c46f0505098600f800f04c113fe20b847d08c913f605c820089f713ec23b84750e3d13ee3a58479106d0a0e23984710e390986141827704c113a658a85a289cb11c423787be88db06ac132443f82462a92213c30105c9106623a801486132b441a5427d84fa0c24172440d944610a2205c30f05cd10261518aa88457093c11544078006197a202c0030cb90fb6001863c879b095411543c98006196a0dec01b003a06f405082e6869b027404f834c878f02d403043c588de)) (q (ReplayFast.packedGroup 6 0x13741298a590e720f9c3d3887083972ab42e3856d0bf6046c0b8c19d02db11e423987c082d71c7c00141538e021f7c3e18185040e11e4392411b8de20b1c02d810994761a2a001c0030212224c3ac8865110611cc1ef86508213042400184050f52054c5878675050e0a940c08833029e063c371801902d624ac08d416b8e8a1c041298a6107be075c015853a82a7042400184050f5205cc0b5843905e6060416c815282d7061414a82a5050e1b8c08d815302e20b640b6816b07be10c40c7834500320c7c1e883e503fa2ce4455864708e61e920a9c6e302a6094c12141738e021d443aa82530962105c23e84df0bc617942f48a4f0b321584103846d088505ae371817102da0f7c0b5820682e31fbc3ef8473040e0f7c510416b8a82293c26c855b02d60934414416d907a21fa0b5c93704a6072c48641538fde1fac23984b1082e11f42b5411b8dc620d41a28321100a1f5a084c86f012f176c433404584a620a2015c12302d900461f682530c25000e00182f10ce9000e0018407012e1ea426580110b8217242e58a4f0afe16242cb856102120bcc08d82a5005605c40228365031d042613c85a507a20f94200401182e6000c3d484cb0b821724527854d0b2e1974008400380062c3c33a841b10de0a94419814f031e004c00c816f021223e423d8287097a015422983710ebd042633a886f161e0a940c780190026053c419892b02e501161798295086a12841eb8109025214aa001c09700060f941a780448007054c4aa8153114a000c57e826102d614ac0c081c594fe2ab20b5c30105c9054e0b5809702e60c3c0f183f502a6138c2484171938e24940e681c5132a05c44de41e38f52025c0b9816b05e60a1c0f182c906760ee418f8549069f11ec248433b84b60d3a0f1caad0b8215fc26e873712d61bda0b5c59503c500ae398874707be22544aa40118e621d1c381801104120cec06780cd0d3605ac1f2802b0baa100a0b5caa502d6048c377825f849e091a08dc7a902360bcc143825f12c1046e3d482d904c2102c143811b04be048c1e54737899616fc50485c10afe13744b587370e7224b24b5c0e507ce1c9a4b1c253048d100626585c1149e100209bc6f507be1be208dc11b0412033409b815914fa258639880e50e7917fe2ff8206928f0f7c1f087b891b7021c049820085cb0b9420e8ad2812f176c4a385db0f52236c05c820101260bcc16482a5052a000c047884105e210d429584a1083e025c4adc12907ad025e1fa8096928f2c3c33a841b054a063c0b7848f11f124ae196805491b7176c176843905e3060417844018802081a465c3e512a922ae45f888e914b04a449541e783ce06fa447c32d16350f5654383d4811f0284047486f961e227c33a486790e608ce593849083c71694119825303c5210604e8a5e837306e456e45db8172176a2eecb270bb90f2e39883cb0e79023e047820082e70c0413082e682e305c40e0414f894605cc455411f826e047c0a7812a8af302342bc483380362a4a413c0430865198e1f2850483c7198c428819d10fe078c3a246638cc62104447886e83c7209c419887b10ce06dc0f146638a0a0f9c331486f82fa21ba0f1c2db03c5223e333884107ce15cc258817d11192106390873b0e5e236c420487190a20672402c73b107a21ba3b9c805071e1dca420c8a50e25184e309882907d914ee29d8206873f16cc1cf856f0b82131c24a85fd095a286444747398e7211f439b41f383e606920fbc1f70919000e001861289ef13dc4ac81b70fdd1f6646587588f53251c01d803d031e1d9620f84328dc721c4397465789662af231cc24f0f5116963cd85a484671ebc3ec8639030a08ca31cc1850567210437c40978936128415980968b4b0f2431c866f0332195a234c25304cd090e121882887a729b43b285c107ca15341e883d305b2048c2348a670b4911a653685c1032a2584371876708d21b7a4a9c3df0339025e51280970041251e01e843891af0cd409488d711bf0c2c1eb48d787a20f4c1728129144916c610385b11579049e09383d28fb32a043ec47738ed61db41c2877287730ee4586487392a61242438c7cf10c220f60db89368ebf12ac55685bf1412137c12682350ebd20b625f88bf094d1fb612989468ebf01141f2875e869f08ec1a789cc86cb0d944aa425f8f360f2412f84950fda219419088728fdb132c54b85c108e615fc43180e510e108f60c2823c869f0d3c12985930ed21f7c58187ee869f0d3c3b283e509b61d7e4aa875e8ecb04043b2434f869e1eba3afc7ed0ebd1f4e41e88c5130e25fa32cc25302f9195e46588430fe2235c439458586560f421a7c4ab14da17045278253069e081c0e184f2868b0d142c2863d8a8219722c9c2530f9d152626585c10afe293c12e80450a92164c07282530fa5164e41682068a930f9c50082530f89097e1e4825f1126256c432425f8996097c2e043c991be164a12fc57f068a15bc239886283730234045825e800706e420380030c7a196432b83c907be094c2a4495b88e62bc24acca6d129f1704527865c919706dc4494401899617242cb85ff119610021b2c35d06ca05d215bc4c1056d137626e8044917f080c4a745b58562293458e403d807a16d210fc21f094d0e0e389874507061cba26ec10109b91d5e1b68361094d08ce31c823309ba) (ReplayFast.packedGroup 6 0x9da2a4c7e70fb60e143e445198f42093c3f4436984a6095c3b1435f86d20d7c253450b8a161b7c12b87028a17094c12786ee89ff134c12786ba89a7134c356402b8fda00aa1f9c3f3024d13de37a86f9070a1c02271c991134606b447244dd899e196c26841a9923206a445144d384a61a7223ccb29118511b60a78190823b04741ad4467926a229c0d7893088c312ec46840b381660192224c46f08ee1892221ca051462280a218c4c308430c64001440b853a045a1eac095012201dc03983d48177127c05d42a18126025424640058542001455b440788de22ea202cb19056d100e27f82b68803135c1d643f184a620ac23443ed84a629dc23442db85b20b6a1e9c50b089d0f462578a5c879706240c2873e868b11dc1a243bd88de1732153c4af054d092e0db824a87730624540434583160d121d6c1890689072e0e58020822b0eb408a88c6875b0eb40d781ad13150eb64c181b1133d0e7e1948383898203c41bd437184ae091215ac3ad099d089e0c481850dd106a60d7891082ef06a40d2822702ed09c613882f5056909de180827686cb01b4035890886b702d4542434f806e10cc0c9421981f200dc04684f0809301240258218868b29742498420867712cc2d84337887a2752087c4b3021e2912185c54d04890bc61e0893d14550bae527863309310b9614e8b0e85b711bc47942c788de22f215bc46f16210aa625d823705510ace1ee84ea85530edc26942a79542131a144c8b508d1098601c8062849b01cc03b83d6848703cc11841cb917e0ada0b8c41d052e10ca04bc0970f760f8c3e2411f855210e208dc449094d037e2e080df103503f625f845280ab1dcc3c6402b8c721fc2008c4c10779000e0088b0f000619d402180548007004458786750836000c0218181113e063c0b783150f5e1e6c01587af0f3623e4255847b0137094c19b82068023004418a809b01fa210c3ac8479039503f60088003070204b408d809b80220c54001838101fa146404d832b159a04bc1eb409b813603f4008866f159603341048a350a82172c26385fd095a0f7443640fd8136004400187b70a322a3c33783810b6615bc2ad839f07ca103c0ac816704d207f4487409b80220c540018381023e03f41958acd0cee04bc14b88df013503f60018381002205c407e41e3836e07420b8ca6d04a6172c282856107ca2b3c13340fd92b203f208fc01100060e0408f812d87de04b40b6411f823e004400183810f5210cc13c84390936107420f8833031e00fc1818375143a0fc449c411f802205c408f412d825a103a0b6c3ef1549047e44f801100060e043d4816d03c6047c1208435083e07040e4c991123e07244dc411f9452059c506811f00820aa20f1c381121e059c1298663081d05b647d80fd02da025c0f04173945a197204bc3db07ba1ee2008c0030702025c008879b054205cc1ad8883102e03644a14011812e000c1c081cd0f52000c04b801100561eba008c381002207361508a1282e719ac43e85ff095a2942015c16b070500463d78a6d0b82172c2a685610055000e0018315002219d45878043113e0156419818f029e004c00c832900a90046001831500060044337851903962a3c0b941cb8fe21d643ec81fd030a178432e4173912e1c8c3a9873d095a23c208dc11b02e500460018519002205cc547811a82eb06dc32e85a708cd046e0b587ef0fd61f0c3eb81b708fa0b6c1ee8ac48023146408d87a900222ab42e585610b82153426e83e50b0a00ac07ec6fd0dee1bfc379847101f9046e001811b02e31464547416b84a6054a08dc16b0f5205c408d817482e3004425584c50b9615842e0854d00561bd437882890de505ae0b8817302372084333816b023505c600187a90a322a3c00884ab098a172c2b085c10afe15340b8802b94de11a40158962838b036458441758e5e1c84144871282e31bd407286f682a70614121411b8f9e1f0c0c2847907c6191a008c94f1559000e008840700061ea40a9817105e601dc130840b06560d6420480d7023505c6337817502e21d620bac66f02ea07141958359086610e406e883e82eb1c8c3a383e10331054e0088003080e0a1c15081530cde05d40b8c883108606140b84175854219bc1538297038a18c4195871f07ae04a4010841f086a06040ba84a914fe13120e2c6030ca105c61f0864682a71d6438a84cb0b8e15b4163805b123900460018011161e19d414382a1054e0604419814f031e004c00c8153065601520a9c1c50cce054c402860902d6199c3aa872109de0b6c175401180061ea400882a105e601dc130831708160cac1ac840901ae036403082410236004c0298461031e1f4a08dc76500410046001811b002205cc0a981cb06560d6406688b5008900460018aad0b7e28240b880110a3216141f28b428023073408d800302e20cac1ac80dd01ae18c455685cb0ac200440f1826104fa0c2c01083d3083e16d20f1c32b0b0a0f5c1f2812309ed073608d800302e20cac1ac80dd01ae18c455685cb0ac2004426e83e50b0a0984010841f05e210da0b8c1cd03ae17ec0b841cd839a0acc26e411b8006046c0b9815303960cac12980450ab6153438f8b2107ad072e333860902d716ec022411b80060a1c0b581cb0b0a0f940808aad0b8e15b44ac811a8397072c0e681d7955a172c2b08044839b)))) (q (q (q (ReplayFast.packedGroup 6 0x1294008c011039502ae506816f01560b5410c816f006e013c06481a501d6064c0498aa7069d0b5616a8a0d02de0b34332834e865f129c010c33500410a4e149832f068500861998020843300dc0c9841b069d02ae01b84f1011a2bbc506816f015611141a740ab8696086401b84f1011a02ac577434b806e13c40468aef141a05bc223834e815705bc0558192864b25f44ba843d12d10c8e432838711050c7e24f84a3089d051e0a3826686170e6c0e6430184ce29d453642f780d60f0c17b808485f30be427642ef84a6290a175c52910910b1e3e5847d0f990b061808234856b127c1bd42a3859e0b2433240db86d2146206ac0d501b60082149c4bd084d078e23981e283df006c0f7425185ea2d02125c39d073d091e1cc8356845b01a41b2420b88de24a20f7c00b11ad0766237863e81ff11dc07f41d187ee233201fc03f148d03760a584db0911035e06e80d700a106ee1338af90abd06761d98a4882fb06942e8894882cb130c001415b857212f4194837481ef08b407b415788de11dc37f40b7816e05a2072c37b018a055a000c0010dc20334294868d0de2093c22c88b70e15000625d84cf070212ec06680010e1a10e414383510e0e04bc104853f0b060d2c07283df0e1205b43854001831203341068a2d084a1c4438a846f09d213ac0ad870500020c54385415b851e0f8438382b50e15051e51f8214824b12bc539410f8312191a05ec50507f20fec5914079831614e2000c00100f211bc05e88cf021e28ec092412784a6067455682510b960fec0ad41258d320ca4092819d07b2051c348412587020d54066828907fe28d2087c2531486156c2b783d90aba170c0af83ed024622dc066832915760d641c08aad024a1cea05ec0bd08de0fdc129810f0dca049c46681470e5e1184347815f031214ea0a3c2530956051c27082510bd20ffc0adc56108d1049e129856f0ab6290c34784610e5e06742b383fd08d1043e129846f082a0f7c06184d90aaa258c1228123021e034450b857306420f9455286910dce118439d410f88de0f7c2db858b0b06125425484b10956171408786990dda1d4438980f10572109c071832d07ca1cec44d84630581043e2948a890d1902f623784b304aa0fdc09383d9119a051c270810f0bc617a4527854d0ac202f4104414787ca0fec552812307d9049e25982550ade13642b98a350a8a156c2aa83e7157a02f6234851f12c5000603c846f082a02f4000850b0dbe12cc09386f507be136450b85730aaa0c841f28247087e1bda093c079017a000436f84b30a1611bc20a8a3b06521a2c0938701085213241c9825107b217042df83e50dee0bac13b8584824f062431a4001817a06dc0938001096612ac3ae88b30ed1000605e818b136a06dc093846f0a9e16ac2758371078a0f641f080010eb502f608480bc824f11bc0a3410988de22e205ec0bd08de0424380846114961a2c1cd83a50dea1bc41ef80cf051a0c22084c4ab02121bd4194867f019a100c1438358821311bc4a940bd87ee0e0405e8a4b0e0213dc1c98108817b0e0423781b7024e292c05e87cf028f0f7c27784f50a6a11ec27f412788de1054255858c817b0ca41a98355050e0334477407987ee01e405e86fb024e056c3b181470a921f9c51d83930d65056e0db84b304ae0dc40be855507f217a4270414788c21acc1c38391030a1f243d8864705320f843df4127817a1bec0db864b0c9201e40a387e702b61f2419488dd019a04bc06e8209146a14f429b83d907c216b42a587d50f7e0dc41eb82e1024e1d8a0adc1b707be2c0c27785b715361d8c2d68583024611843598165019e1f542c0832d07ae125c2354147817a01e40a389530f91051e05e86fb036e192c3248079065219fc556819d019a17041ec83e106b215340ca87d50f7e0a8c149824b05de048c3b183d7024f22ac16c8ad4824b09dc1eb40d187be1452061c3df116102f603c825302a6094c05e83df07c21ca438e8a3b05321a4c38688b714860e44066855d11ba170c556874c817b094c2b784d90ab6155452189630d26048c05e857307ca0f9c5528734817b12cc25586e908c21d3203cc58708e6094c03c84b3096212ac37487490e9a23545468693073622dc067872880f3161c239825309f611c403c869314761ca405e85450ab6178c27084df07ca0f9c240845b08ae1cd4122832d154a049c4aa854f0262167c192846907d20fac349861f0c3a18840b085230a062af427c86e900fa03c44818905062e07ba05ec25308e618743108a4f0a9a1624122896308be06ec22d845d0b720b0426f80c3064617a42b0846902b6049429084e701a2082203cc25302be290c1f8855b08b60c2a000c2d90316051c299854f0b5603fc0e8824b058e01e423f80a905e60a1c477824503b2050c05e8000828f10542bd859f028e0c7c143820b05e61f1409883d689ff062c28e81d089a708ec2948238861b0c340fb42038946081410188a088970a6c21c42ad8036007c40c852b0559109e1d3850886db06241b6820c80c700dc03141ad9362265c0d688fe804b0a3c012436d939610aa1b0c1b706e10bbe533825702462acc128421f89a6095c27f408185de02040078426807300e42784113822603dc1b0836d043d0c06223844b094d046e222811a83bf01b40ef850683df0c040f7427785da) (ReplayFast.packedGroup 6 0x1c1b2426f802a28ec24c84af098a06542e0821f8ade03441f187bc8417005426181cd874e20920cac7c70f7211c41f08a7282f728ec00a402d88de00b42f540e5895e110c22e85b8809f11c41f1812480930f8c38d403183de10d421c84a1049a0a42016c33f14e500560188015005a1aac1ca838d07261dc43c5879905320d5c072877f08160a1c3d184190f3d00b600a80310092013c3668907070a0c643684015806200b400a817b0d460e2434f8319088905ee016801500620e040bd81cd0d4211c41c081cd0d420ca455d840b06a6033434f8297146a0e3c1ee86a706221a920bdc02d002a00c41c086a906522aec0818352802b00c41ca802d002a111418c817a802b00c41c0802d072a00542058abb0eea0334537401580620e0401683950726005455d80cd06ae0a1c2028a6f0f41040e0668287080900563ca876d08de039408b80150f2d00b6024804f095e00c408184c70b7e172c5048561005a065410f8828832b243c34d83c108f611f44348694805b00c40248103095e131c2e0854d0b3a00b40ca8473024a0cfc15b8326832b1a4c105869a805b00c40278049005a1b22081c0490d7629b42e0854d07f901260818031071a013c25786f5129e131a016c4af098e1704527820907a216fc2a18049005a131c2e08195082a2a642f581830b7202fc13785130b51040e01884af098e16fc2a1824f042e040c153404f806212bc1c0804f157500c6018841d0ece1aac16286ea883b107425784c50b7e150c2e08a4f055f093c157441d895e13142e08a4f00620b3e32e86fe8193293c59e40318062032444b8688819300c406442c58996172c2b085c70a5e0b12064c41d0192132c2e585610b8e14bc16782c583fa29f40c281b5020a0b12167c4a50dc9032616784cb0b82293c10384c30302032220ec8970dbd0b3e16784cb0b82171c2e5859d149e14bc2b0822712ae1ba40fe8a7d041a04140da42cf859e1d8a1f8c42707670c4c00142cf882a11bc0c488ec855f12bc10384f3035620da064c44f000500c601884c3047e03240c083d08193000c4ed82cf087100c606483f1099212bc26285cb0ac217042a68031062a12bc1418a97089a0abc1d984bd08390d961b2884c8193032426443f18992001e25784c50b8216744ab82b7032a11bc2df85430a9a293c54b83f1000d132625784c50b82167452785af06ef197437d431186222a3c1f785bd06ed12960678af4893f207c1f0884e893311cc23886f288a306dc37a441d8e9211443a743f188de28142df84af06722a5a1dfc54d07e1032625784c50b9615842e0854d149e032410480cd159600c601883278ce21a4a018c3b3049e290c39f400780622a6420a84af0412060c2cd804904de02fc0038327077e097a1b8c3e102490dbe24d8370803312f41b7400d803200320f7c01d03dd0cd620e833481d701ac07542ad88de149a0bec1e902f9003600682ac892b1e7c1a286ea8193132c2e08a4f0b3a105406482b6891327c44fc82c311fd12064f789f7058623f216ec9e311d20b0c4f042af951e09f416e427b8b2a0662020c27b00820aba19cc4150bd60ce424c447f91020f7c431446b90b60f7c43c44638f0e0f7c3ca445f8e7e0f7c39441a3878e068c434445790c61f44338873088a311f42f942dd87de0b721f8c3f10fa11116222838507261a8a227c29d087111362ef881d07ba211a1d8c3b10f0d111e3ed83df0f911116353838d0f0910fe42f838510f9039625e82b907320ca407288e087fb0ff434e4427884e1dec1f1878488531e641ef878a884f0f841ef877688071f841ef87d085bb0c4419688a505b90ffe3ce83850f1d0fc61f886f481bb0bfc06e43fd8d6e0d8434543f387e61ba423786ea87e711cc23b879e87e30d843e6415782ae161c3f243eb88e622221f4c48b08a10f6e429872908e6215a1e3c4bd160d0f1629b854314550f0e3c183dd0eed0ece0db844287630f6c3c841d183a217b41ed8732815702ac595439f83ea08d21cec291161d0e5e40884730e1d0e461a58432870f06944a5860a86ff0a7c1bdc34b01e60a8a1b4c4bf09160684227426190a20e1440d41f3894607ca0a7c4a3029d018e0318261087107ce24d81f2866b0a54219422f88720a5419a414f829e10d20f9c23103e608ba06ac41f01a90c6e0f4817683e7072c0f940ab81560b5a188c32d07e5056e1cc815a81470c4418d80a285bf0da416f880c86eb128406b835486df12841b7844c86e31284223837e86d30b7c23887f2801303cc004419f840e2b6c53d40fd833e03f21b2c3e107be20721abc39714250d461f38b3082f71dac1c6869e813305ec0e040898112026438640c9850e18cc2cd400980120322197c009065d0086004802080230024008429380120a4a01fc009007d035600480d481af002406b42038012080a156c009055901460048050869f0024416434b80122a9a1a1c009117d0cd6004852a8523002414840a38012028a199c1530e190b7e23a846f0fe90ad60c484130ac60b7a04cc4731019022623b846f0e21014e14783e30779013e06689408027129415a400980260024029804f01120264100818f02290b56251849f094a114c456857c833b12ec0ce421987620d5a0e5c41f02de10d20c9c1b710e902ae01b80ab078d03ae034806f12150326260837b0cca)) (q (ReplayFast.packedGroup 6 0xf5c16d81c2801b067c02481d1026e15c401e8181087219d42258435054a00344a584a1049a08bc09482ed004100f60e88049038611ec26b82070a7a16b401e8435094210441268465045e0b644ad403d88da20cc1038a4f0ab614f42d681d10092070c23d82e90776135c1898317091e15940b0861b039a119416c807f031e0e441a5816f007a071c0d480cb04a215dc280807d0152029c134416180920c5c1898565091e081c527855b0a7a16b40e881c308f60eec26b83df0c2e058423281cd8926026c0d7416188da20cc17482d900fe063c1c8834b02de00f40d481c7019609442bb850100fa02a40b08268838f0d7c24e407f80fe0a9417941c38e860f7c396419f8386117c24881f9026e01240e883d5035e067c0c08439045e04a40f341c3826e06bc28e8189033d05fe25d8b0f0836073444c402187ae05fc010416d91221fac12981cf0386081c49b8a610a82293c51681230ab6071c43d816d062a20ea0e1c7eb04a6070c12285550a9a156c0e3887b11ea108444241c3839e070c3a841cf8fd6094c132855b0a9a09143a881b71119071e3f5825314f6290c36c8a3b10ba0f7c26c81c7126e073c3a841c78fd6071c53d416d838e0acc0b641c7838e1d420b6c16d10d505ce0b9854e83eb06240c2874c83c70fac3a741b18bae0822090c3a9024105ee2598215127a29120bac47302e905de0fe811b830a039e0f18a8b0cb9035e11c84bb0481020e04b80828197271413688f6817707d40bb811b043a0b52030c189030a1bea028c1850e51007600284bf084a007427d83ac803b0074195863108120014028834f05c20a12028c01d0c620014195840900a2035c09480ca803b00742508411042e0dd406b8359050e0e04073818908550076194801d050a085c204834f000900761948425094e0c4c204831700c20c3c03b8277144e0b9c0028359003a05ec1b480bb043a23941008991036226fa10bc4490759082e14d8002840b011c02688e283e71bec457873e83df01dc03a80af0d05079e1768a1483cb0f9c51e8346837713040dd40cb840a032a06ac29d0755010e558821902e20352008c433086a010c00841cd852a0a941a141c590c20f7c43f41bb840a090a081c88307be2192024c10300921c9a0d7c74707be1cc20c3c455030d06963e683df0fb9027e04e809f091906661f187c6830f1f141ec87c6812f025c367417b807e007c13540e588ee03920bcc911087a248a0b3c9e3087a26920a2c14505ed058e25f82c081bb079406e410d8796081a06fc28f05161ffa003c67502ca102c21c843102ca0a7c14384351292128c24d810d0b2a001c06f410d83de0f5408640df8996037c13d4007800e0984539414d83e610d2090c0f10241025e1c28096827305e41a58093034904361a5832e82070f841ef871681cb061c20640db81720c7206cc15f037503460f38490816b13bc1848af10b420cf204bc38d0da5020e19186dc80cb26cc0d7899880ab0534532404f858626a2018c0b500c9005629681b4800f12b4255843e800b001418a8030800b00c40028007002a1dfc02783dd07c61e4c0e2878a809f001400380310986013c210879e809f0014003877f08ea00143278a728063130c0188003000e001424a4031802a28ec00380050f321e2c1c2820a804b0fbc547832d021900160028431004a0014003801500621e8453685c10a9a28ec1d8816d01b62c82018c005062a00540038005004a00c41d18167009e1de41e1404f87de103a018cacb02060d5a012c007000a013c18a803103c229cc27784930b421e3c3c080250f41013e0038005062a00c40418a34800b013c00380150986001451d831300a9001604b8007009e034400284c307e1001626585c1149e005406c815d0009034604b84d7000e005451d83ad08c5025e0688097009d03460bd800701a20394092c46f021d034600384cb0b820fcc2b7404f800e005409c800702f603440928471000e013a068c015039a001c00a80d1027328ec21341258eee0e143bd40e58b221e1a068c007006205ec0cc804f83c20ffa018c46f08e21df2003c007095e131c2e08a4f0b7e150c15782ce805b127c1f183df1061001e0188097002a00c418a8a3b009e12bc26385bf0a8617042a68a4f000e11bc23983db0e7e08241c2824f04be08ac07282a7042d001e018804f062a12bc26385c10a9a049409c80d1000e19c439f4007895e00b40034139802a00c418a8a3b009e12bc26385c10a9a09bc1e68456809f00c4027809789860eca027c157006212bc00a8a3b062a131c53985c10b7e111c19c83be8063087c04b8031002a05ec25784c70b7e28242e0859d0b860e8c0b38319081e0f941f7813904fa013c41c81630fed09f642585ef0566208a04bc097043f130c00183190061025e018817b002a13940b383a3081e0fbc04b8124821b09f41d74031806212bc00a8a3b021a131c2e0854d043e09bc02786710e3509be3388726843f12bc26385c10a9a0e1410f86710e2d087e2388370832b0d04426410d8062005451d84af098e06542e08385125e087a018c015147609bc50285c1149e130c14b83d104120604086827b129200c4001410d940a17042a6881b049e097c11580e5021a0a9e190851e852f13ec1538296839b130c0e68002854f013c25780d1000e20ba14bc5ef024a) (ReplayFast.packedGroup 6 0x9c33a806a804f00bc55c801f00e2145c311841b00d219cc5038661004e0e9c422848b001203e2017c06d00e22ae400f84c30a2e188c172802f0106132a036c165003d01a600f84ab00d101ae26384ad0c4501a6263801e805f007c55c8a6c8053255c0588a98803f007c0768628803f03ac03c8029003e01ac036802f046e026456482530a9a156c132846903fa18640af85f0805f01ac0378069123604c44af4029803e00a412d806b00de01a4040863b049e00ba040c01f0052096c035806f00d2094c017c96702622482014c06b00de194c322862f04ae299c2a985550b1617a40a48a451196190a00fc099003e0f94035807900520fb455a8159019a00ba03cc0ed0c1d00a604c80290ab60112014c06b00da1534564401f80da0204014801f00d204c448b402f80d601b430c860f0c5a057c49f85f10966031c306402980d601b401780a1005218643078ac90a9a156c29482ef0be100a601780290c4601ac034806d0492154429a85ad00f219b42398a9903a6143c3344079805e0284035806d049215342ad855501e601e407b40f38c9a0bbc07940f788e61362079c5290c090286035806d0ce6194c31682490aaa15342ad868508e6099c1fd84d8805f028404c4029803e04c400f8081013212e421d806900da028448a825b02a203dc017891300520de455f83a50579028607682530c1d0266076862c8103007c07983cf0972026200fc081037e0704050801f15d10206040822c81ef01a40368237122503ce1a681bd025503ae1d080eb02aa0f94154806b00da03b4307862d0c1a12cc49f40ed80d601b411e40eb81e603b4035806d01d608f430a40eb825a23741ab8135025e0b8c07540f380d201b42f88aa30aa214d407f80710c0103b60678ab481d3049c1fc8b4281cb09d415540ab82be14ea00bc7fb100e0e5c061400989820ae405583c7083621a400480c5002e0a4410e82250122223c532837c81af0d4c00640d19192095459c81ab02f502e620980e480ff133c06b84d4805b104c59e8189145d002e36180d108f6002c2fb868d08e61b1c23e86c1096e12440fc80b90d5e13f4420808f15ba07a401684a108b218dc03f800d0bea1a7a068c0d1017a10540ba868c81a3002c068868d08e61942068c0710d7e00341f0830b0d79002e362800b000602f4363846f03c1002e00186c5080202f2004c00b0011031e11b8120818b108c07e40ab81561952060c003017b203c3d88253066502be23e809a815300342754079919e003200ac18903fa01e400a40a582f2249a049c97512e60b0c461408d919e000a043c32b04f101f644e8077904e10d203ac47303c101960328a57060501ce20b817480e30c6422c800280cb0c0c164806480cf12c432f4065850210da02fc189030a1d3a01bc0370e4d012625b82ea807b116c01cc25304b900de3e38177109d00ce3ef887f02ee1d1200bc03901ea03c40198017101600dc0dd820301ee07ac0514039806600dc2608203046100de01989a3041e005c039807500ce01c403b891f11ca26e44ec8965014a07744058037091e25444ef814101820be201bc0f1002e00cc1e38037134601d44dc81dd11ca01c448f80a500e6259403b89d900962a24405848f009207bc057836b06e6181c4ed89dd0726051201bc07700ea19f4405848f015d00ce00d8017057e05bc019843b0572068c1078205006e01cc03a807100ee247c47289b913b227544b280a504e20bd42b485250a3603a44a88229139a050c0ef40378066106c00d816f03460cc41ce4033803605bc2e8894b0921006e00b8439086a19d414f80330036138c0a680f30271006e01984350cea10e400b801b022a0894151401b80362a2422580070cea05b421a84a1002e0c6c01b8093012a1a0c246847d035900de33a843500660dfc21c4033802e10d420f8675034e138c544823a8037005c33a8a89086a107c00d81a70476138a00dc4390cea10d414f844b000e2a24343837a802f006c21c843505960a7c16986650216005c1a580ed018a031c0194017803610e41698435059619942258007151201d400b8071007218ac08881c8803700f401b801b06960b44219401b806e021c27882cd074e283421984a10cca0e0c0834009802e006c0044049866e277a01ec2d1007a0e9c0768433059a199201ec03700bd00e621c8435053e00e4043834a805b02340f683d280430f14104400d801a00840168403034a05cc1b0402d801a00841278152804300b4010800d02ee10a2016c03d004300340548021030a081c527855b008a0692010c02d0042012423084bb099e0d6c00683d500fa06dc46c8185023626140fc8191092201940bf830f158502a6006847f02ee100a03fc4bb099e189c18f836b02c501f62b880d0809300841d9807d0092003403f8109038901fe1a2800c80930034223804904a629bc05e819503ad01f60068103068a11aa016c3c9030e05ac0064021801a00840bb802c809321641ef8876801b003403f8049026e06bc12984ab0152097453683010b7e0fec0e1872708fa01f4080833908bd040617e80028153003403f8101026d01fe39783df0e8900f63ae83df0ec100864a381990f790036006845f033e11ec0e88b3d0a7a16b401e8123065a008203ec74107be1caa01ec137001a117c59e85370a96258c0d7402183a2))) (q (q (ReplayFast.packedGroup 6 0x7ec0ff82ff027e1874042402591121d3c0bb87e88047007c1bb40218042003400280090b8200942b74021800a00242e08a4f021a16fc5048021053200041c78023004b055c00485c10a9a293c00f865d0e9e1d2c01e89448047007c01187e900c22a02011c01f024e22240bb874e8043007c27d856f07c217e407487be803f03242e0800900090066445874d02d61f9a00bc2550a75004614680008017155c2c780990142012c109400180221164000800b0f66005c31b80108017007c00b80190002004400780bd033a2cf40058a4f02be156c23486371025007e00b8001002218dc4034017803e00dc0088019002e008c05e800d11aa002c067880908de28d200fc017004602f400c8011003e1ffc46a8815001611bc061401f802e008c00f800d003200843fc83e7017a007400888d5151a1ff4005838108de22a2010c017004602f400f800d0032004401287ad11aa2a34401800b070211bc0104025802e003400c801111aa2a340058381019e079200fc017002200641ea801f161e19d420d817f00f9007e05e8189001a007c32340178022006401282370016000400b4025803219ec00840198022012400c402182be04ca00fc011001e022200cc00110261dbc4038023017a1ecc00c825509660004008870f08ee0d44400832b1182062c055800a803300043b78023017a204c3fd800103120ab440840018022003c00c80bd004a02e438a86110022043c0c4819105be000400f86e1062a1c2c129801108c200840058b470ab6290a010c01108c2002c06780d911ce1c1a00fc18909620ad40cd8255003e0cec2e98021004e051a00fc2550962104c57389330bc617942f4818d0306293c2dc85470b3215842208209017e195c133827301f604ec00f4027817e121424180fb0161009600c86f1004602e405e4023801e004200cc011001e02f426b802c8027034c31e85a280230304008834500220ee438a40118e26000c05e818b040e293c2ad8027102d003e02084bb099e0044007809d004a01d404f400f8022003c020814f00e2004c1ea817f111e107c0294011808212ec2678a89029e01c400c805d0026023c04382590021004e007807106090046038831d01b608ca007c0410976133c1d2800f007e023c230867b029e018c46d801100da0c0c1588043069601c406d822f00760e6c56f82e90bba00940ea84a1157e088c07080230702210405b80130016005c2ac8055005e01a4026804700ae020a02ac13f0296059c4b7404d80ae13e4192810500f62402009c0410976133c1d2800f007e023c230867b029e018c46d801100da0c0c1588043069601c406d822f00760e6c56f82a505d2177401281d509422afc11180e10702210405b81f905ba024c09e804d008e016c02c80550ab201a42448013014a020c21e84f9023224ea02ac6db04a61ad2026c093005e01e424484811146013405380b2808700fc02084bb099e236c33d814f00221d5c0dc8234802308940be81cb06de004201fc52900fe2a24294800f029e0d6c248830700e22bfc266804100ba0ba418b80750542019403b8439086620cc25081f7013e123401f834b017605a40ea803b129a032c0d48467008601340538119027a13e404182fb00aa120413186ae80ef0a8418382a5056207dc04f848d0696044c1cf4075829e2c3c33a841b054a063c1af80c480bb017458786750736227a036c41b06be114a02ec491060e01c42bc848c801f003c52b8171066a047a02ac97b08ce041447e405389721274268838706ce134c11a8a83061a1242027c4b1015d010e08e8478808314a411c8afe803b1bd400e87cf0fa2010c00680750f99007600e87c90312013a00ec7d100820b1c544849d07521eac358806300b623fc18381f1003a2362027c7cd12ae15ec23780a90087116402787ce808301043e78043009f01c43e487cd000a00242e0859d0b5d01060218a8d076e1ac425b83b50f561f3403887c909ba016c0c489570b4614c40d981970081010e3e6800d0dea11cc3238181031619d43e440418f9a2a3425d8641008207643e4404188362cac03b82bb06860d7a012c4fd0921007622887cc8033022c42088728027269c02788d28013002418a8019008229b4009800909960e04012801d0b66010c3fb881500a61ffa021c3891046218c06f83bc8083002403884cb14da02f41c4839510b61b5c565835704960c54072401986320022009c4c7095a29b40048071110e131c2568a6d068a1d4a004c4c3003201b400c8013098e12b42658a6d001221f41c980408013132c1c080190986002400140418db6204c34080428033004c2658381098e12b45368041071e015400c8753068a221a02ac0bd068a1c52020c879068a1d1a00cc32902b60ae44db808101ea028c04a863107e9004e2658381098e12b42548a6d09861e6c04b843f01e2002415c89b7018a038c009832d0032299402a80910526017407782d70626010200fc01f0b9d02ce00f80dc810b007c04240b1803e0842050c01f14d5026600f850c8107007c281408183420fa203cc9c5016623da037c18b016901b615f800280d7033c579406985f60bfc4ae89ff06d627e2017c8d311ee10f447f40298d721b7412981530d31009e02287b4803f009c00f802f157200a45368684805f0624013c01f157229b433c8ab9003e) (ReplayFast.packedGroup 5 0xcc01280130d35009600d84b1004200cc00b80cf0312081c04d853d0bce1a2a00bc009082600441b6400b831224cc12a801b167a06240688537002e174c17f8543027e076c056800b080e121a011c023004900a6001872c80370084019800f08fa002401480010daa000c00d800d01721a5a014c47b004200b40148009087600cc0188045007e00ba022c02d005211ec02288e909b623f41ae8047092100fe1b188fd09b623a401f827f06050126001801b001900862698020808f0c6c010403380660082022c221004100fe10d8020803f007c01a4023804600d201ec18b085d00ee23b806e800b14a4002403989ba001201bc3b5000900d65468004806708dc002402d89760012015c4b7000900a62678004804b08e4010402387520012010caff0009007e1d08004803711640024019824a1e2a007c00f000900265448004800f00040da40058006006c0028025000a0024010803b02a5001600c8007003e150403880050bb2012401440218032006c03880050092008a00fc071003d006e003800d09b2150400d801f967a001200dc007001a006a00cc0190046006400e80070cba15042ec84d9005a0c54006401980320024129815300490066003801f004200140088319003100a618a80368033001c0068018804301c4019401f87be0a1c3238181087200f2003c039003e00142378006803f00ac0148021003d00ae01080228053082c0808007087200fc0c0804e804f0034001c027032228ec00188cf047e009c015825b007a2632013c08d119e0ca414c8399004e035414e8247089e035c066818100721442013c8cf007a233c00283990652045c1aa8287019a13a400340038052003c0148027053a000a013c029022e009a014c0290736292a014c047019a00a408b8287000e001401e84e8805328ec0238241005200f40c88035008901260c588eb000d011e46e832906b20a1c0028007031223aa00dc6470302006c0014045918a000602d800080870e2c0004041896a28ca013c00f00050086239800680330f2c32340078042009c003825302a6009a002c005003100a6002802880670014019403f800a05b201ec00503e900ae002802a807700142c94039800a199a01bc0050e4100b600287c2804f00143f74025800a1cba011c0050e0100860028754803f00143ac4009800a2192003c893000b007c2618003000a00242e08a4f06260574003401f804e0014010801f0012172c2b085bf141217045278025004611a45a1804502b20f943a58315153e0a0c226856e804f007c01080250776001400485cb0ac216fc50485c1149e0fdc00f802314f600e42348b43008a)) (q (ReplayFast.packedGroup 4 0x1c01a83810006012401d40038092001c01a83810002004401180330aea033c20386968003000400b801280030034000802d006e00fc0fe80e6800300340018001002a101c0144003801a001c015800b000600cc203802e800700e40138002800f00340038019003a006c01080310066002c0124021801a001c00c801d000200540104019800e001400c801100821a5423b803c808300640088043019e08242ba853d0a7e135c2d085830692125c0c4842c8033001c443800d02d61d22001c003003100fe0018050806f000c394403180061b2a017c0030d9900b60018856804b000c3c4402180061caa00ec00310a9006e001885e8027000c42d400d8012000c0068189003a00440ab842e801b003400286b2801b000c00e80cf02ae004c0068a348027001c00f87e2800f000c009801b004200b4019800f0e9e1b5c42d87e900be033c0fe820d0a7a293c297855b0e3221e401b80068037003c018802f003612c40128227013500960188013004a00cc129801b0962019c26f81fd0bc601ac3494031801e004c37d801b00e61f92017c01304ae006c0cd82f100821514527865d001e1bea012c0250006004c0078050804b000c00e801b0962026a009c0030026007401284b10036062404d40258026005e001840710c5004e00b8021019e) (ReplayFast.packedGroup 1 0x12003c00680010006001c00280270016033c51a81e304a60a240d888b7032607ca005c6d70daa19643494007803e001a001c0010022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16475 : (runProg 6 (evenMask 217) (s16475,get4 s16475 0) p16475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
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
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h29 h30 h52 h64 h78 h84 h90 h93 h94 h104 h107 h116 h117 h118 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u96 := (R u126 (R u94 (R u78 Z1542 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1546 78) 94) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s16475 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z5682,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R Z7852 u52 52) u116 116),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,(R (R Z2475 u40 40) u64 64),Z4027⟩,⟨⟨(R Z296 u86 86),(R (R Z5849 u117 117) u127 127),(R Z296 u86 86),(R Z296 u86 86)⟩,(R u65 Z1701 65),Z2840,(R Z4708 u127 127)⟩,⟨⟨Z551,(R (R Z6899 u52 52) u116 116),Z551,Z551⟩,(R u104 (R u71 Z2007 71) 104),Z3380,(R (R Z5245 u86 86) u96 96)⟩,⟨⟨Z864,Z7494,Z864,Z864⟩,Z2242,Z3710,(R Z5463 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5715,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1372,(R u121 Z2547 121),(R Z4231 u86 86)⟩,⟨⟨(R u71 Z332 71),Z6728,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1755,(R u121 Z2961 121),Z4802⟩,⟨⟨Z595,Z7003,Z595,Z595⟩,(R u57 Z2089 57),Z3445,(R Z5266 u86 86)⟩,⟨⟨Z961,(R Z7594 u28 28),Z961,Z961⟩,(R u107 Z2274 107),Z3780,(R Z5498 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5749 u117 117) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z2634 u52 52),(R Z4432 u96 96)⟩,⟨⟨(R u1 Z398 1),Z6787,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1820,(R u121 (R u107 Z3060 107) 121),Z4844⟩,⟨⟨(R u7 Z716 7),(R (R Z7170 u52 52) u116 116),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2149,Z3570,(R Z5293 u86 86)⟩,⟨⟨(R (R (R Z1074 u86 86) u93 93) u117 117),(R (R Z7703 u52 52) u116 116),(R (R (R Z1074 u86 86) u93 93) u117 117),(R (R (R Z1074 u86 86) u93 93) u117 117)⟩,Z2306,Z3859,(R (R Z5604 u96 96) u117 117)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5784 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,(R (R Z1604 u96 96) u127 127),Z2731,(R Z4511 u127 127)⟩,⟨⟨Z493,(R (R Z6837 u52 52) u116 116),Z493,Z493⟩,Z1902,(R (R Z3234 u61 61) u64 64),(R Z5210 u86 86)⟩,⟨⟨Z778,(R Z7358 u28 28),Z778,Z778⟩,(R u107 Z2219 107),Z3619,(R Z5436 u96 96)⟩,⟨⟨(R u7 Z1146 7),(R (R Z7774 u52 52) u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u62 Z2362 62),Z3881,(R (R Z5637 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5689 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R u104 Z2485 104),Z4042⟩,⟨⟨(R u71 Z319 71),(R (R Z5859 u117 117) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1723,(R Z2850 u56 56),(R Z4769 u86 86)⟩,⟨⟨Z576,Z6920,Z576,Z576⟩,(R u71 Z2016 71),Z3386,(R Z5250 u86 86)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z7515,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,Z2256,Z3735,Z5468⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5728 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1384,(R (R Z2582 u52 52) u58 58),(R Z4247 u86 86)⟩,⟨⟨(R u7 Z337 7),Z6748,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1760,Z3018,Z4807⟩,⟨⟨(R u78 Z632 78),Z7045,(R u78 Z632 78),(R u78 Z632 78)⟩,(R u121 (R u107 Z2112 107) 121),Z3471,(R Z5271 u86 86)⟩,⟨⟨(R Z968 u84 84),(R (R Z7616 u52 52) u116 116),(R Z968 u84 84),(R Z968 u84 84)⟩,(R u107 Z2278 107),Z3803,(R Z5508 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5766,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R u29 Z1471 29) u30 30) u61 61),Z2657,(R Z4446 u96 96)⟩,⟨⟨(R u65 Z431 65),Z6807,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u104 Z1845 104),(R (R (R Z3094 u28 28) u58 58) u64 64),Z4862⟩,⟨⟨(R u7 Z723 7),(R (R Z7213 u52 52) u116 116),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z2160 u58 58),Z3579,(R Z5298 u86 86)⟩,⟨⟨Z1082,(R (R Z7730 u52 52) u116 116),Z1082,Z1082⟩,(R Z2319 u61 61),Z3863,(R Z5611 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5822 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2743 u61 61),Z4651⟩,⟨⟨(R Z519 u43 43),(R (R Z6854 u52 52) u116 116),(R Z519 u43 43),(R Z519 u43 43)⟩,Z1924,Z3320,(R Z5216 u86 86)⟩,⟨⟨(R Z809 u96 96),(R (R Z7421 u52 52) u116 116),(R Z809 u96 96),(R Z809 u96 96)⟩,(R u107 Z2223 107),Z3647,(R Z5441 u96 96)⟩,⟨⟨(R u71 Z1161 71),Z7800,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2409,Z3886,(R (R Z5642 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5698 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1358,Z2507,(R Z4205 u86 86)⟩,⟨⟨(R u71 Z324 71),(R Z5868 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1741,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z4776 u86 86)⟩,⟨⟨Z580,(R (R Z6969 u52 52) u116 116),Z580,Z580⟩,(R u120 (R u104 Z2062 104) 120),Z3415,(R (R Z5254 u86 86) u117 117)⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z7529 u28 28) u52 52) u116 116),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,Z2260,Z3757,Z5482⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5734 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1391,Z2596,Z4324⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z6756,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,Z1768,(R u57 Z3029 57),(R Z4828 u96 96)⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R (R Z7105 u52 52) u116 116),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,(R u121 (R u107 Z2125 107) 121),Z3515,(R (R Z5276 u86 86) u127 127)⟩,⟨⟨(R u20 Z982 20),(R (R Z7632 u52 52) u116 116),(R u20 Z982 20),(R u20 Z982 20)⟩,Z2283,Z3824,(R Z5592 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5772,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u29 Z1555 29),(R Z2662 u116 116),(R Z4464 u96 96)⟩,⟨⟨(R u26 Z460 26),Z6812,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u104 Z1857 104),(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z4885 u117 117)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2177,Z3594,(R Z5305 u86 86)⟩,⟨⟨(R Z1098 u30 30),(R (R (R Z7746 u28 28) u52 52) u116 116),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R (R Z2342 u110 110) u125 125),Z3873,(R (R Z5616 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5834 u117 117) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u1 Z1672 1),(R u62 Z2780 62),(R Z4670 u127 127)⟩,⟨⟨(R u107 Z529 107),(R (R Z6861 u52 52) u116 116),(R u107 Z529 107),(R u107 Z529 107)⟩,(R u104 Z1963 104),Z3324,(R (R Z5235 u86 86) u96 96)⟩,⟨⟨(R u65 Z843 65),Z7465,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u107 Z2230 107),Z3663,(R Z5450 u117 117)⟩,⟨⟨(R u71 Z1171 71),(R (R Z7817 u52 52) u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u107 Z2434 107),(R Z3983 u86 86),(R (R Z5652 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5709,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1365 u25 25) u28 28),(R u57 Z2522 57),(R Z4227 u86 86)⟩,⟨⟨(R u71 Z328 71),Z6719,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1749,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z4782 u86 86)⟩,⟨⟨Z588,(R (R Z6990 u52 52) u116 116),Z588,Z588⟩,(R u120 (R u104 Z2073 104) 120),Z3425,(R Z5260 u86 86)⟩,⟨⟨(R u20 Z922 20),(R (R Z7576 u52 52) u116 116),(R u20 Z922 20),(R u20 Z922 20)⟩,(R u107 Z2270 107),Z3763,(R Z5490 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5742 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z2612 u116 116) u118 118) u122 122),Z4364⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z6772,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,(R u107 Z1799 107),(R u121 (R u107 Z3047 107) 121),(R Z4836 u96 96)⟩,⟨⟨(R u7 Z707 7),(R (R Z7150 u52 52) u116 116),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2141,Z3564,(R (R Z5288 u86 86) u117 117)⟩,⟨⟨Z1036,(R (R (R Z7650 u28 28) u52 52) u116 116),Z1036,Z1036⟩,Z2294,Z3835,(R Z5598 u96 96)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5777,(R u20 Z160 20),(R u20 Z160 20)⟩,(R (R Z1600 u93 93) u96 96),Z2722,Z4494⟩,⟨⟨(R u78 Z479 78),(R (R Z6827 u52 52) u116 116),(R u78 Z479 78),(R u78 Z479 78)⟩,Z1871,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z4896⟩,⟨⟨Z758,(R (R Z7288 u52 52) u116 116),Z758,Z758⟩,(R (R Z2187 u110 110) u122 122),Z3614,(R (R Z5312 u86 86) u127 127)⟩,⟨⟨(R u7 Z1137 7),(R (R (R Z7757 u28 28) u52 52) u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u62 Z2351 62),Z3877,(R (R Z5631 u96 96) u127 127)⟩⟩,⟨⟨⟨Z247,(R Z5842 u127 127),Z247,Z247⟩,(R u65 Z1694 65),(R u62 Z2792 62),(R Z4691 u127 127)⟩,⟨⟨Z546,(R (R Z6872 u52 52) u116 116),Z546,Z546⟩,(R u7 Z1993 7),Z3372,(R (R Z5240 u86 86) u96 96)⟩,⟨⟨(R u65 Z853 65),(R (R Z7484 u52 52) u116 116),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u107 Z2238 107),Z3675,Z5456⟩,⟨⟨Z1182,(R (R Z7832 u52 52) u116 116),Z1182,Z1182⟩,Z2455,Z4010,Z5664⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5683 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u121 Z1276 121),(R Z2477 u64 64),Z4030⟩,⟨⟨(R u7 Z306 7),(R Z5852 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u65 Z1704 65),Z2842,(R Z4716 u117 117)⟩,⟨⟨Z553,Z6905,Z553,Z553⟩,(R u104 (R u71 Z2010 71) 104),Z3382,(R (R (R Z5246 u86 86) u96 96) u127 127)⟩,⟨⟨(R u26 Z873 26),(R (R Z7499 u52 52) u116 116),(R u26 Z873 26),(R u26 Z873 26)⟩,Z2253,Z3713,Z5465⟩⟩,⟨⟨⟨Z35,(R Z5716 u127 127),Z35,Z35⟩,Z1373,(R u121 Z2548 121),(R Z4235 u86 86)⟩,⟨⟨(R u71 Z333 71),(R (R Z6729 u52 52) u116 116),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1756,(R u121 Z2962 121),Z4803⟩,⟨⟨Z599,(R (R Z7020 u52 52) u116 116),Z599,Z599⟩,(R u57 Z2091 57),Z3446,(R (R Z5267 u86 86) u127 127)⟩,⟨⟨(R Z964 u84 84),(R (R (R Z7595 u28 28) u52 52) u116 116),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u107 Z2275 107),Z3783,(R Z5499 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5752 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u29 Z1461 29),(R Z2635 u52 52),(R Z4439 u96 96)⟩,⟨⟨(R u1 Z405 1),(R (R Z6791 u52 52) u116 116),(R u1 Z405 1),(R u1 Z405 1)⟩,Z1822,Z3071,(R Z4845 u117 117)⟩,⟨⟨(R u7 Z719 7),(R (R Z7172 u52 52) u116 116),(R u7 Z719 7),(R u7 Z719 7)⟩,Z2151,Z3572,(R (R Z5294 u86 86) u117 117)⟩,⟨⟨Z1077,(R (R Z7710 u52 52) u116 116),Z1077,Z1077⟩,Z2310,Z3860,(R Z5606 u96 96)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z5785 u117 117) u127 127),(R Z191 u84 84),(R Z191 u84 84)⟩,Z1614,Z2735,Z4562⟩,⟨⟨Z514,(R Z6841 u28 28),Z514,Z514⟩,Z1919,(R (R Z3235 u61 61) u64 64),(R Z5211 u86 86)⟩,⟨⟨(R Z779 u14 14),(R Z7359 u28 28),(R Z779 u14 14),(R Z779 u14 14)⟩,(R u107 Z2220 107),Z3620,(R Z5437 u96 96)⟩,⟨⟨(R u7 Z1148 7),(R (R Z7780 u52 52) u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u62 Z2365 62),Z3882,(R Z5638 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5692 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R u104 Z2489 104),(R Z4046 u127 127)⟩,⟨⟨(R u71 Z320 71),(R Z5862 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1724,(R u120 Z2858 120),(R (R Z4771 u86 86) u96 96)⟩,⟨⟨Z577,Z6926,Z577,Z577⟩,(R u71 Z2018 71),Z3388,(R Z5251 u86 86)⟩,⟨⟨(R u26 Z882 26),(R (R Z7520 u52 52) u116 116),(R u26 Z882 26),(R u26 Z882 26)⟩,Z2257,Z3739,(R Z5469 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5730,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1388,(R (R Z2584 u52 52) u58 58),(R Z4248 u86 86)⟩,⟨⟨(R u7 Z339 7),Z6749,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1761,(R u57 Z3019 57),(R Z4809 u117 117)⟩,⟨⟨(R Z651 u93 93),(R (R Z7051 u52 52) u116 116),(R Z651 u93 93),(R Z651 u93 93)⟩,(R u121 Z2115 121),Z3472,(R Z5272 u86 86)⟩,⟨⟨(R u20 Z971 20),(R (R Z7621 u52 52) u116 116),(R u20 Z971 20),(R u20 Z971 20)⟩,Z2279,Z3805,(R Z5588 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5767 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z2659,(R Z4448 u96 96)⟩,⟨⟨Z436,(R Z6808 u28 28),Z436,Z436⟩,Z1848,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4863⟩,⟨⟨(R u7 Z725 7),(R (R Z7225 u52 52) u116 116),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z2162 u58 58),Z3589,(R (R Z5299 u86 86) u117 117)⟩,⟨⟨Z1086,(R Z7737 u28 28),Z1086,Z1086⟩,(R Z2320 u61 61),Z3864,(R Z5612 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5830,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u1 Z1663 1),(R Z2744 u61 61),Z4654⟩,⟨⟨Z522,Z6856,Z522,Z522⟩,(R Z1945 u40 40),Z3321,(R (R Z5218 u86 86) u117 117)⟩,⟨⟨(R u1 Z823 1),(R (R Z7442 u52 52) u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u107 Z2224 107),Z3651,Z5444⟩,⟨⟨(R u71 Z1163 71),(R (R Z7806 u52 52) u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2411,Z3895,(R Z5645 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5701 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1362 u25 25) u28 28),(R u57 Z2509 57),(R Z4206 u86 86)⟩,⟨⟨(R u71 Z325 71),(R (R Z5871 u117 117) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1743,(R u57 Z2939 57),(R Z4778 u86 86)⟩,⟨⟨Z582,(R Z6972 u28 28),Z582,Z582⟩,(R u120 (R u104 Z2068 104) 120),Z3417,(R Z5256 u86 86)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z7550 u52 52) u116 116),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2261,Z3759,(R Z5484 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5736,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1392,(R (R (R Z2607 u116 116) u118 118) u122 122),Z4332⟩,⟨⟨(R u71 Z366 71),Z6757,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1771,(R u57 Z3031 57),(R Z4832 u96 96)⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R (R Z7116 u52 52) u116 116),(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,(R u121 Z2126 121),Z3530,(R Z5285 u86 86)⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R Z7641 u52 52) u116 116),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,Z2284,Z3825,(R Z5593 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5773 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u29 Z1557 29),(R Z2663 u116 116),(R (R Z4467 u96 96) u127 127)⟩,⟨⟨(R Z462 u14 14),(R (R Z6816 u52 52) u116 116),(R Z462 u14 14),(R Z462 u14 14)⟩,Z1859,(R (R Z3120 u122 122) u128 128),(R Z4888 u127 127)⟩,⟨⟨(R u71 Z746 71),Z7269,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z2183 u110 110) u122 122),Z3595,(R (R Z5306 u86 86) u127 127)⟩,⟨⟨(R Z1101 u30 30),(R Z7751 u28 28),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R (R Z2344 u110 110) u125 125),Z3874,(R Z5625 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5837 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u1 Z1674 1),(R u62 Z2781 62),(R Z4671 u127 127)⟩,⟨⟨(R u107 Z535 107),Z6863,(R u107 Z535 107),(R u107 Z535 107)⟩,(R (R Z1975 u110 110) u118 118),Z3333,(R (R Z5236 u86 86) u96 96)⟩,⟨⟨(R u65 Z845 65),(R (R Z7466 u52 52) u116 116),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u107 Z2233 107),Z3666,Z5452⟩,⟨⟨(R u71 Z1172 71),Z7827,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u107 Z2440 107),Z3990,Z5657⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5710,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1368,(R u121 Z2535 121),(R Z4228 u86 86)⟩,⟨⟨(R u71 Z329 71),Z6720,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1750,(R u121 Z2955 121),(R (R Z4783 u86 86) u127 127)⟩,⟨⟨Z591,(R Z6995 u28 28),Z591,Z591⟩,(R u120 (R u104 Z2075 104) 120),Z3427,(R Z5261 u86 86)⟩,⟨⟨(R u20 Z926 20),(R Z7578 u28 28),(R u20 Z926 20),(R u20 Z926 20)⟩,(R u107 Z2271 107),Z3764,Z5492⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5745,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1442 u84 84) u90 90) u96 96),Z2613,(R Z4367 u127 127)⟩,⟨⟨(R u1 Z389 1),Z6773,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u107 Z1805 107),(R u121 Z3048 121),(R (R Z4837 u96 96) u127 127)⟩,⟨⟨(R u7 Z710 7),(R (R Z7156 u52 52) u116 116),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2143,Z3566,(R Z5290 u86 86)⟩,⟨⟨(R u29 Z1041 29),(R (R Z7665 u52 52) u116 116),(R u29 Z1041 29),(R u29 Z1041 29)⟩,Z2295,Z3837,(R Z5600 u96 96)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5778 u127 127),(R u20 Z161 20),(R u20 Z161 20)⟩,(R (R (R Z1601 u93 93) u96 96) u127 127),Z2723,(R Z4498 u117 117)⟩,⟨⟨Z481,(R Z6829 u28 28),Z481,Z481⟩,Z1879,Z3231,(R Z4897 u127 127)⟩,⟨⟨Z768,(R (R Z7290 u52 52) u116 116),Z768,Z768⟩,(R (R Z2188 u110 110) u122 122),Z3615,(R Z5432 u96 96)⟩,⟨⟨(R u7 Z1139 7),(R (R (R Z7764 u28 28) u52 52) u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u62 Z2354 62),Z3878,(R Z5632 u96 96)⟩⟩,⟨⟨⟨(R Z269 u14 14),Z5845,(R Z269 u14 14),(R Z269 u14 14)⟩,(R u65 Z1695 65),Z2825,(R Z4695 u117 117)⟩,⟨⟨Z547,(R (R Z6879 u52 52) u116 116),Z547,Z547⟩,(R u7 Z1995 7),Z3373,(R (R Z5241 u86 86) u96 96)⟩,⟨⟨(R u65 Z854 65),(R (R Z7486 u52 52) u116 116),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u107 Z2239 107),Z3703,Z5457⟩,⟨⟨(R u20 Z1187 20),(R (R Z7838 u52 52) u116 116),(R u20 Z1187 20),(R u20 Z1187 20)⟩,Z2458,Z4018,Z5667⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5686 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u121 Z1277 121),(R (R Z2479 u40 40) u64 64),(R Z4035 u117 117)⟩,⟨⟨(R u7 Z317 7),Z5855,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1706,Z2843,(R (R Z4719 u117 117) u127 127)⟩,⟨⟨Z557,Z6908,Z557,Z557⟩,(R u104 (R u71 Z2012 71) 104),Z3384,(R Z5247 u86 86)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R Z7510 u52 52) u116 116),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,Z2254,Z3715,Z5466⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5725,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1375,Z2560,(R (R Z4240 u86 86) u117 117)⟩,⟨⟨(R u7 Z335 7),Z6741,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1757,(R u121 Z2963 121),Z4805⟩,⟨⟨(R Z621 u14 14),(R (R Z7032 u52 52) u116 116),(R Z621 u14 14),(R Z621 u14 14)⟩,(R u57 Z2093 57),Z3469,(R Z5269 u86 86)⟩,⟨⟨(R Z966 u84 84),(R (R Z7603 u52 52) u116 116),(R Z966 u84 84),(R Z966 u84 84)⟩,(R u107 Z2276 107),Z3787,(R Z5504 u117 117)⟩⟩,⟨⟨⟨Z88,Z5761,Z88,Z88⟩,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z2652,(R Z4443 u96 96)⟩,⟨⟨(R u65 Z415 65),(R Z6796 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1827,(R (R (R Z3092 u52 52) u58 58) u64 64),Z4847⟩,⟨⟨(R u7 Z720 7),(R (R Z7200 u52 52) u116 116),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z2157 u58 58),Z3574,(R Z5296 u86 86)⟩,⟨⟨Z1079,(R (R Z7716 u52 52) u116 116),Z1079,Z1079⟩,(R Z2316 u61 61),Z3861,(R Z5609 u96 96)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z5788 u127 127),(R Z192 u84 84),(R Z192 u84 84)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2740 u61 61),Z4570⟩,⟨⟨(R Z515 u43 43),(R (R (R Z6846 u28 28) u52 52) u116 116),(R Z515 u43 43),(R Z515 u43 43)⟩,(R Z1920 u117 117),Z3318,(R Z5212 u86 86)⟩,⟨⟨(R Z780 u14 14),(R (R (R Z7360 u28 28) u52 52) u116 116),(R Z780 u14 14),(R Z780 u14 14)⟩,(R u107 Z2221 107),Z3644,(R Z5438 u96 96)⟩,⟨⟨(R u7 Z1149 7),(R (R Z7792 u52 52) u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2401,Z3883,(R (R Z5639 u96 96) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5694 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u104 Z2498 104),(R Z4195 u86 86)⟩,⟨⟨(R u71 Z321 71),(R Z5864 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1726,(R (R Z2877 u117 117) u127 127),(R Z4772 u86 86)⟩,⟨⟨Z578,Z6950,Z578,Z578⟩,(R u71 Z2023 71),Z3390,(R Z5252 u86 86)⟩,⟨⟨(R u26 Z884 26),(R Z7522 u28 28),(R u26 Z884 26),(R u26 Z884 26)⟩,Z2258,Z3754,Z5471⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5731 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1389,(R Z2585 u58 58),(R (R Z4251 u86 86) u127 127)⟩,⟨⟨(R u7 Z342 7),Z6751,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1762,(R u57 Z3020 57),(R Z4812 u127 127)⟩,⟨⟨(R u94 (R u78 Z681 78) 94),Z7074,(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,(R u121 (R u107 Z2121 107) 121),Z3509,(R (R Z5273 u86 86) u117 117)⟩,⟨⟨(R u20 Z973 20),(R (R Z7628 u52 52) u116 116),(R u20 Z973 20),(R u20 Z973 20)⟩,Z2280,Z3806,(R Z5590 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5768,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1553,(R Z2660 u116 116),(R (R Z4455 u96 96) u117 117)⟩,⟨⟨Z440,Z6810,Z440,Z440⟩,(R u104 Z1851 104),Z3107,(R Z4864 u117 117)⟩,⟨⟨(R u71 Z740 71),Z7240,(R u71 Z740 71),(R u71 Z740 71)⟩,Z2164,Z3591,(R Z5301 u86 86)⟩,⟨⟨Z1088,(R (R (R Z7739 u28 28) u52 52) u116 116),Z1088,Z1088⟩,Z2336,Z3866,(R (R Z5613 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5831 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u1 Z1666 1),(R Z2745 u61 61),(R Z4659 u117 117)⟩,⟨⟨(R u107 Z523 107),Z6857,(R u107 Z523 107),(R u107 Z523 107)⟩,(R u104 Z1951 104),Z3322,(R Z5220 u86 86)⟩,⟨⟨(R u1 Z827 1),(R Z7450 u28 28),(R u1 Z827 1),(R u1 Z827 1)⟩,(R u107 Z2225 107),Z3656,Z5447⟩,⟨⟨(R u71 Z1165 71),(R (R Z7813 u52 52) u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2423 u43 43),Z3955,(R (R Z5646 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5704 u117 117) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1363 u25 25) u28 28),(R u57 Z2512 57),(R Z4215 u86 86)⟩,⟨⟨(R u71 Z326 71),Z6714,(R u71 Z326 71),(R u71 Z326 71)⟩,Z1744,(R u57 Z2940 57),(R Z4779 u86 86)⟩,⟨⟨Z584,Z6973,Z584,Z584⟩,(R u120 (R u104 Z2070 104) 120),Z3422,(R (R Z5257 u86 86) u127 127)⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R (R Z7562 u52 52) u116 116),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,Z2262,Z3760,Z5488⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5737 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1393,(R (R (R Z2608 u116 116) u118 118) u122 122),Z4344⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z6758,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,Z1788,(R u57 Z3033 57),(R Z4833 u96 96)⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R (R Z7126 u52 52) u116 116),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,(R u121 Z2128 121),Z3531,(R Z5286 u86 86)⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z7643 u28 28),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,Z2285,Z3830,(R Z5596 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5774,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1560,(R Z2664 u116 116),Z4474⟩,⟨⟨Z470,Z6822,Z470,Z470⟩,(R u104 Z1862 104),(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z4890 u117 117)⟩,⟨⟨(R u71 Z748 71),(R (R Z7270 u52 52) u116 116),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z2185 u110 110) u122 122),Z3596,(R (R Z5308 u86 86) u117 117)⟩,⟨⟨Z1129,(R (R (R Z7752 u28 28) u52 52) u116 116),Z1129,Z1129⟩,(R (R Z2345 u110 110) u125 125),Z3875,(R Z5626 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5839 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u65 Z1689 65),(R u62 Z2789 62),Z4674⟩,⟨⟨(R u107 Z538 107),Z6865,(R u107 Z538 107),(R u107 Z538 107)⟩,(R u7 Z1990 7),Z3339,(R (R Z5237 u86 86) u96 96)⟩,⟨⟨(R u65 Z847 65),(R (R Z7472 u52 52) u116 116),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u107 Z2236 107),Z3668,(R Z5453 u127 127)⟩,⟨⟨(R u71 Z1174 71),(R (R Z7828 u52 52) u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2451 u127 127),(R Z3998 u96 96),(R Z5659 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5711,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1369,(R u121 Z2541 121),(R Z4229 u86 86)⟩,⟨⟨(R u71 Z330 71),Z6723,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1752,(R u121 Z2956 121),(R Z4800 u96 96)⟩,⟨⟨Z592,(R Z6998 u28 28),Z592,Z592⟩,(R u104 Z2078 104),Z3430,(R Z5262 u86 86)⟩,⟨⟨Z928,Z7581,Z928,Z928⟩,(R u107 Z2272 107),Z3776,(R Z5493 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5746 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1443 u90 90) u96 96),Z2632,(R Z4422 u96 96)⟩,⟨⟨(R u1 Z392 1),(R (R Z6777 u52 52) u116 116),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1814,(R u121 (R u107 Z3058 107) 121),Z4838⟩,⟨⟨(R u7 Z713 7),(R (R Z7161 u52 52) u116 116),(R u7 Z713 7),(R u7 Z713 7)⟩,Z2145,Z3568,(R (R Z5291 u86 86) u127 127)⟩,⟨⟨(R (R Z1072 u86 86) u117 117),(R (R Z7683 u52 52) u116 116),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,Z2297,Z3854,(R Z5601 u96 96)⟩⟩,⟨⟨⟨Z182,Z5781,Z182,Z182⟩,(R (R (R Z1602 u93 93) u96 96) u127 127),Z2726,Z4506⟩,⟨⟨(R u78 Z484 78),Z6831,(R u78 Z484 78),(R u78 Z484 78)⟩,Z1893,(R (R Z3232 u61 61) u64 64),(R Z4903 u127 127)⟩,⟨⟨Z776,(R (R Z7292 u52 52) u116 116),Z776,Z776⟩,(R u107 Z2216 107),Z3616,(R Z5433 u96 96)⟩,⟨⟨(R u7 Z1141 7),(R (R (R Z7766 u28 28) u52 52) u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u62 Z2356 62),Z3879,(R (R Z5634 u96 96) u117 117)⟩⟩,⟨⟨⟨(R Z271 u14 14),(R Z5846 u127 127),(R Z271 u14 14),(R Z271 u14 14)⟩,(R u65 Z1698 65),Z2836,(R Z4696 u117 117)⟩,⟨⟨Z548,(R (R Z6881 u52 52) u116 116),Z548,Z548⟩,(R u7 Z1996 7),Z3375,(R (R Z5242 u86 86) u96 96)⟩,⟨⟨(R u65 Z856 65),(R (R Z7488 u52 52) u116 116),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u107 Z2240 107),Z3707,Z5458⟩,⟨⟨(R u20 Z1193 20),(R (R Z7849 u52 52) u116 116),(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2461,Z4022,(R Z5668 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5688,(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z2480 u40 40) u64 64),(R Z4036 u117 117)⟩,⟨⟨(R u71 Z318 71),(R Z5856 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1712,(R Z2848 u56 56),(R Z4732 u127 127)⟩,⟨⟨Z575,(R (R Z6915 u52 52) u116 116),Z575,Z575⟩,(R u104 (R u71 Z2013 71) 104),Z3385,(R Z5248 u86 86)⟩,⟨⟨(R u20 Z877 20),(R Z7512 u28 28),(R u20 Z877 20),(R u20 Z877 20)⟩,Z2255,Z3733,Z5467⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5726,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1376,(R (R Z2581 u52 52) u58 58),(R Z4246 u86 86)⟩,⟨⟨(R u7 Z336 7),(R (R Z6746 u52 52) u116 116),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1758,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4806⟩,⟨⟨(R u78 Z629 78),(R (R Z7036 u52 52) u116 116),(R u78 Z629 78),(R u78 Z629 78)⟩,(R Z2105 u43 43),Z3470,(R Z5270 u86 86)⟩,⟨⟨(R Z967 u84 84),(R (R Z7610 u52 52) u116 116),(R Z967 u84 84),(R Z967 u84 84)⟩,(R u107 Z2277 107),Z3801,(R (R Z5505 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5762,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z2655,(R Z4444 u96 96)⟩,⟨⟨(R u65 Z424 65),(R (R Z6804 u52 52) u116 116),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1844 u40 40) u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4848 u127 127)⟩,⟨⟨(R u7 Z722 7),Z7202,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z2159 u58 58),Z3575,(R (R Z5297 u86 86) u127 127)⟩,⟨⟨Z1080,(R (R Z7728 u52 52) u116 116),Z1080,Z1080⟩,(R Z2318 u61 61),Z3862,(R Z5610 u96 96)⟩⟩,⟨⟨⟨Z194,Z5821,Z194,Z194⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2741 u61 61),Z4582⟩,⟨⟨(R Z518 u43 43),Z6849,(R Z518 u43 43),(R Z518 u43 43)⟩,(R Z1923 u117 117),Z3319,(R Z5214 u86 86)⟩,⟨⟨(R u78 Z797 78),Z7364,(R u78 Z797 78),(R u78 Z797 78)⟩,(R u107 Z2222 107),Z3645,(R (R Z5439 u96 96) u117 117)⟩,⟨⟨(R u71 Z1158 71),(R (R Z7794 u52 52) u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2404,Z3885,(R Z5641 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5697 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1341,(R (R Z2503 u110 110) u128 128),(R (R Z4203 u86 86) u96 96)⟩,⟨⟨(R u71 Z322 71),(R (R Z5865 u117 117) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1729,(R u120 (R u104 Z2914 104) 120),(R Z4774 u86 86)⟩,⟨⟨Z579,Z6965,Z579,Z579⟩,(R u120 (R u104 Z2059 104) 120),Z3412,(R Z5253 u86 86)⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z7524 u28 28),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,Z2259,Z3756,(R Z5472 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5732,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1390,(R (R Z2586 u52 52) u58 58),(R Z4319 u96 96)⟩,⟨⟨(R u71 Z361 71),Z6752,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1763,(R u57 Z3022 57),(R Z4826 u96 96)⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R (R Z7080 u52 52) u116 116),(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,(R u121 (R u107 Z2123 107) 121),Z3512,(R Z5275 u86 86)⟩,⟨⟨(R u20 Z976 20),(R (R Z7630 u52 52) u116 116),(R u20 Z976 20),(R u20 Z976 20)⟩,Z2281,Z3823,(R Z5591 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5770 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u29 Z1554 29),(R Z2661 u116 116),(R Z4462 u96 96)⟩,⟨⟨(R u26 Z456 26),Z6811,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u104 Z1855 104),(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z4867 u127 127)⟩,⟨⟨(R u71 Z742 71),(R Z7254 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2166,Z3593,(R (R Z5302 u86 86) u127 127)⟩,⟨⟨Z1089,(R Z7745 u28 28),Z1089,Z1089⟩,Z2339,Z3868,(R Z5615 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5833 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u1 Z1668 1),(R u62 Z2777 62),Z4666⟩,⟨⟨Z525,Z6860,Z525,Z525⟩,(R u104 Z1954 104),Z3323,(R (R Z5221 u86 86) u127 127)⟩,⟨⟨(R u65 Z840 65),Z7460,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u107 Z2226 107),Z3661,Z5449⟩,⟨⟨(R u71 Z1169 71),(R (R Z7815 u52 52) u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u107 Z2428 107),(R Z3982 u86 86),(R (R Z5648 u96 96) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5707 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1364 u25 25) u28 28),(R u57 Z2518 57),(R Z4216 u86 86)⟩,⟨⟨(R u71 Z327 71),Z6718,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1746,(R u57 Z2945 57),(R (R Z4780 u86 86) u117 117)⟩,⟨⟨Z585,Z6979,Z585,Z585⟩,(R u120 (R u104 Z2072 104) 120),Z3424,(R Z5258 u86 86)⟩,⟨⟨Z917,(R (R Z7566 u52 52) u116 116),Z917,Z917⟩,(R u107 Z2269 107),Z3762,Z5489⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5739 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1430,(R (R Z2611 u118 118) u122 122),Z4362⟩,⟨⟨(R u71 Z368 71),(R (R Z6762 u52 52) u116 116),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1791 u43 43),(R u121 Z3046 121),(R (R Z4834 u96 96) u117 117)⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R (R Z7135 u28 28) u52 52) u116 116),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,Z2136,Z3563,(R Z5287 u86 86)⟩,⟨⟨(R u29 Z1032 29),(R Z7648 u28 28),(R u29 Z1032 29),(R u29 Z1032 29)⟩,Z2287,Z3833,(R (R Z5597 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z5775 u117 117),(R u20 Z158 20),(R u20 Z158 20)⟩,(R u29 Z1566 29),Z2720,Z4486⟩,⟨⟨(R u78 Z473 78),Z6823,(R u78 Z473 78),(R u78 Z473 78)⟩,(R Z1868 u116 116),(R u62 Z3191 62),(R Z4893 u127 127)⟩,⟨⟨(R u71 Z749 71),(R (R Z7276 u52 52) u116 116),(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z2186 u122 122),Z3613,(R (R (R Z5309 u86 86) u117 117) u127 127)⟩,⟨⟨(R u7 Z1135 7),(R Z7756 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2346 u110 110) u125 125),Z3876,(R Z5630 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5841,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u65 Z1692 65),(R u62 Z2790 62),Z4675⟩,⟨⟨Z540,(R (R Z6867 u52 52) u116 116),Z540,Z540⟩,(R u7 Z1992 7),Z3341,(R (R Z5239 u86 86) u96 96)⟩,⟨⟨(R u65 Z851 65),(R (R Z7477 u52 52) u116 116),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u107 Z2237 107),Z3670,Z5454⟩,⟨⟨(R u71 Z1175 71),(R (R Z7830 u52 52) u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2454,Z4004,(R Z5662 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5713 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1370,(R u121 Z2542 121),(R Z4230 u86 86)⟩,⟨⟨(R u71 Z331 71),Z6724,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1754,(R u121 Z2957 121),Z4801⟩,⟨⟨Z594,(R (R (R Z6999 u28 28) u52 52) u116 116),Z594,Z594⟩,Z2083,Z3443,(R (R Z5264 u86 86) u117 117)⟩,⟨⟨Z958,(R (R Z7586 u52 52) u116 116),Z958,Z958⟩,(R u107 Z2273 107),Z3778,(R Z5495 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5748 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1445 u84 84) u96 96),Z2633,(R Z4424 u96 96)⟩,⟨⟨(R u1 Z396 1),Z6786,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1818,(R u121 Z3059 121),Z4842⟩,⟨⟨(R u7 Z714 7),(R (R Z7168 u52 52) u116 116),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2147,Z3569,(R Z5292 u86 86)⟩,⟨⟨(R (R (R Z1073 u86 86) u93 93) u117 117),(R (R (R Z7695 u28 28) u52 52) u116 116),(R (R (R Z1073 u86 86) u93 93) u117 117),(R (R (R Z1073 u86 86) u93 93) u117 117)⟩,Z2302,Z3858,(R Z5602 u96 96)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5782 u127 127),(R Z188 u84 84),(R Z188 u84 84)⟩,(R (R (R Z1603 u93 93) u96 96) u127 127),Z2729,(R Z4510 u127 127)⟩,⟨⟨(R Z490 u90 90),Z6832,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1894,(R (R Z3233 u61 61) u64 64),(R (R Z5209 u86 86) u96 96)⟩,⟨⟨Z777,(R Z7356 u28 28),Z777,Z777⟩,(R u107 Z2217 107),Z3618,(R Z5435 u96 96)⟩,⟨⟨(R u7 Z1143 7),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u62 Z2360 62),Z3880,(R Z5636 u96 96)⟩⟩,⟨⟨⟨(R u78 Z291 78),(R Z5848 u117 117),(R u78 Z291 78),(R u78 Z291 78)⟩,(R u65 Z1700 65),Z2839,Z4702⟩,⟨⟨Z550,(R (R Z6883 u52 52) u116 116),Z550,Z550⟩,(R u7 Z1997 7),Z3376,(R (R (R Z5243 u86 86) u96 96) u117 117)⟩,⟨⟨Z859,(R Z7491 u28 28),Z859,Z859⟩,(R u107 Z2241 107),Z3708,(R Z5460 u117 117)⟩,⟨⟨(R u20 Z1199 20),(R (R Z7851 u52 52) u116 116),(R u20 Z1199 20),(R u20 Z1199 20)⟩,Z2467,Z4026,(R Z5671 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16475 ok16475)
