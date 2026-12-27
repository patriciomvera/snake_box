import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s38812 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 127555698294832) (lf 57349)) (node (lf 12013838499) (lf 9150566931048665137180) (lf 12013838499) (lf 12013838499)) (node (lf 55530236715075) (lf 981896876067078220) (lf 55530236715075) (lf 55530236715075)) (node (lf 1630361895557480490) (lf 7969669061156398088212) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 80999653353768227677749252) (lf 136347495235595) (lf 7969930297422576746566) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 1035947767908483112) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249052440094493458500) (lf 891794094777597960) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1693419988264583256) (lf 8191264177221939052564) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14161207443) (lf 1035933474257109003) (lf 14161207443) (lf 14161207443)) (node (lf 105564995944592) (lf 100060390408244) (lf 105564995944592) (lf 105564995944592)) (node (lf 14497235092) (lf 936839987327189000) (lf 14497235092) (lf 14497235092)) (node (lf 3440925) (lf 1044942875756363798) (lf 3440925) (lf 3440925))) (node (node (lf 51129237020685) (lf 864776894657396764) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581245) (lf 1035927976699150390) (lf 1581245) (lf 1581245)) (node (lf 140752388292768) (lf 5903624713299868942348) (lf 140752388292768) (lf 140752388292768)) (node (lf 3293511) (lf 7969759141945038684196) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597575) (lf 3441023) (lf 1071984266475061296) (lf 1597575)) (node (lf 55528894341157) (lf 94565113888808) (lf 55528894341157) (lf 55528894341157)) (node (lf 56629748359235) (lf 1117019159478976598) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407076245678) (lf 6051252713483388846100) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 385055) (lf 1035922479140667403) (lf 385055) (lf 385055)) (node (lf 130304007577741) (lf 1035922479140732972) (lf 130304007577741) (lf 130304007577741)) (node (lf 936861435992506508) (lf 891795194289242120) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17181802684) (lf 6051252714582900473878) (lf 17181802684) (lf 17181802684))) (node (node (lf 3691241495) (lf 126450682888199) (lf 3691241495) (lf 3691241495)) (node (lf 1387172460461588500) (lf 5771952180) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 5973401673) (lf 909823886718533640) (lf 5973401673) (lf 5973401673)) (node (lf 3375401) (lf 7453250302382673575962) (lf 3375401) (lf 3375401))) (node (node (lf 720662262378037388) (lf 8486276978811053899804) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691372719) (lf 1116998268757803072) (lf 106115691372719) (lf 106115691372719)) (node (lf 55531981545509) (lf 7010456379322219577356) (lf 55531981545509) (lf 55531981545509)) (node (lf 3342673) (lf 7969876235535350530084) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483200005) (lf 85766739034123) (lf 972888582535184458) (lf 2483200005)) (node (lf 56628003282983) (lf 981884780365135912) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120453641) (lf 792710508083281932) (lf 44535120453641) (lf 44535120453641)) (node (lf 811091) (lf 7969732111551181389844) (lf 811091) (lf 811091))) (node (node (lf 7600842271574581133446) (lf 126450682724363) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 8486367059599694495788) (lf 4228243495) (lf 4228243495)) (node (lf 16040730831) (lf 972862187813158920) (lf 16040730831) (lf 16040730831)) (node (lf 3482023) (lf 7305649325995941199894) (lf 3482023) (lf 3482023))) (node (node (lf 5972959253) (lf 1117004865827602443) (lf 5972959253) (lf 5972959253)) (node (lf 101717107859607) (lf 136347495612468) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287405265141786) (lf 891817184522125320) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178801) (lf 1044926383752790048) (lf 3178801) (lf 3178801))) (node (node (lf 10805829787) (lf 819740899860201500) (lf 10805829787) (lf 10805829787)) (node (lf 106115691323553) (lf 1026926275271098432) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 7453277316283856453644) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 909828290939273254) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 4832165895) (lf 7969885260326791331908) (lf 1630343)) (node (lf 26940786663433) (lf 125351037042728) (lf 26940786663433) (lf 26940786663433)) (node (lf 8043708269824413548682) (lf 891789696731021320) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121147495) (lf 972878684514615316) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027071633) (lf 1035927976698888203) (lf 14027071633) (lf 14027071633)) (node (lf 3288719401) (lf 981879282807259180) (lf 3288719401) (lf 3288719401)) (node (lf 1728595) (lf 765702099425329160) (lf 1728595) (lf 1728595)) (node (lf 3244303) (lf 7969786155846221561878) (lf 3244303) (lf 3244303))) (node (node (lf 10537361555) (lf 1117012562409111563) (lf 10537361555) (lf 10537361555)) (node (lf 136352328261814) (lf 864791191127326774) (lf 136352328261814) (lf 136352328261814)) (node (lf 12913148743045081579550) (lf 127556636950536) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3277119) (lf 7674737335355692335136) (lf 3277119) (lf 3277119))) (node (node (lf 10805829789) (lf 1035913683047874588) (lf 10805829789) (lf 10805829789)) (node (lf 4765294659) (lf 1026940568519524424) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 7969930265536739541004) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3285391) (lf 7969786166841337839658) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286739) (lf 3187075) (lf 7674728336952530599984) (lf 286739)) (node (lf 15235080355) (lf 1035913683316555804) (lf 15235080355) (lf 15235080355)) (node (lf 97926681079912863791333380) (lf 9150611993433217990732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307430383788) (lf 6051225691885624573972) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 112710479126669) (lf 94567328546860) (lf 8191327255104513048646) (lf 112710479126669)) (node (lf 1351106279510458404) (lf 125351439925288) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12249052440094493409292) (lf 999880487445102600) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 141303956185273) (lf 1044949472692011028) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1220629) (lf 112155286896647) (lf 1220629) (lf 1220629)) (node (lf 3557187603) (lf 1026920777309929524) (lf 3557187603) (lf 3557187603)) (node (lf 52232775721031) (lf 792726996127137800) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178785) (lf 1044943975268007958) (lf 3178785) (lf 3178785))) (node (node (lf 10478164980977407000588) (lf 981870486713860124) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559197) (lf 981884781439172662) (lf 12953559197) (lf 12953559197)) (node (lf 6913040483) (lf 5682272791614206427148) (lf 6913040483) (lf 6913040483)) (node (lf 3162443) (lf 7674638258362913259556) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335443) (lf 9060024331) (lf 936856486981271620) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 4832264232) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687883331) (lf 9150612001129799385178) (lf 56630687883331) (lf 56630687883331)) (node (lf 7449747505) (lf 7010483405318030360596) (lf 7449747505) (lf 7449747505))) (node (node (lf 1302673) (lf 1116987273641295883) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488486564) (lf 819749695013699628) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465227) (lf 999881586956746760) (lf 5436465227) (lf 5436465227)) (node (lf 210014640521278) (lf 7010483406417541988374) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 819742003734659206) (lf 9060565064) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638307581975) (lf 7114129460) (lf 34638307581975) (lf 34638307581975)) (node (lf 2040025) (lf 127555160375304) (lf 2040025) (lf 2040025)) (node (lf 3522857) (lf 936849887898239002) (lf 3522857) (lf 3522857))) (node (node (lf 846764701413179532) (lf 864776894657495068) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 864796144030826654) (lf 8486421113790339317824) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1603345245796859940) (lf 7010483400919983849484) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3490135) (lf 7969930278730879074340) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221601413) (lf 1026906483658555399) (lf 127557308973136) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 1116992771199516712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166948361) (lf 1071953476190060592) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023651) (lf 7674593213570546450452) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 9329000500) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 94563771940908) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 747685501624123400) (lf 14966972615) (lf 14966972615)) (node (lf 3178761) (lf 1044925283570057238) (lf 3178761) (lf 3178761))) (node (node (lf 1261056276323024916) (lf 125353386082390) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 105015642742935) (lf 1117012562409111604) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060489244874) (lf 1071961172301299720) (lf 122060489244874) (lf 122060489244874)) (node (lf 3277107) (lf 882806692772347936) (lf 3277107) (lf 3277107))) (node (node (lf 10671579287) (lf 9150404801462079504412) (lf 10671579287) (lf 10671579287)) (node (lf 106115557105825) (lf 1116998268758081600) (lf 106115557105825) (lf 106115557105825)) (node (lf 65427854647335) (lf 909828289194442764) (lf 65427854647335) (lf 65427854647335)) (node (lf 3457381) (lf 127555698212902) (lf 3457381) (lf 3457381)))) (node (node (node (lf 79791760605864921497911300) (lf 112155286634503) (lf 7969903274725300846660) (lf 79791760605864921497911300)) (node (lf 1333091880732508168) (lf 112155958018088) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 981897982089117834) (lf 999876089398525960) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974935) (lf 7305766418486741418004) (lf 974935) (lf 974935))) (node (node (lf 1543675923) (lf 105562176553024) (lf 1543675923) (lf 1543675923)) (node (lf 4362477613) (lf 1116987273641639980) (lf 4362477613) (lf 4362477613)) (node (lf 6107586627) (lf 882795691481792520) (lf 6107586627) (lf 6107586627)) (node (lf 3227925) (lf 909828289865531414) (lf 3227925) (lf 3227925))) (node (node (lf 14698143899) (lf 1117018060974129252) (lf 14698143899) (lf 14698143899)) (node (lf 12819341483) (lf 981884780365283382) (lf 12819341483) (lf 12819341483)) (node (lf 14967054545) (lf 999910174259494920) (lf 14967054545) (lf 14967054545)) (node (lf 3375425) (lf 8781541979780278698016) (lf 3375425) (lf 3375425))) (node (node (lf 12953329809) (lf 8412634117704157593628) (lf 12953329809) (lf 12953329809)) (node (lf 6644359235) (lf 125351439925320) (lf 6644359235) (lf 6644359235)) (node (lf 9076870068535266164902) (lf 5682272796012252938260) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457393) (lf 127555698245674) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 7969885249331675054128) (lf 1106053)) (node (lf 29139809902627) (lf 819749693805658152) (lf 29139809902627) (lf 29139809902627)) (node (lf 15369543875) (lf 1026940568519524438) (lf 15369543875) (lf 15369543875)) (node (lf 7449960527) (lf 828747003763834900) (lf 7449960527) (lf 7449960527))) (node (node (lf 112711552835717) (lf 94567060275244) (lf 1071984267951456326) (lf 112711552835717)) (node (lf 97318390292645) (lf 136347495776296) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871749) (lf 720658405899026440) (lf 130305886871749) (lf 130305886871749)) (node (lf 1153058410315186360) (lf 1044957169273520148) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3557007381) (lf 5771952139) (lf 3557007381) (lf 3557007381)) (node (lf 12282388627) (lf 105557948629044) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 936842186350477320) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326241) (lf 8191327228716233981974) (lf 3326241) (lf 3326241))) (node (node (lf 103914654638235) (lf 1116978477548240924) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362592303) (lf 9150620988537844842550) (lf 4362592303) (lf 4362592303)) (node (lf 7181492323) (lf 6493929530858903093260) (lf 7181492323) (lf 7181492323)) (node (lf 3342667) (lf 882806693040783396) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1089541) (lf 85764591550471) (lf 1071964475802632260) (lf 1089541)) (node (lf 94569074278532) (lf 125351036878888) (lf 94569074278532) (lf 94569074278532)) (node (lf 113263053914246) (lf 9150621013826612281444) (lf 113263053914246) (lf 113263053914246)) (node (lf 202317522141232) (lf 7969714097152671875092) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1433739) (lf 9060286516) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488437388) (lf 8412535047308448284716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302214727) (lf 738675003700232200) (lf 5302214727) (lf 5302214727)) (node (lf 2105537) (lf 7969714098252183502870) (lf 2105537) (lf 2105537))) (node (node (lf 819742003734659206) (lf 112159246434380) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11437512784544503578646) (lf 1026932871938015284) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52233044189211) (lf 108863999754248) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260715) (lf 1044953871141240858) (lf 3260715) (lf 3260715))) (node (node (lf 4228128799) (lf 981870486713958428) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028256) (lf 1026926274868330560) (lf 175926223028256) (lf 175926223028256)) (node (lf 130307766132901) (lf 8191075021639542636556) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440987) (lf 828759099599880230) (lf 3440987) (lf 3440987)))) (node (node (node (lf 882795696851353733) (lf 1116978477548142603) (lf 127558248497246) (lf 882795696851353733)) (node (lf 127005875298467) (lf 981890277923356712) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 693631310173929480) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 828759098391920660) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 864791188308672519) (lf 5435957257) (lf 5435957257)) (node (lf 12819226795) (lf 94565114118188) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 882793492458504200) (lf 1712209) (lf 1712209)) (node (lf 3178765) (lf 7305658333195195957270) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 7114244107) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 126450951569460) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869901) (lf 972885277557686280) (lf 6241869901) (lf 6241869901)) (node (lf 3473717) (lf 972878685319921696) (lf 3473717) (lf 3473717))) (node (node (lf 14966579351) (lf 8043645193033766928412) (lf 14966579351) (lf 14966579351)) (node (lf 141300197630113) (lf 1035940071326974024) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108608643271) (lf 7453340366678639755276) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424615) (lf 8191237165519779430438) (lf 3424615) (lf 3424615)))) (node (node (node (lf 352267) (lf 9328836648) (lf 8191327254005001420868) (lf 352267)) (node (lf 90068884478223274941366282) (lf 112157300195368) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921869) (lf 720657306387382280) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986667575) (lf 7674728321559367811092) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422740499) (lf 918839886160166976) (lf 3422740499) (lf 3422740499)) (node (lf 91880723694654925561987088) (lf 9150566939844758159404) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728659) (lf 999889283538255880) (lf 1728659) (lf 1728659)) (node (lf 3424537) (lf 127555698081814) (lf 3424537) (lf 3424537))) (node (node (lf 18143888236565) (lf 1117019159478976523) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819259547) (lf 1116992771199664182) (lf 12819259547) (lf 12819259547)) (node (lf 14966988961) (lf 127557308121096) (lf 14966988961) (lf 14966988961)) (node (lf 3506497) (lf 1044953871543894048) (lf 3506497) (lf 3506497))) (node (node (lf 2885984291) (lf 981870486714236956) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 136347495776328) (lf 15235326147) (lf 15235326147)) (node (lf 15638249700) (lf 6272568606372032331796) (lf 15638249700) (lf 15638249700)) (node (lf 3391859) (lf 7969885246033140170794) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 7969930285327948841008) (lf 1597573)) (node (lf 29140078370853) (lf 94563771711528) (lf 29140078370853) (lf 29140078370853)) (node (lf 15369543813) (lf 1035953265466703958) (lf 15369543813) (lf 15369543813)) (node (lf 909359) (lf 7674539170375017906196) (lf 909359) (lf 909359))) (node (node (lf 7527046280383705464964) (lf 918828887084204043) (lf 1044953874765119568) (lf 7527046280383705464964)) (node (lf 130303739125925) (lf 918828887084269612) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724033677) (lf 792716001010696200) (lf 114912724033677) (lf 114912724033677)) (node (lf 25502318684) (lf 7231817313704694988822) (lf 25502318684) (lf 25502318684))) (node (node (lf 85771907383428) (lf 125351037042695) (lf 85771907383428) (lf 85771907383428)) (node (lf 1387137825643986964) (lf 1026926274868150324) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511405016791359471638) (lf 101166881308680) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162407) (lf 7010483408616565243930) (lf 3162407) (lf 3162407))) (node (node (lf 88521223348365) (lf 7527046286976412385308) (lf 88521223348365) (lf 88521223348365)) (node (lf 11732417495893667069982) (lf 981890277923422272) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15369789603) (lf 7674521151578461880332) (lf 15369789603) (lf 15369789603)) (node (lf 3490125) (lf 999900283352629284) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630585349) (lf 85765396856843) (lf 999907981276201030) (lf 4630585349)) (node (lf 1026915284114751620) (lf 864791188308672552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453701) (lf 108859503460360) (lf 44535120453701) (lf 44535120453701)) (node (lf 958547) (lf 6493992585651732906004) (lf 958547) (lf 958547))) (node (node (lf 1695879) (lf 112155286732811) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 7527136367765052981292) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 882790193923571720) (lf 7449862223) (lf 7449862223)) (node (lf 3260675) (lf 6125057705276382412822) (lf 3260675) (lf 3260675))) (node (node (lf 2214780937) (lf 1026932871938015239) (lf 2214780937) (lf 2214780937)) (node (lf 101717107957911) (lf 119852807929908) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765570287955625001034) (lf 122058139484168) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3440941) (lf 1044925284241145888) (lf 3440941) (lf 3440941))) (node (node (lf 6375596059) (lf 1116978477548339228) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421881) (lf 8412697187890150195264) (lf 106115691421881) (lf 106115691421881)) (node (lf 1062977070778040484) (lf 828753600296828940) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3342685) (lf 8781442903887011250214) (lf 3342685) (lf 3342685)))) (node (node (node (lf 319495) (lf 3489988619) (lf 7969885257028256448574) (lf 319495)) (node (lf 1035927981531652230) (lf 1116998268757737512) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99739700883462732043010058) (lf 765688905285599240) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958565) (lf 855785094202769428) (lf 958565) (lf 958565))) (node (node (lf 10805715085) (lf 100060390408203) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 8412634126500250615852) (lf 16040583343) (lf 16040583343)) (node (lf 12396576851988690042896) (lf 972865486348091400) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3293453) (lf 7969759134248457289750) (lf 3293453) (lf 3293453))) (node (node (lf 10404368998033136959498) (lf 1026940568519524363) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9076653868811560468630) (lf 7527136373262611120182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 909835981346619400) (lf 1826911) (lf 1826911)) (node (lf 3424567) (lf 7674728328156437577760) (lf 3424567) (lf 3424567))) (node (node (lf 4362346527) (lf 918820090991411228) (lf 4362346527) (lf 4362346527)) (node (lf 9445602264933595480224) (lf 125351037157448) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407277777063) (lf 7969885229540465754124) (lf 131407277777063) (lf 131407277777063)) (node (lf 3441003) (lf 7969930279830390702118) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1400971) (lf 126450682626059) (lf 7674755370644922777670) (lf 1400971)) (node (lf 11745452195) (lf 126450683002920) (lf 11745452195) (lf 11745452195)) (node (lf 51132727140421) (lf 792714901499052040) (lf 51132727140421) (lf 51132727140421)) (node (lf 136356019617974) (lf 8191246162823429537812) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 12013707411) (lf 981890277923356679) (lf 12013707411) (lf 12013707411)) (node (lf 105564995961004) (lf 1035922479409578028) (lf 105564995961004) (lf 105564995961004)) (node (lf 14564352149) (lf 101166210138120) (lf 14564352149) (lf 14564352149)) (node (lf 3277083) (lf 7305793441184017317910) (lf 3277083) (lf 3277083))) (node (node (lf 51129237069837) (lf 136348770959466) (lf 51129237069837) (lf 51129237069837)) (node (lf 104466222563482) (lf 918834386655871030) (lf 104466222563482) (lf 104466222563482)) (node (lf 17248755873) (lf 1071975465952673800) (lf 17248755873) (lf 17248755873)) (node (lf 3342661) (lf 7305658340891777351716) (lf 3342661) (lf 3342661))) (node (node (lf 3422904355) (lf 1116978477548617756) (lf 3422904355) (lf 3422904355)) (node (lf 14161633475) (lf 112157300277324) (lf 14161633475) (lf 14161633475)) (node (lf 61030076604459) (lf 7231799298206673846292) (lf 61030076604459) (lf 61030076604459)) (node (lf 3252619) (lf 891813893100847152) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 286725) (lf 3473785) (lf 1071957878195994672) (lf 286725)) (node (lf 15235063971) (lf 8486529180390187106332) (lf 15235063971) (lf 15235063971)) (node (lf 55530505183301) (lf 9150566957436944203852) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676941) (lf 8191029990041315360788) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000833945388945089052676) (lf 136348770959400) (lf 8191291226307494019142) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 119853881704488) (lf 24741897609229) (lf 24741897609229)) (node (lf 12248998395249496195084) (lf 909808493555515400) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 206716307144792) (lf 1044946174157078548) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 12013756563) (lf 105560230330379) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 918834384642424884) (lf 1466419) (lf 1466419)) (node (lf 118761350267028) (lf 972868784883023880) (lf 118761350267028) (lf 118761350267028)) (node (lf 3473693) (lf 7674737329858134196246) (lf 3473693) (lf 3473693))) (node (node (lf 10477894764999764770828) (lf 85766739132444) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1548461) (lf 100062672371766) (lf 1548461) (lf 1548461)) (node (lf 140752388227232) (lf 7010429357724455305228) (lf 140752388227232) (lf 140752388227232)) (node (lf 3342663) (lf 828759099465662500) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1204363) (lf 3473791) (lf 127556101013566) (lf 1204363)) (node (lf 55528357404677) (lf 1116987273641295912) (lf 55528357404677) (lf 55528357404677)) (node (lf 47834058006599) (lf 136347495776342) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040706222) (lf 6125039689778361270292) (lf 16040706222) (lf 16040706222))) (node (node (lf 81605370723245044590002182) (lf 94565113888779) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460010125) (lf 94565113954348) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062963875027697804) (lf 909809593067159560) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7449862207) (lf 6125039690877872898070) (lf 7449862207) (lf 7449862207))) (node (node (lf 5838725143) (lf 126452897726536) (lf 5838725143) (lf 5838725143)) (node (lf 1499191) (lf 119852807815220) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 936845484885409800) (lf 8120901719) (lf 8120901719)) (node (lf 3408169) (lf 7969759136447480545306) (lf 3408169) (lf 3408169))) (node (node (lf 846764701413228692) (lf 774704904928591900) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115691372703) (lf 918839882871832640) (lf 106115691372703) (lf 106115691372703)) (node (lf 1603345245797105732) (lf 7453178237092054122508) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3359063) (lf 7674737337554715590692) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630814725) (lf 918820090991050759) (lf 127556906319946) (lf 4630814725)) (node (lf 56628540153895) (lf 1026920777309929512) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166964745) (lf 936825696159399948) (lf 48933166964745) (lf 48933166964745)) (node (lf 811059) (lf 6494001592850987663380) (lf 811059) (lf 811059))) (node (node (lf 1187857) (lf 7113965575) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 864785693569187884) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 999883785980035080) (lf 13893198023) (lf 13893198023)) (node (lf 3514795) (lf 7674584207470803320854) (lf 3514795) (lf 3514795))) (node (node (lf 5972860937) (lf 1117004867103031372) (lf 5972860937) (lf 5972860937)) (node (lf 135802102669479) (lf 1026940568519524404) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066955) (lf 972881979022753800) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211569) (lf 7231916398394055458848) (lf 3211569) (lf 3211569))) (node (node (lf 10805829783) (lf 8043600157037493141532) (lf 10805829783) (lf 10805829783)) (node (lf 141300197744817) (lf 9150611986836148224064) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029808365607) (lf 7969786150348663422988) (lf 61029808365607) (lf 61029808365607)) (node (lf 3375461) (lf 936849888703545382) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4899020805) (lf 9060286504) (lf 8191246189211708604484) (lf 4899020805)) (node (lf 26940786647049) (lf 126450682888232) (lf 26940786647049) (lf 26940786647049)) (node (lf 927853687049044106) (lf 909804095508938760) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121147479) (lf 999900282278887444) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027202705) (lf 1116992772206690358) (lf 14027202705) (lf 14027202705)) (node (lf 4362477615) (lf 1026915279752052780) (lf 4362477615) (lf 4362477615)) (node (lf 6107619411) (lf 792723697592205320) (lf 6107619411) (lf 6107619411)) (node (lf 3260687) (lf 8781442895090918227990) (lf 3260687) (lf 3260687))) (node (node (lf 120407060603027) (lf 1117012563684425818) (lf 120407060603027) (lf 120407060603027)) (node (lf 16644513974) (lf 9150449851752004452406) (lf 16644513974) (lf 16644513974)) (node (lf 14967070927) (lf 1071965570347876360) (lf 14967070927) (lf 14967070927)) (node (lf 3309887) (lf 7969885240535582031904) (lf 3309887) (lf 3309887))) (node (node (lf 12953329823) (lf 85769021095964) (lf 12953329823) (lf 12953329823)) (node (lf 5033730115) (lf 1035947767908483144) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394278) (lf 8781587004781436207116) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375473) (lf 891813892698193962) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 548883) (lf 3219847) (lf 7969876242132420296752) (lf 548883)) (node (lf 15235113123) (lf 9150620974244193681436) (lf 15235113123) (lf 15235113123)) (node (lf 11953940561512599404548) (lf 1035940071595622476) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1957999) (lf 6125012668180596998164) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 819749699509993516) (lf 1044953874094030918) (lf 112711552868493)) (node (lf 1351106279510458380) (lf 1117018059967332392) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912724082885) (lf 127553281097736) (lf 114912724082885) (lf 114912724082885)) (node (lf 141303956054201) (lf 8191327227616722354196) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3556941843) (lf 112159514787912) (lf 3556941843) (lf 3556941843)) (node (lf 11289650596080848748562) (lf 1035927976698888244) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 52232775720983) (lf 101166478606344) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211553) (lf 7969903249436533407766) (lf 3211553) (lf 3211553))) (node (node (lf 10478164982626875768844) (lf 1026906483658653724) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12684992669) (lf 9150566945342316298294) (lf 12684992669) (lf 12684992669)) (node (lf 7181475939) (lf 5903633720499123699724) (lf 7181475939) (lf 7181475939)) (node (lf 3195211) (lf 7969786163542802956324) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597587) (lf 105562176487435) (lf 972885284000301124) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 112155286732840) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98530627489893313900199942) (lf 1035947768177016922) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 24696963152) (lf 7231844334202947633172) (lf 24696963152) (lf 24696963152))) (node (node (lf 1433745) (lf 100059182432267) (lf 1433745) (lf 1433745)) (node (lf 8707655931444491223180) (lf 7527091331768779194412) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465223) (lf 127553415331848) (lf 5436465223) (lf 5436465223)) (node (lf 210014103650366) (lf 7231844335302459260950) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 86871553228934) (lf 7114129419) (lf 86871553228934) (lf 86871553228934)) (node (lf 65425170161687) (lf 136347495497780) (lf 65425170161687) (lf 65425170161687)) (node (lf 1794139) (lf 1071953475719790600) (lf 1794139) (lf 1794139)) (node (lf 3162411) (lf 972878684917268506) (lf 3162411) (lf 3162411))) (node (node (lf 1302559) (lf 85766739230748) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 918839884214009920) (lf 1581121) (lf 1581121)) (node (lf 128108474425541) (lf 7305631306099873546252) (lf 128108474425541) (lf 128108474425541)) (node (lf 3178841) (lf 8191327236412815376420) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11074183301) (lf 85769020735499) (lf 999917876880851032) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 105557948629032) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852041) (lf 122058139672670) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023635) (lf 7969741118750436147220) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 136347495333895) (lf 5435957261) (lf 5435957261)) (node (lf 12819243183) (lf 981879282807144492) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 792721498568917000) (lf 16040714439) (lf 16040714439)) (node (lf 3211529) (lf 6494001593950499291158) (lf 3211529) (lf 3211529))) (node (node (lf 1261056275651919880) (lf 125351037157387) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 135802505322663) (lf 1035953265466703924) (lf 135802505322663) (lf 135802505322663)) (node (lf 122060489244826) (lf 891820483057057800) (lf 122060489244826) (lf 122060489244826)) (node (lf 3375413) (lf 891813892027105312) (lf 3375413) (lf 3375413))) (node (node (lf 12819095707) (lf 864776895194464284) (lf 12819095707) (lf 12819095707)) (node (lf 106115288670369) (lf 112155958018120) (lf 106115288670369) (lf 106115288670369)) (node (lf 13208400242012121219142) (lf 936849886958714892) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3539301) (lf 1071957877524906022) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1138699) (lf 112155286634507) (lf 7969930296323065118788) (lf 1138699)) (node (lf 1333091880732491784) (lf 981896874993221672) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1679437) (lf 127552744161288) (lf 1679437) (lf 1679437)) (node (lf 974903) (lf 7969849205141493235732) (lf 974903) (lf 974903))) (node (node (lf 1812111379) (lf 105557948629003) (lf 1812111379) (lf 1812111379)) (node (lf 4362477609) (lf 8412697176895033917484) (lf 4362477609) (lf 4362477609)) (node (lf 6107586579) (lf 891802890870751240) (lf 6107586579) (lf 6107586579)) (node (lf 3227927) (lf 936849887629803542) (lf 3227927) (lf 3227927))) (node (node (lf 14698111123) (lf 1117018059967332363) (lf 14698111123) (lf 14698111123)) (node (lf 12819341467) (lf 1026920777310076982) (lf 12819341467) (lf 12819341467)) (node (lf 17248805081) (lf 127556905418760) (lf 17248805081) (lf 17248805081)) (node (lf 3408193) (lf 7969930276531855818784) (lf 3408193) (lf 3408193))) (node (node (lf 864779649745649808) (lf 8486421093999130017820) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13356277955) (lf 1117018059967332424) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 5903633724897170210836) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3482023) (lf 7305793452179133595690) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 8191246178216592326704) (lf 1138821)) (node (lf 29140078338083) (lf 864785690750451752) (lf 29140078338083) (lf 29140078338083)) (node (lf 15369609413) (lf 1035947767908483158) (lf 15369609413) (lf 15369609413)) (node (lf 909415) (lf 7010456383720266088468) (lf 909415) (lf 909415))) (node (node (lf 112711552966797) (lf 94567328710700) (lf 8191291228506517274698) (lf 112711552966797)) (node (lf 97318390292621) (lf 819749693805723692) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 738672804676943880) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153058410315055288) (lf 5903651740395191353366) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10182836931262867980292) (lf 9328836680) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1466531) (lf 918839882200645684) (lf 1466531) (lf 1466531)) (node (lf 65426780905495) (lf 972870983906312200) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195173) (lf 1044953870872805398) (lf 3195173) (lf 3195173))) (node (node (lf 86322065875085) (lf 774704901304713244) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592287) (lf 1116992771199942710) (lf 4362592287) (lf 4362592287)) (node (lf 7181459523) (lf 828744804203675660) (lf 7181459523) (lf 7181459523)) (node (lf 3375437) (lf 909828290805055524) (lf 3375437) (lf 3375437)))) (node (node (node (lf 872488965) (lf 85764591550475) (lf 909835988728627270) (lf 872488965)) (node (lf 125355869642914) (lf 126450682724392) (lf 125355869642914) (lf 125355869642914)) (node (lf 126457193447558) (lf 1117018059967381604) (lf 126457193447558) (lf 126457193447558)) (node (lf 24696717360) (lf 8191075026037589147668) (lf 24696717360) (lf 24696717360))) (node (node (lf 1695883) (lf 4832264203) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 819749697295401004) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 765696601867108360) (lf 6375989323) (lf 6375989323)) (node (lf 3187075) (lf 8191075027137100775446) (lf 3187075) (lf 3187075))) (node (node (lf 2214780949) (lf 112155958018059) (lf 2214780949) (lf 2214780949)) (node (lf 11437512780695877238806) (lf 1035940071326974004) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 51133398278219) (lf 111063023042568) (lf 51133398278219) (lf 51133398278219)) (node (lf 3309867) (lf 828752502127362080) (lf 3309867) (lf 3309867))) (node (node (lf 6375612447) (lf 1026906483658752028) (lf 6375612447) (lf 6375612447)) (node (lf 1441187619047604256) (lf 1035933474257289280) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 128108474179749) (lf 828752500785184780) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473755) (lf 7305703377987562766374) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1105927) (lf 94567060045864) (lf 130857454469230) (lf 1105927)) (node (lf 819750800901554310) (lf 1026926274868150312) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50032947060803) (lf 720652908340805640) (lf 50032947060803) (lf 50032947060803)) (node (lf 1728691) (lf 7305703368091958116372) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 864791188308672523) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 1116987273641525292) (lf 16040452267) (lf 16040452267)) (node (lf 5436465225) (lf 891800691847462920) (lf 5436465225) (lf 5436465225)) (node (lf 3195149) (lf 7674593214670058078230) (lf 3195149) (lf 3195149))) (node (node (lf 10404098780955983101962) (lf 136347495612423) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076653869361651925142) (lf 1117019159478976564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869853) (lf 999906875724562440) (lf 6241869853) (lf 6241869853)) (node (lf 3506485) (lf 127555698163744) (lf 3506485) (lf 3506485))) (node (node (lf 14966841503) (lf 8412580074508629049372) (lf 14966841503) (lf 14966841503)) (node (lf 7121298999747529801888) (lf 112157300195400) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 128108608643239) (lf 7305793435686459179020) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457383) (lf 7674737338654227218470) (lf 3457383) (lf 3457383)))) (node (node (node (lf 614411) (lf 119852807553035) (lf 1044953873959813188) (lf 614411)) (node (lf 10994736874783047434250) (lf 1117004865827602472) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51132458688581) (lf 738671705165299720) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712130791) (lf 7453376399873705295892) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570224147) (lf 918839882200645643) (lf 5570224147) (lf 5570224147)) (node (lf 106114751783085) (lf 8486529189186280128556) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569923) (lf 127554354970632) (lf 14698569923) (lf 14698569923)) (node (lf 3490073) (lf 7305766419586253045782) (lf 3490073) (lf 3490073))) (node (node (lf 18143888236557) (lf 1117019160754192486) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819194011) (lf 918834385313693750) (lf 12819194011) (lf 12819194011)) (node (lf 17248805025) (lf 1071971067906097160) (lf 17248805025) (lf 17248805025)) (node (lf 3522881) (lf 8781623044573571514400) (lf 3522881) (lf 3522881))) (node (node (lf 2886000675) (lf 1026906483659030556) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 981896874993303628) (lf 13624729795) (lf 13624729795)) (node (lf 136355080093924) (lf 6493929535256949604372) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424627) (lf 1044943976610185258) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 8191327243009885143088) (lf 1138823)) (node (lf 55528357437477) (lf 981879282806915112) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026932878448541828) (lf 125351439925334) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449960551) (lf 7969687075554907602964) (lf 7449960551) (lf 7449960551))) (node (node (lf 7527046286980976582794) (lf 94567060389932) (lf 1044957173300052048) (lf 7527046286980976582794)) (node (lf 103915460059277) (lf 94563771777068) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323533) (lf 101165136265224) (lf 130306155323533) (lf 130306155323533)) (node (lf 2105581) (lf 7305604289999667413014) (lf 2105581) (lf 2105581))) (node (node (lf 1237015) (lf 125353386082376) (lf 1237015) (lf 1237015)) (node (lf 1387172460461703204) (lf 105560230330420) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 103367511432038939215052822) (lf 855780690384781320) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3211559) (lf 828752501724708890) (lf 3211559) (lf 3211559))) (node (node (lf 103914654638229) (lf 774704903586414620) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953575607) (lf 1026926274868215872) (lf 12953575607) (lf 12953575607)) (node (lf 15504007363) (lf 7969669056758351577100) (lf 15504007363) (lf 15504007363)) (node (lf 3178833) (lf 127555698196516) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409392645) (lf 864776894657298443) (lf 127556637884486) (lf 1409392645)) (node (lf 125355869642884) (lf 100060390408232) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933166964805) (lf 118755108257800) (lf 48933166964805) (lf 48933166964805)) (node (lf 974947) (lf 828752501322055700) (lf 974947) (lf 974947))) (node (node (lf 1433759) (lf 9060401204) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 864785692227010604) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 891797393312530440) (lf 14027448523) (lf 14027448523)) (node (lf 3318163) (lf 6272631657866327261206) (lf 3318163) (lf 3318163))) (node (node (lf 5972959255) (lf 1035940071326973963) (lf 5972959255) (lf 5972959255)) (node (lf 105015777091751) (lf 125351037157428) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287955625000986) (lf 15570763784) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3457325) (lf 828753601639006240) (lf 3457325) (lf 3457325))) (node (node (lf 4228112407) (lf 7084369465202851627036) (lf 4228112407) (lf 4228112407)) (node (lf 106115691421873) (lf 8486484164185122619456) (lf 106115691421873) (lf 106115691421873)) (node (lf 1044961022799544484) (lf 7453250294686092181516) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3277151) (lf 855785095410728998) (lf 3277151) (lf 3277151)))) (node (node (node (lf 581639) (lf 9328558120) (lf 1044943977952362558) (lf 581639)) (node (lf 8486322024707295297670) (lf 112155286896680) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291179273090748661770) (lf 792710503452475400) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 958517) (lf 882806691967041556) (lf 958517) (lf 958517))) (node (node (lf 11879456909) (lf 100064886849590) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 8486421102795223040044) (lf 1450033) (lf 1450033)) (node (lf 14027448525) (lf 999887084514967560) (lf 14027448525) (lf 14027448525)) (node (lf 3326221) (lf 7231916392896497319958) (lf 3326221) (lf 3326221))) (node (node (lf 87421711769747) (lf 1035947767908483083) (lf 87421711769747) (lf 87421711769747)) (node (lf 136902151184567) (lf 8043645207327418089526) (lf 136902151184567) (lf 136902151184567)) (node (lf 6376087639) (lf 936857579513495560) (lf 6376087639) (lf 6376087639)) (node (lf 3522871) (lf 7969876233336327274528) (lf 3522871) (lf 3522871))) (node (node (lf 4362346525) (lf 85767678918684) (lf 4362346525) (lf 4362346525)) (node (lf 9445602264933327044768) (lf 126450683002952) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 135805324288199) (lf 7674755338759085572108) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457387) (lf 8191327237512327004198) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1663115) (lf 7113867275) (lf 7969903275824812474438) (lf 1663115)) (node (lf 783720904639398026) (lf 7114244136) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388872717) (lf 101165002031112) (lf 44535388872717) (lf 44535388872717)) (node (lf 2039929) (lf 1044943975133790228) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 981890281211904064) (lf 14161191059) (lf 14161191059)) (node (lf 97318457409680) (lf 9150620983040286703660) (lf 97318457409680) (lf 97318457409680)) (node (lf 14161584277) (lf 855775192826560520) (lf 14161584277) (lf 14161584277)) (node (lf 3326235) (lf 7674728322658879438870) (lf 3326235) (lf 3326235))) (node (node (lf 18143888187405) (lf 774704900767809564) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466222497946) (lf 9150503894947532996662) (lf 104466222497946) (lf 104466222497946)) (node (lf 17248690337) (lf 127558247759880) (lf 17248690337) (lf 17248690337)) (node (lf 3162439) (lf 7969741127546529169444) (lf 3162439) (lf 3162439))) (node (node (lf 6644129827) (lf 8412697168098940895260) (lf 6644129827) (lf 6644129827)) (node (lf 15235375299) (lf 1117004865827684428) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545429098570) (lf 7305586274501646270484) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3375481) (lf 909828291610361904) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 548869) (lf 3506553) (lf 7305766433879904206896) (lf 548869)) (node (lf 11476983971) (lf 1026906484061798428) (lf 11476983971) (lf 11476983971)) (node (lf 55530236715013) (lf 8486529206778466173004) (lf 55530236715013) (lf 55530236715013)) (node (lf 15906676909) (lf 1044917586854330388) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017446539126980612) (lf 94561490010119) (lf 1044949476047454278) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 1117012562409111592) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249052440094493458444) (lf 936830091722391560) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136905775456441) (lf 7969930269934786052116) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161240211) (lf 1116998269764829248) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 100061329932340) (lf 3691421747) (lf 3691421747)) (node (lf 14094467220) (lf 999890383049900040) (lf 14094467220) (lf 14094467220)) (node (lf 3490077) (lf 7969885235038023893014) (lf 3490077) (lf 3490077))) (node (node (lf 10478164982626875818004) (lf 918820090991149084) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1548445) (lf 1116992771199778870) (lf 1548445) (lf 1548445)) (node (lf 140751985574048) (lf 7305577262904345001996) (lf 140751985574048) (lf 140751985574048)) (node (lf 3457353) (lf 7231916400593078714404) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1335435) (lf 3506559) (lf 891820490707484740) (lf 1335435)) (node (lf 55528894275589) (lf 100059182432296) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630151028807) (lf 8486529214475047567450) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407076245678) (lf 6493974571253223391252) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187979) (lf 94567328989228) (lf 1187979) (lf 1187979)) (node (lf 130303739076749) (lf 1116987273641361452) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062962225558880396) (lf 936831191234035720) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 210014640652382) (lf 6493974572352735019030) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 5838921751) (lf 126450682888203) (lf 5838921751) (lf 5838921751)) (node (lf 34638307680279) (lf 125351037042740) (lf 34638307680279) (lf 34638307680279)) (node (lf 8120901705) (lf 972874282441244680) (lf 8120901705) (lf 8120901705)) (node (lf 3424553) (lf 828759098794573850) (lf 3424553) (lf 3424553))) (node (node (lf 846764701413228684) (lf 9150359765465805717532) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819292335) (lf 8043699256020504772672) (lf 12819292335) (lf 12819292335)) (node (lf 1603345245797105700) (lf 8781343810401557757964) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3408215) (lf 7969885242734605287460) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10000375941) (lf 918820090991050763) (lf 972891881070067792) (lf 10000375941)) (node (lf 56628540137507) (lf 1035927976698888232) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933703852101) (lf 936830094205911060) (lf 48933703852101) (lf 48933703852101)) (node (lf 679987) (lf 828753600833699860) (lf 679987) (lf 679987))) (node (node (lf 1140957193) (lf 9060565044) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 9150449846254446313516) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 127553683800072) (lf 14966972619) (lf 14966972619)) (node (lf 3547567) (lf 7969732112650693017622) (lf 3547567) (lf 3547567))) (node (node (lf 5972959241) (lf 119855827861590) (lf 5972959241) (lf 5972959241)) (node (lf 135802102669463) (lf 1035947767908483124) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066907) (lf 999903577189629960) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244337) (lf 7969786161343779700768) (lf 3244337) (lf 3244337))) (node (node (lf 12819112095) (lf 8412535038512355262492) (lf 12819112095) (lf 12819112095)) (node (lf 106115557171377) (lf 1035933474525855808) (lf 106115557171377) (lf 106115557171377)) (node (lf 56631493189671) (lf 882806691430170636) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391845) (lf 972878685722574886) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4899086345) (lf 4832165899) (lf 1044943978355015748) (lf 4899086345)) (node (lf 1333091880732508196) (lf 7114129448) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 981897982156300426) (lf 936825693675814920) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8121147447) (lf 127555698065428) (lf 8121147447) (lf 8121147447))) (node (node (lf 936845490254913676) (lf 1116992771199516683) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 35737416605737) (lf 1035922479141011500) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839151171) (lf 101166075904008) (lf 5839151171) (lf 5839151171)) (node (lf 3293455) (lf 882806692101259286) (lf 3293455) (lf 3293455))) (node (node (lf 14698127515) (lf 1035953265466703883) (lf 14698127515) (lf 14698127515)) (node (lf 136352328261814) (lf 918834384642572342) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967070879) (lf 936859778536783880) (lf 14967070879) (lf 14967070879)) (node (lf 3326271) (lf 8191246169420499304480) (lf 3326271) (lf 3326271))) (node (node (lf 10805813393) (lf 1116978477548503068) (lf 10805813393) (lf 10805813393)) (node (lf 5033746499) (lf 119853881704520) (lf 5033746499) (lf 5033746499)) (node (lf 8781695141208057757862) (lf 8191327223218675843084) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408241) (lf 909828291207708714) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548899) (lf 3375485) (lf 8191237171017337569328) (lf 548899)) (node (lf 8338730055520019054755) (lf 1116978477548781596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758931139) (lf 9150621000632472748108) (lf 13758931139) (lf 13758931139)) (node (lf 7449960551) (lf 6272586620770541846548) (lf 7449960551) (lf 7449960551))) (node (node (lf 95118293049477) (lf 864785690750451723) (lf 1044957172628963398) (lf 95118293049477)) (node (lf 1351104630041640972) (lf 126450951569448) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130306155323595) (lf 1071938082556772360) (lf 130306155323595) (lf 130306155323595)) (node (lf 136904835801273) (lf 1044953870738587668) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 29139004465171) (lf 5771952135) (lf 29139004465171) (lf 29139004465171)) (node (lf 1499315) (lf 100062672109620) (lf 1499315) (lf 1499315)) (node (lf 48934106488855) (lf 882798990016725000) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244321) (lf 7969930271034297679894) (lf 3244321) (lf 3244321))) (node (node (lf 88521223397525) (lf 1035913683047612444) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564735) (lf 1026920777712959542) (lf 1564735) (lf 1564735)) (node (lf 6778806339) (lf 6051207673089068548108) (lf 6778806339) (lf 6778806339)) (node (lf 3244363) (lf 1044931881579446308) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597603) (lf 9060401163) (lf 999906881764573252) (lf 1597603)) (node (lf 125905692565667) (lf 5771788328) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 9150621008329054142554) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 24696963120) (lf 7305631310497920057364) (lf 24696963120) (lf 24696963120))) (node (node (lf 1695889) (lf 105557411659787) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486540) (lf 819749695953223724) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6376005711) (lf 1071939182068416520) (lf 6376005711) (lf 6376005711)) (node (lf 2105593) (lf 7305631311597431685142) (lf 2105593) (lf 2105593))) (node (node (lf 100065692762246) (lf 136348502523976) (lf 100065692762246) (lf 100065692762246)) (node (lf 65424633159703) (lf 112155958018100) (lf 65424633159703) (lf 65424633159703)) (node (lf 52233044189267) (lf 104465953177608) (lf 52233044189267) (lf 52233044189267)) (node (lf 3195179) (lf 127555698114586) (lf 3195179) (lf 3195179))) (node (node (lf 2214846491) (lf 918820090991247388) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 9150503900445091135552) (lf 35738356162593) (lf 35738356162593)) (node (lf 130307497681093) (lf 7453205258689818394636) (lf 130307497681093) (lf 130307497681093)) (node (lf 3359067) (lf 1071984265669754916) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221666949) (lf 1116978477548142599) (lf 127557845844056) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 918839882200645672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101460473106039095364) (lf 666609712007053320) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2023603) (lf 828755799856988180) (lf 2023603) (lf 2023603))) (node (node (lf 2214731785) (lf 136348502523956) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 1026915279751938092) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 101165807435784) (lf 16040845519) (lf 16040845519)) (node (lf 3227913) (lf 828753600967917590) (lf 3227913) (lf 3227913))) (node (node (lf 1261056276323024904) (lf 126450683002891) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 135802505322647) (lf 125351439925300) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060489179290) (lf 909834881834975240) (lf 122060489179290) (lf 122060489179290)) (node (lf 3391797) (lf 909828290536620064) (lf 3391797) (lf 3391797))) (node (node (lf 14966579355) (lf 7527136358968959959068) (lf 14966579355) (lf 14966579355)) (node (lf 141300197695665) (lf 981896874993221704) (lf 141300197695665) (lf 141300197695665)) (node (lf 13208400242012121219110) (lf 972878683977744396) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359079) (lf 7305793449980110340134) (lf 3359079) (lf 3359079)))) (node (node (node (lf 106507) (lf 112159514787880) (lf 8191291225207982391364) (lf 106507)) (node (lf 1400875) (lf 1026932871938015272) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 675621309442588680) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798679) (lf 1044939577087213588) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570207763) (lf 105562444988480) (lf 5570207763) (lf 5570207763)) (node (lf 3288670225) (lf 8486484153190006341676) (lf 3288670225) (lf 3288670225)) (node (lf 1794259) (lf 936838887815544840) (lf 1794259) (lf 1794259)) (node (lf 3375385) (lf 972878684648833046) (lf 3375385) (lf 3375385))) (node (node (lf 8043492070650799079562) (lf 1117018061242564708) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12684976283) (lf 1035927976699035702) (lf 12684976283) (lf 12684976283)) (node (lf 14967054497) (lf 972891874627551240) (lf 14967054497) (lf 14967054497)) (node (lf 3440961) (lf 1044949473497317408) (lf 3440961) (lf 3440961))) (node (node (lf 1335331) (lf 918820093004709916) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 126450951569480) (lf 13624713411) (lf 13624713411)) (node (lf 136904835916005) (lf 6051207677487115059220) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539313) (lf 7969876238833885413418) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 1044943977012838448) (lf 1204357)) (node (lf 55528357404707) (lf 94562832187432) (lf 55528357404707) (lf 55528357404707)) (node (lf 13758931077) (lf 119853881704534) (lf 13758931077) (lf 13758931077)) (node (lf 7449927727) (lf 7305604288900155785236) (lf 7449927727) (lf 7449927727))) (node (node (lf 6346382602072256233604) (lf 918828887084204039) (lf 1044953874362466378) (lf 6346382602072256233604)) (node (lf 130304007577771) (lf 864785690750517292) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871693) (lf 747680004065902600) (lf 130305886871693) (lf 130305886871693)) (node (lf 1121531562716496056) (lf 6272586621870053474326) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10537312403) (lf 119855827861576) (lf 10537312403) (lf 10537312403)) (node (lf 1466515) (lf 105558888153140) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215151174) (lf 999892582073188360) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227941) (lf 8781623039076013375510) (lf 3227941) (lf 3227941))) (node (node (lf 103914386186389) (lf 7084324429206577840156) (lf 103914386186389) (lf 103914386186389)) (node (lf 4228309039) (lf 918839882200711232) (lf 4228309039) (lf 4228309039)) (node (lf 15504023779) (lf 7231799293808627335180) (lf 15504023779) (lf 15504023779)) (node (lf 3440973) (lf 936849888569327652) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1409359877) (lf 85771235426332) (lf 936857586492899398) (lf 1409359877)) (node (lf 1026915284114751620) (lf 7113965608) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 126457663250566) (lf 1117019159479009382) (lf 126457663250566) (lf 126457663250566)) (node (lf 974965) (lf 1044923084412551188) (lf 974965) (lf 974965))) (node (node (lf 1302663) (lf 9328721972) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 9150404810258172526636) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 792718200033984520) (lf 6375989319) (lf 6375989319)) (node (lf 3195139) (lf 1044923084546768918) (lf 3195139) (lf 3195139))) (node (node (lf 1543675913) (lf 981896874993221639) (lf 1543675913) (lf 1543675913)) (node (lf 105015777091763) (lf 112157300195380) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909905995) (lf 114361557975048) (lf 52232909905995) (lf 52232909905995)) (node (lf 3375405) (lf 7969732118148251156512) (lf 3375405) (lf 3375405))) (node (node (lf 2080595991) (lf 1035913683047710748) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047604256) (lf 105560230510656) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 130307497435301) (lf 7453223273088327909388) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490139) (lf 7969786164642314584102) (lf 3490139) (lf 3490139)))) (node (node (node (lf 73735) (lf 94560953106443) (lf 7305793463174249873470) (lf 73735)) (node (lf 1035923583015338118) (lf 1035933474257109032) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979623499) (lf 738667307118723080) (lf 58829979623499) (lf 58829979623499)) (node (lf 135255098540210) (lf 7674638249566820237332) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5436088337) (lf 100060390408199) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 918828887755554860) (lf 12819226791) (lf 12819226791)) (node (lf 5436448841) (lf 909815090625380360) (lf 5436448841) (lf 5436448841)) (node (lf 3244301) (lf 7969741119849947774998) (lf 3244301) (lf 3244301))) (node (node (lf 85232590831888008332066826) (lf 136348502523990) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076626847213796245654) (lf 136347495776308) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241755165) (lf 127556502716424) (lf 6241755165) (lf 6241755165)) (node (lf 3522869) (lf 1044939577892519968) (lf 3522869) (lf 3522869))) (node (node (lf 1318945) (lf 8486367050803601473564) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595545776) (lf 1117004865827602504) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135805726957799) (lf 7969876222341210996748) (lf 135805726957799) (lf 135805726957799)) (node (lf 3359083) (lf 7969885243834116915238) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1155211) (lf 125351036780555) (lf 8781623064364780814404) (lf 1155211)) (node (lf 11745468587) (lf 119852807929896) (lf 11745468587) (lf 11745468587)) (node (lf 42336231399437) (lf 747678904554258440) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130743) (lf 7674737328758622568468) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 105562176667712) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766673) (lf 1026915280154820652) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569875) (lf 765703198936973320) (lf 14698569875) (lf 14698569875)) (node (lf 3195163) (lf 7969849206241004863510) (lf 3195163) (lf 3195163))) (node (node (lf 51129505521691) (lf 136348502524010) (lf 51129505521691) (lf 51129505521691)) (node (lf 12013887643) (lf 8043699250522946633782) (lf 12013887643) (lf 12013887643)) (node (lf 17248755921) (lf 999917870841004040) (lf 17248755921) (lf 17248755921)) (node (lf 3547567) (lf 1044957170078826528) (lf 3547567) (lf 3547567))) (node (node (lf 3422871587) (lf 1035913683047989276) (lf 3422871587) (lf 3422871587)) (node (lf 14161600707) (lf 1026932871938097228) (lf 14161600707) (lf 14161600707)) (node (lf 16644907238) (lf 828744804740546580) (lf 16644907238) (lf 16644907238)) (node (lf 3473779) (lf 855785096081817648) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 8781623053369664536624) (lf 1204359)) (node (lf 29139809902597) (lf 1026915279751708712) (lf 29139809902597) (lf 29139809902597)) (node (lf 1630279) (lf 1117018059967332438) (lf 1630279) (lf 1630279)) (node (lf 16040902862) (lf 8191048004439824875540) (lf 16040902862) (lf 16040902862))) (node (node (lf 7527046286980775231620) (lf 981879282806915083) (lf 1071984268622544976) (lf 7527046286980775231620)) (node (lf 130303739125901) (lf 981879282806980652) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 855766396733407240) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105533) (lf 7969687076654419230742) (lf 2105533) (lf 2105533))) (node (node (lf 3691175955) (lf 125351037042699) (lf 3691175955) (lf 3691175955)) (node (lf 1387172460461703188) (lf 1116998268757737524) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1777753) (lf 882802288551657480) (lf 1777753) (lf 1777753)) (node (lf 3227943) (lf 7969732114849716273178) (lf 3227943) (lf 3227943))) (node (node (lf 103914654638221) (lf 8043555121041219354652) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953575599) (lf 1035933474257174592) (lf 12953575599) (lf 12953575599)) (node (lf 15504007331) (lf 6272586616372495335436) (lf 15504007331) (lf 15504007331)) (node (lf 3211601) (lf 1071957877390688292) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483134469) (lf 85766739034119) (lf 1071965575314260038) (lf 2483134469)) (node (lf 1368103) (lf 918834384642424872) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 122053643190280) (lf 40136939708425) (lf 40136939708425)) (node (lf 974931) (lf 7305649324896429572116) (lf 974931) (lf 974931))) (node (node (lf 1695903) (lf 119852807651339) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 8043645201829859950636) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 909811792090447880) (lf 14027448519) (lf 14027448519)) (node (lf 3350935) (lf 6493992586751244533782) (lf 3350935) (lf 3350935))) (node (node (lf 5972877321) (lf 112157300195339) (lf 5972877321) (lf 5972877321)) (node (lf 105015777091735) (lf 126450683002932) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287955624935450) (lf 130854232637448) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3506477) (lf 7305658338692754096160) (lf 3506477) (lf 3506477))) (node (node (lf 6375596055) (lf 819740898920677404) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389105) (lf 981890278997311552) (lf 106115691389105) (lf 106115691389105)) (node (lf 1062975421309026468) (lf 7969759128750899150860) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3318163) (lf 882806693175001126) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1237127) (lf 105562176487464) (lf 1044949475510583358) (lf 1237127)) (node (lf 26940786663461) (lf 5771952168) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416455883) (lf 101164465094664) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023543) (lf 891813891221798932) (lf 2023543) (lf 2023543))) (node (node (lf 14026940557) (lf 918834388602028086) (lf 14026940557) (lf 14026940557)) (node (lf 26941189365801) (lf 918828889097732140) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027432081) (lf 127554086502408) (lf 14027432081) (lf 14027432081)) (node (lf 3162383) (lf 7305703369191469744150) (lf 3162383) (lf 3162383))) (node (node (lf 10671595675) (lf 119853881704459) (lf 10671595675) (lf 10671595675)) (node (lf 12886417590) (lf 8412580088802280210486) (lf 12886417590) (lf 12886417590)) (node (lf 6376054863) (lf 972886377069330440) (lf 6376054863) (lf 6376054863)) (node (lf 3162431) (lf 8191237162221244547104) (lf 3162431) (lf 3162431))) (node (node (lf 4362346513) (lf 981870486714122268) (lf 4362346513) (lf 4362346513)) (node (lf 9445602263833815416992) (lf 7114244168) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 135805324288167) (lf 8191264172823892541452) (lf 135805324288167) (lf 135805324288167)) (node (lf 3506539) (lf 1044953871946547238) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1155085) (lf 136347495235591) (lf 8191264204709729747014) (lf 1155085)) (node (lf 1417261) (lf 136347495612456) (lf 1417261) (lf 1417261)) (node (lf 51132727140365) (lf 855765297221763080) (lf 51132727140365) (lf 51132727140365)) (node (lf 1693419988264583256) (lf 7674755343157132083220) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10403111059) (lf 1026926274868150279) (lf 10403111059) (lf 10403111059)) (node (lf 864788446912544912) (lf 1116987273641803820) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14564237461) (lf 882796790993436680) (lf 14564237461) (lf 14564237461)) (node (lf 3375389) (lf 7969876227838769135638) (lf 3375389) (lf 3375389))) (node (node (lf 51129505521685) (lf 85765396955164) (lf 51129505521685) (lf 51129505521685)) (node (lf 103366039781530) (lf 981884780365398070) (lf 103366039781530) (lf 103366039781530)) (node (lf 140752388292816) (lf 130857453862920) (lf 140752388292816) (lf 140752388292816)) (node (lf 3211591) (lf 1044926384021225508) (lf 3211591) (lf 3211591))) (node (node (lf 11208532131) (lf 8486484144393913319452) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 8412697194487219961932) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545429098538) (lf 7453160227091591118868) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3408249) (lf 936849889374634032) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 286727) (lf 3539321) (lf 7305793455477668479024) (lf 286727)) (node (lf 12013854883) (lf 9150611967044938924060) (lf 12013854883) (lf 12013854883)) (node (lf 11953832472922519257092) (lf 1026932872340865100) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906480301) (lf 8781325800401094754324) (lf 15906480301) (lf 15906480301))) (node (node (lf 95118293082253) (lf 94561490010123) (lf 8781587036667273412678) (lf 95118293082253)) (node (lf 11068262641749675245580) (lf 1035953265466703912) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12249052438445024641036) (lf 972858889278226440) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 141303956185305) (lf 8191291198819703324692) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 7748434236364146507923) (lf 1116998268757737483) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187619) (lf 981884780365135924) (lf 3557187619) (lf 3557187619)) (node (lf 14497120404) (lf 127554489204744) (lf 14497120404) (lf 14497120404)) (node (lf 3522845) (lf 8191246163922941165590) (lf 3522845) (lf 3522845))) (node (node (lf 10478164982626875817996) (lf 85767678656540) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12953559213) (lf 8412697182392592056374) (lf 12953559213) (lf 12953559213)) (node (lf 1859683) (lf 7674512144379207122956) (lf 1859683) (lf 1859683)) (node (lf 3490121) (lf 7305703376888051138596) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1597579) (lf 3539327) (lf 909834889216999492) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 105557411659816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687899719) (lf 1026940568922259546) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407076245678) (lf 828750302298767380) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187975) (lf 1116987274648551468) (lf 1187975) (lf 1187975)) (node (lf 6936768500368374268044) (lf 7084369473998944649260) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062963875027648652) (lf 972859988789870600) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 210014640652350) (lf 828750302432985110) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 84023517546408279781031942) (lf 7114129415) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 30239992635415) (lf 126450682888244) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549304248486510664) (lf 999895880608120840) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3457321) (lf 882806692369694746) (lf 3457321) (lf 3457321))) (node (node (lf 846763051944411276) (lf 819740897712701468) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292319) (lf 8412634137495366893632) (lf 12819292319) (lf 12819292319)) (node (lf 13134604253569890156580) (lf 828750301761896460) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3424599) (lf 1044943976207532068) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074117765) (lf 85770967367708) (lf 999913478834339920) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 100062672109608) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120437257) (lf 101166881873968) (lf 44535120437257) (lf 44535120437257)) (node (lf 13651122103079349665842) (lf 7305658332095684329492) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 2214731789) (lf 7113965579) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 918828887084433452) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 738678302235164680) (lf 16040714443) (lf 16040714443)) (node (lf 3383707) (lf 8191093041535610290198) (lf 3383707) (lf 3383707))) (node (node (lf 10330573015638220111880) (lf 119852807929867) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 105015642841239) (lf 119853881704500) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245001371) (lf 127556100014088) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260721) (lf 1044931881311010848) (lf 3260721) (lf 3260721))) (node (node (lf 14966595743) (lf 819740901202378780) (lf 14966595743) (lf 14966595743)) (node (lf 106115557171361) (lf 9150620994035402981440) (lf 106115557171361) (lf 106115557171361)) (node (lf 61029808136231) (lf 891813890684928012) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424613) (lf 999900283486847014) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4899282953) (lf 9328721960) (lf 8781541999571487998020) (lf 4899282953)) (node (lf 1333088032240467976) (lf 136347495497768) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 981896882577490058) (lf 972854491231649800) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974951) (lf 1071957876316946452) (lf 974951) (lf 974951))) (node (node (lf 1204243) (lf 105557948628999) (lf 1204243) (lf 1204243)) (node (lf 3288703017) (lf 94565114232876) (lf 3288703017) (lf 3288703017)) (node (lf 5839151123) (lf 855774093314916360) (lf 5839151123) (lf 5839151123)) (node (lf 3326223) (lf 891813891356016662) (lf 3326223) (lf 3326223))) (node (node (lf 10671579283) (lf 125351439925259) (lf 10671579283) (lf 10671579283)) (node (lf 16644571321) (lf 100061330079798) (lf 16644571321) (lf 16644571321)) (node (lf 122610177917086) (lf 972888576092618760) (lf 122610177917086) (lf 122610177917086)) (node (lf 3350935) (lf 1044943975939096608) (lf 3350935) (lf 3350935))) (node (node (lf 12953329821) (lf 918820091662532636) (lf 12953329821) (lf 12953329821)) (node (lf 5570617411) (lf 1117012562409111624) (lf 5570617411) (lf 5570617411)) (node (lf 9076843046387410583718) (lf 8781623033578455236620) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3441009) (lf 972878685991010346) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 7674737344151785357360) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 94561490010152) (lf 1351717) (lf 1351717)) (node (lf 125907840311491) (lf 1117004865827848268) (lf 125907840311491) (lf 125907840311491)) (node (lf 909419) (lf 6493947549655459119124) (lf 909419) (lf 909419))) (node (node (lf 112710479093893) (lf 94562832187399) (lf 8781650087062056714310) (lf 112710479093893)) (node (lf 1351106279510409228) (lf 1117019159478976552) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912724082829) (lf 693636807732150280) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153058410315186392) (lf 8781623037976501747732) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1946329093) (lf 9060401224) (lf 1946329093) (lf 1946329093)) (node (lf 12282388643) (lf 1116992771199516724) (lf 12282388643) (lf 12282388643)) (node (lf 47834326425623) (lf 891806189405683720) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277089) (lf 1044949472826228758) (lf 3277089) (lf 3277089))) (node (node (lf 88521223397517) (lf 85769020833820) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592311) (lf 9150611981338590085174) (lf 4362592311) (lf 4362592311)) (node (lf 6778806307) (lf 6272568601973985820684) (lf 6778806307) (lf 6778806307)) (node (lf 3260747) (lf 8781442902787499622436) (lf 3260747) (lf 3260747)))) (node (node (node (lf 7158066364012550996100) (lf 136348502523915) (lf 127556503666756) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 119852807651368) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 1117012562409242714) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 202317522141232) (lf 7674566191972782178324) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1302667) (lf 4832264199) (lf 1302667) (lf 1302667)) (node (lf 8707709974640019669132) (lf 8043600165833586163756) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449747535) (lf 720660604922314760) (lf 7449747535) (lf 7449747535)) (node (lf 17249018049) (lf 7674566193072293806102) (lf 17249018049) (lf 17249018049))) (node (node (lf 100066162565254) (lf 136348770959432) (lf 100066162565254) (lf 100066162565254)) (node (lf 11437512784544503578662) (lf 981896874993221684) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52233044189259) (lf 107764488110088) (lf 52233044189259) (lf 52233044189259)) (node (lf 3244331) (lf 1044943975536443418) (lf 3244331) (lf 3244331))) (node (node (lf 2214846487) (lf 85767678754844) (lf 2214846487) (lf 2214846487)) (node (lf 175926223028272) (lf 981890277923536960) (lf 175926223028272) (lf 175926223028272)) (node (lf 130307766132933) (lf 7969714092754625363980) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391835) (lf 828755801064947750) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221798021) (lf 1116978478555529244) (lf 1071975470918910040) (lf 13221798021)) (node (lf 127005338427555) (lf 105558888153128) (lf 127005338427555) (lf 127005338427555)) (node (lf 12101460473106039078920) (lf 675616911396012040) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1859795) (lf 7969759133148945661972) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 136347495333899) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 1035922479140896812) (lf 11745452199) (lf 11745452199)) (node (lf 8781650092566125297862) (lf 855771894291628040) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3326217) (lf 7231871356900223533078) (lf 3326217) (lf 3326217))) (node (node (lf 1261056276323008520) (lf 126453166162006) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 7010591510958326464662) (lf 1117018059967332404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410617757850) (lf 936856480001851400) (lf 120410617757850) (lf 120410617757850)) (node (lf 3424565) (lf 936849888300892192) (lf 3424565) (lf 3424565))) (node (node (lf 12819095703) (lf 864776896133988380) (lf 12819095703) (lf 12819095703)) (node (lf 141300197695649) (lf 1026932871938015304) (lf 141300197695649) (lf 141300197695649)) (node (lf 13208400242012120989734) (lf 127555697999884) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3408231) (lf 7969876236634862157862) (lf 3408231) (lf 3408231)))) (node (node (node (lf 221195) (lf 9060401192) (lf 1044949475913236548) (lf 221195)) (node (lf 10994466657705893576714) (lf 1035940071326973992) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 51132727140427) (lf 693635708220506120) (lf 51132727140427) (lf 51132727140427)) (node (lf 7986798647) (lf 7305793440084505690132) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 918839882200645639) (lf 1812127763) (lf 1812127763)) (node (lf 4362477585) (lf 981879283881033772) (lf 4362477585) (lf 4362477585)) (node (lf 1728707) (lf 972867685371379720) (lf 1728707) (lf 1728707)) (node (lf 3408153) (lf 999900282413105174) (lf 3408153) (lf 3408153))) (node (node (lf 1286173) (lf 126450951569419) (lf 1286173) (lf 1286173)) (node (lf 12819259563) (lf 100062672257078) (lf 12819259563) (lf 12819259563)) (node (lf 17248805073) (lf 999913472794427400) (lf 17248805073) (lf 17248805073)) (node (lf 3473729) (lf 8191327234213792120864) (lf 3473729) (lf 3473729))) (node (node (lf 2617548835) (lf 9150503880653881835548) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 1117019159478976584) (lf 14161584323) (lf 14161584323)) (node (lf 136355080093924) (lf 6124994653782087483412) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359091) (lf 7674737340853250474026) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 8781541988576371720240) (lf 1335429)) (node (lf 55528894275619) (lf 918828887084204072) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840311429) (lf 1117012562409111638) (lf 125907840311429) (lf 125907840311429)) (node (lf 909391) (lf 7453178241490100633620) (lf 909391) (lf 909391))) (node (node (lf 7526974222789667537028) (lf 918828891043889196) (lf 8191327260602071187536) (lf 7526974222789667537028)) (node (lf 95119232770189) (lf 94562832252972) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 765694402843820040) (lf 130306155323589) (lf 130306155323589)) (node (lf 1153058409375531192) (lf 828747003898052630) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10537312389) (lf 119852807815179) (lf 10537312389) (lf 10537312389)) (node (lf 29140480991253) (lf 981890277923356724) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151126) (lf 127554757672968) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3309861) (lf 828750302701420570) (lf 3309861) (lf 3309861))) (node (node (lf 103914386186381) (lf 774704902646890524) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228309023) (lf 105558888218688) (lf 4228309023) (lf 4228309023)) (node (lf 15369789635) (lf 7305586270103599759372) (lf 15369789635) (lf 15369789635)) (node (lf 3457357) (lf 972878685588357156) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483101701) (lf 774704900767711243) (lf 972886383511928902) (lf 2483101701)) (node (lf 125355399856260) (lf 136347495333928) (lf 125355399856260) (lf 125355399856260)) (node (lf 1035941177349128326) (lf 81371712356360) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 958563) (lf 6125057704176870785044) (lf 958563) (lf 958563))) (node (node (lf 1433735) (lf 112159246352436) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 864785691287486508) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 101165404733448) (lf 7449731143) (lf 7449731143)) (node (lf 3227907) (lf 8781370837496880168982) (lf 3227907) (lf 3227907))) (node (node (lf 5972877333) (lf 981896874993221643) (lf 5972877333) (lf 5972877333)) (node (lf 101717107957927) (lf 1117004865827602484) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909840411) (lf 118759604551688) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391789) (lf 8191093047033168429088) (lf 3391789) (lf 3391789))) (node (node (lf 4228112411) (lf 85769020932124) (lf 4228112411) (lf 4228112411)) (node (lf 175926222913568) (lf 1116998268757917760) (lf 175926222913568) (lf 175926222913568)) (node (lf 1062977070778040516) (lf 7969732107153134878732) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3178845) (lf 1044931881713664038) (lf 3178845) (lf 3178845)))) (node (node (node (lf 188423) (lf 94567328481320) (lf 7969876249829001691198) (lf 188423)) (node (lf 1035927981061849222) (lf 105560230330408) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979607107) (lf 747674506507681800) (lf 58829979607107) (lf 58829979607107)) (node (lf 991349) (lf 7969786154746709934100) (lf 991349) (lf 991349))) (node (node (lf 5436219409) (lf 100064618414134) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 8043699245025388494892) (lf 16040452263) (lf 16040452263)) (node (lf 5436416017) (lf 936836688792256520) (lf 5436416017) (lf 5436416017)) (node (lf 3260685) (lf 6494019608349008805910) (lf 3260685) (lf 3260685))) (node (node (lf 10404368998033204142090) (lf 136347495612427) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 9076653869361651826838) (lf 864791188845625398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1567303803656044572) (lf 1071964470836232200) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3359031) (lf 7305793446681575456800) (lf 3359031) (lf 3359031))) (node (node (lf 2214846493) (lf 9150449837458353291292) (lf 2214846493) (lf 2214846493)) (node (lf 9445602264933595545760) (lf 119852807929928) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407277777095) (lf 7674737324360576057356) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391851) (lf 1044943976341749798) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1269899) (lf 125353654517800) (lf 1071984267817238596) (lf 1269899)) (node (lf 11611234467) (lf 125351037157416) (lf 11611234467) (lf 11611234467)) (node (lf 51132458688525) (lf 765693303332175880) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577781943) (lf 7969885233938512265236) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 105558888153099) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544912) (lf 9150611975841031946284) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14564352197) (lf 792724797103849480) (lf 14564352197) (lf 14564352197)) (node (lf 3244315) (lf 8191210135125922136086) (lf 3244315) (lf 3244315))) (node (node (lf 15944730714125) (lf 136347495776267) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466222563498) (lf 8412634131997808754742) (lf 104466222563498) (lf 104466222563498)) (node (lf 14564335777) (lf 127557845057544) (lf 14564335777) (lf 14564335777)) (node (lf 3227973) (lf 828753601907441700) (lf 3227973) (lf 3227973))) (node (node (lf 6644097059) (lf 85769021210652) (lf 6644097059) (lf 6644097059)) (node (lf 15235342531) (lf 1035940071327055948) (lf 15235342531) (lf 15235342531)) (node (lf 16644907236) (lf 7010438369321756573716) (lf 16644907236) (lf 16644907236)) (node (lf 3539315) (lf 882806693846089776) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 8781650074967428808752) (lf 1335431)) (node (lf 55528894308389) (lf 1035922479140667432) (lf 55528894308389) (lf 55528894308389)) (node (lf 47833655337027) (lf 126450951569494) (lf 47833655337027) (lf 47833655337027)) (node (lf 16040902830) (lf 1044919785877618708) (lf 16040902830) (lf 16040902830))) (node (node (lf 253969) (lf 1026915279751708683) (lf 1044957173836922968) (lf 253969)) (node (lf 130304007577765) (lf 1026915279751774252) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062963875027697860) (lf 882787994900283400) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1941693) (lf 8191048005539336503318) (lf 1941693) (lf 1941693))) (node (node (lf 5838659603) (lf 125353654517832) (lf 5838659603) (lf 5838659603)) (node (lf 11363716796102272647188) (lf 112155286896692) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526426882121) (lf 891809487940616200) (lf 66526426882121) (lf 66526426882121)) (node (lf 3309863) (lf 828753601236353050) (lf 3309863) (lf 3309863))) (node (node (lf 103914386137229) (lf 8412490002516081475612) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575583) (lf 105560230395968) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 828747003226963980) (lf 1876069) (lf 1876069)) (node (lf 3244369) (lf 7305793448880598712356) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630618117) (lf 85770967253020) (lf 936859785516154954) (lf 4630618117)) (node (lf 56627600613411) (lf 100061329932328) (lf 56627600613411) (lf 56627600613411)) (node (lf 48933703852103) (lf 15570214920) (lf 48933703852103) (lf 48933703852103)) (node (lf 974899) (lf 7674584206371291693076) (lf 974899) (lf 974899))) (node (node (lf 1695919) (lf 125351036878859) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 8412580083304722071596) (lf 4228243499) (lf 4228243499)) (node (lf 14966989007) (lf 936833390257324040) (lf 14966989007) (lf 14966989007)) (node (lf 3449251) (lf 828752501456273430) (lf 3449251) (lf 3449251))) (node (node (lf 2214764553) (lf 1117004866834595916) (lf 2214764553) (lf 2214764553)) (node (lf 135802505339063) (lf 7114244148) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765561280206010400794) (lf 882809985133166600) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3522861) (lf 7969741125347505913888) (lf 3522861) (lf 3522861))) (node (node (lf 6375858207) (lf 7527091322972686172188) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389089) (lf 9150566950839874437184) (lf 106115691389089) (lf 106115691389089)) (node (lf 1062977070777794724) (lf 828759097855049740) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3342687) (lf 891813892429758502) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1368199) (lf 105557411561483) (lf 7674737355146901635140) (lf 1368199)) (node (lf 22542605918217) (lf 119852807815208) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410282221763) (lf 882782497342062600) (lf 120410282221763) (lf 120410282221763)) (node (lf 991351) (lf 936849887495585812) (lf 991351) (lf 991351))) (node (node (lf 11879587985) (lf 100064618528822) (lf 11879587985) (lf 11879587985)) (node (lf 3288719405) (lf 9150503889449974857772) (lf 3288719405) (lf 3288719405)) (node (lf 114912791199888) (lf 1071944679626637320) (lf 114912791199888) (lf 114912791199888)) (node (lf 3211535) (lf 7674638250666331865110) (lf 3211535) (lf 3211535))) (node (node (lf 120407194837147) (lf 1117012563415990362) (lf 120407194837147) (lf 120407194837147)) (node (lf 136352328261814) (lf 8486367065097252634678) (lf 136352328261814) (lf 136352328261814)) (node (lf 6376054815) (lf 999907975236206600) (lf 6376054815) (lf 6376054815)) (node (lf 3244351) (lf 1044942876427452448) (lf 3244351) (lf 3244351))) (node (node (lf 10625612834976808796176) (lf 1026906483658915868) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1597507) (lf 136347495612488) (lf 1597507) (lf 1597507)) (node (lf 128108608413863) (lf 8781559983183671934988) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539307) (lf 828759099868315690) (lf 3539307) (lf 3539307)))) (node (node (node (lf 42334217805837) (lf 136348502523944) (lf 1044946177512521798) (lf 42334217805837)) (node (lf 26941055131685) (lf 1026940568519524392) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132458639373) (lf 882786895388639240) (lf 51132458639373) (lf 51132458639373)) (node (lf 206716307161204) (lf 7969903248337021779988) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12013723795) (lf 1026926274868150283) (lf 12013723795) (lf 12013723795)) (node (lf 105564995960976) (lf 864791188308672564) (lf 105564995960976) (lf 105564995960976)) (node (lf 14497235140) (lf 891803990382395400) (lf 14497235140) (lf 14497235140)) (node (lf 3391773) (lf 8191237156723686408214) (lf 3391773) (lf 3391773))) (node (node (lf 51129505521677) (lf 819740897712603164) (lf 51129505521677) (lf 51129505521677)) (node (lf 104465551409306) (lf 1026920777310191670) (lf 104465551409306) (lf 104465551409306)) (node (lf 122060287901856) (lf 5534689831825006821388) (lf 122060287901856) (lf 122060287901856)) (node (lf 3227975) (lf 828755800930730020) (lf 3227975) (lf 3227975))) (node (node (lf 11476967587) (lf 981870487788011548) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 8486484170782192386124) (lf 1613893) (lf 1613893)) (node (lf 1630363545428901930) (lf 7674521155976508391444) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3424633) (lf 972878686393663536) (lf 3424633) (lf 3424633)))))))
set_option maxRecDepth 524288 in
private def p38812 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47f43038387055148960e1812ea3fb036403a8097012a07ac30382a321a11cce30382a88e5b0ae406983ad05e11b66138872d0e66202c3de87430db20bc404083ab23f945968b2872ca4471ac4910c387216d487e0558624a43b181c24f521b8b66106a21bc061086d48660e385668ec7038426f43db8f7a1d8a1e9c3db0d3a0f4a615c61318551e463b38790a42f01b40648285007a020290ac2af01b60bfa909c21f217d48460e180c0a41f07f411b520d8152482e05685668c4f0b4c3135209899217aa371c28501924522051c6e30145481e07184bd0181481627190c2a407038c25f80c0a3bb003c8ee86d48d7b1af404252018ef61b2235dc05500e61aec8f351ff8fda1dd43b983b6a3fb05bc0f5478b90161e2a8fdc079058e0302232c07b08c911a603d8468a3f3111c26c51ef836e01bc8f751f7815a02fc17d47d78fae20448fac81f0d4947ce25f8566a3e313342b351ef81de0ca48af51e3a3c611a28f6c033010947ae05682fea3cf12a402a83e523cd47a602a91e7888210b2370c6e10145479635e8080a3c7008406051e1898e188a8efc2d30c451b8637086cd00d11b9e37380a2a3bb1fe435b51db8152476605d82fa8dbb1b7405151a3847609223f8c8110fe2191a38fd1a30e3d475e0258118a3ab02f405d86228e8b1b343a247618fc21d828e9c0bb05fd455e00780a322ae1ad28e8c7bd0e65473e1de8366a39b03d48e5412d80ba04b28e5c05d03a204aa8e1c05d01ea470a3bbc7f90eed47260ff82aca38f03d48a651c580ba470e0e1812a8f071d9c3c151c1877a0bfa35ec6bd014546fe0238297237b07fc11846df8dbe028a8acc0a322b2054a86cc0a309b2436436e51bba33e0eda8dcc33b07b145e60259178a36f1b3436a51ad817646b2137c07104dd46d68c891b384ca1c9c40151918cae46428d8c2cb055146be17283b6a3430aa415780db234146b605482fea3571a341b351a981be0bfa8d3c7a10ece1b6a218c061097a0fac21851a58e66468e3de86d8a3430b2417f519f8ffe1db28cec2c904a5466e33f91998d321ff4408880ea32f104c2de51958ea21c9e3f58726a327017407a812ca323197c33f518f8bda178a8c6c81f0f5f20443d7518b8bda16e28c4c60b0bc5461e17583ae8fff20043ff46e58dca028a8c2c7a90f8220928c1c65b02660c728c0c1e707b1451e06c9146a2ff1304311481b903a206c897517d898203028bdc2d90c4545e60fe8230a29b01740e7914ca2ef09c405191570e591cae404872a8e3b1fe438e5175839e0cf409746cd8ff21b32097c05d025d457e02b80a322be049a8b9c65b063644b433f46d390161b4a8b8c6c70d5145be85587c2a2ab191c8aa87c2a2db202c396515d83ce0f723c0c1ad02e61c6605180830d7b1b7440486d08d771e0c05186bd0dcd1ace38c871f0d661aec364878122b945ae37080a2a2bb4574034477f8ff21dfa8b4c19903d5459e04082f10da645964058742a2c701ec8b0c4bb01811bae3fc86eaa2bf1bac3fc86e0a2bb0014216514780ea06648a346f98fc21be237ac80b0de9456e26285668ef720243bd51598dea455e40586de8f1f1be43f0878e825303d40945155903a1fba8a9c6bb0e3d454640f914f90221f5a8a6c33d0251452e06d82fa84771c7c05186bb0dc908ce11980170475452617880a30e82202436e5147808a02528a2c8230fd318b4360c6c10fd1450e2ac8582a283197c353913fa15a19f289ec06107d610ca89dc019005a08c289cc6a70d8f206c363880d901a1a6289bc4d1093d42be26485668eb7197c85746c58d8a1d6a104c2070412195289ac125194d0c66084820f063144ce04484a6a263198433e512f8cbe1aa2896c7fd0e9b20443a646bf8ffe1afc3b683aea25719b42138514a25313b428051278cea1abc1ad8692a24b438c01751238cd61aa2890c7690eaf20743ab474f8e9e0ec435f876ca23f206c40e874aa23b0c74872c69921ca1d3a3f9c12506611bce3f986468d871b0c379511b80ce148465347ad903a1eb288cc1e70b09445e35f875906611e8e40e87a2a22b0de41bd831304f5444e400874ea22302240f281a4a21f049428b510d85de07741db510b859e09ea884c6030826127a883c5290d5a1a3a882c6a50c56440e40d881d0fc54406335838f065d43fe10081ff06f943f61bc837d00f207fc168827aa1f703e408c50f980f6130c1f98468a1ef1ab434b50f5823200a411b50f387060df23aec8090eb943c61c386a0a1df10fc6b050ed80c210c22e8c5d10bb61952875c0b3017200ba874c6590b52439e34c87c721cb200440950e38402080c32a50e180c2130c21850df899a030286ec6730d29436e06f83cb05fd4366404879aa1af15ec35050d58ade1a82869c1c703d6434635886a0a19f01ec1f6848b09761182866c4bd0861432e34c83af101e20443b550c98c0e431e1c586a0a18b0e2435050c38aa2115429c86990f5a207440650c188aa17fa85fc6570cfe169485ec7fd0f8b20443e250bb851242e634c873b0fd6205285bc6070d4142d6329864b0392072c1a950b38aa2115429f50b18cae197c2f5860b215f19fc35390ad8ff642ae40e881a8d03195c33185230d0142a6082816ca14f195c3328680a14b13bc278802ea1470ba4319425b840a0b3c12d50a185d20a2233ec6570cf9) (ReplayFast.packedGroup 6 0x230495b87510e760e0c450821905194ade1908219256d4bf62d187c10fb14bee26a92cda5464b3424152f98cb61fba97bd2cd090d23864708924a5eb1fbc979c6c10c654b5e3ef873f2141256e06e8098929b0c143aa831a920307542c048e1a252256c28084e125ae25343d887b50cd2156c39287a7104a148428b86a90c964b4c4b886ad0d26046c329864b25a625c41c6812511c20d6c1ac890110f208f403382eb04d14bc63fe9190a5af01bc03984e109da4b5c4ad52ef8ab61502976c4ed0a094b4e8c887fd229e01cc03892d2a5d746443ff86570f714ba604992e782ca069a972c4ed25c7104c28252e18d6215f296fc5590d494b76182838f06614b6e3f787d30c014b663df8734a5af15042ad894ca5ab1efc969c96f0bff183c2ff52d183ce0f5a967c7050fed4b363df8792a5970ffc27f52c982ca152a963c599005d4b06960831ca58b045c28252c38b32165c01752c18c7e19f295fc4ed0a914af60b292bb89da152a95cc07300e217fa95bc38311414ad68cf83b0a56707940f080c0a5630ba414552af87061a82956c73f05194aae3e987eea5530e341d852a787021a82952c1ff04f54a8e039807125394a863ff87d8a53f466433e529d8b16180294dc07501b2030294cc01504614a5e34f849ea52b012404b5201809608da216c42d240201a26a4cd491a360b1469552938dca0f6c1cc5291819211d401f86bc9a930aec15c8d48a51f4a348088449200d4a3621e844320154a2e30384a48a8b1514854528985960bea943c65521c600bc2cb8238a50b032c01f847b01094a0e17d9279817e137a8b4c0df24f245a2940c5790d4149fe0e7812aa127038c17d507da0fa12b425a9078a0fb424c255907ca4fb14ac2b3527b89da153a93cd14705420f4273fce7f026a050c7854e7f9bfa04f473f51d3a3a607aa1fbc3f707ea19528acc071057e456293bc0490a0d0f461e883c90d4149d625e8436a4e707148b452718e3a091a937c0e305fd49b625686dca4d71f54934c0290231499e1e286a0a24344841d7525b87520e1492d521180ba4842932c0bb03d5498e07184dea4c30f0416591a8a4bf037c26f525d836e054a92dc30d06f9480e1cf80c0a1bf0b2c0e992028e5f074c86f427183e209c43978228a4b304ac01590eca1bf0b6486f5257899210d292ac3eb24a71324876525188f6020a927c41b005a08da926c31b0e9a1dac1d7480f81b2203a925c5b324931a342fb42a5854a0a8c35052478b8217d2922c3eb21d9490e191835ea48300b420d523fa1fe08c291ec2d90c4948ee38481dea473007c11846d9819e0ad4038828100661b6291bc6a10c0608ca903d0e3047147f63668068a3f31d243a551ef8ee61a62155c1c503d50a9e155869f054d47b63cd84d8a3d3011c06c82a3033a02528d1c1cf025d459e34c83f18ee60ec21f7c3f107de195287ac047054a127404c50ef83721b7240ec2d9075120663ab874a8e5f1c5439748178aa21e2240ac2b704ba202e064803d050a202a409c7990fed204607a812a901f48a426f4357808a06648fe434f869e19341ab47318e621d841cc480b80da459a371c06d0dc51af603686bc901301648d14781818e1e0235dc4b10d751ace02d86b2900303448fc47f9858247ba3fac04b21e91fae03092068fc312ac8f447db80da47b23eac04b04611f4622590ee80d3015403445a78cb2169a0a9c06f02a5091e02c8246810b01b4042427180e209c20aac06f02a905660378158885b016c216408180da020222dc07308b510ae02d842a885f016c217415780de055a125c0590495093602c824c84930164124412780ae049a22cc07308b1020e0368082863f196c18f431d8cb60c72190c65b06410c6e32d831a84e701c4139467f8cae19fa341c6570d0516a632c85a88b4719642d145a58cb21692379c8010de51f1e40087d08f4f20043d3475990021d62392c8010e491bc640086f08f8320043e3478990221fd239bc8110e6d1bfe40886fe8d6f1fe435b47158ff21c52374c7f90dd11b7640486dc8eeb20243c447738eea1dca3aac7750ea91cfe3ba873e8e531dd439447078eea1c1a3dac7c10f691ea63e087a88f331f043cc47878f821e1a382c7c10e091f4e3f587da8f9b1fac3e947978fd61e5a3c2c7eb0f091f263f587c88e9320743a447bf903a1f523b3c81d0f991ae63b386b88f7b1d9c3df47a18ece1e823bcc7670ef11c5e3de871686171f8418547bb8fc21eea387c7e10e1d1ad640586b48e27202c389469990321a623fbc8170d311fd640786988fdf205434c47b990261a62323c7f70c8d1ede3fa86468e931fbc32345578f6e155a35cc7b90aad0c2e3a4830a801f1ae400746b78d6e003a35ac6b5001d48c60d69230a33b017c8ce510b80f2442a87dc04b21f5433603090cc88c301ec230409d80ea027204cc0750131094e02f825288c701ec231446780f6119a12bc05f04ad095602f825484b3017c12c427b80f209ea098c05d0261025e03a8096812b01d404a409b80ea026a095c05d025542a603b90a882db01dc0b6443380c210ca21ac061086943861f990e084b7017c12d52358c061a82919c59707f904a602e8128a46301bc075817102a548be24c84dea45b0a34915c7510e771fac39d52298936435a913c3cf0d42180c11a51fd81b201d404b809503d6)) (q (ReplayFast.packedGroup 6 0x5ec0b88c50a8a708842d4442d8b5e106a006d4471a61000e00680030859514602e8caaa89f01842138d60a8030e14a00544d888e3be2a25c061289611042238e6ea8970184a24cc81087231faa0cc05d28310476090811d22ad511e220844720494e5633a835b272951162208d7aa887249411b542b84be0984a1583cb1f1551061758d24a87f04e47b1543da876325409d8cc8a877017c02e813d028a3a8a926c305249950e63a6876b286f0bac1db4eb98a1a3ae27d9c06100be33fc7bccf7904c63ecaa1ac06100be10fc2258cfea3f347e418d543384ba097c6925431a7020c6aa17c3e1080d50b61c68358a8570174a14cec519de04e479a542784c2050c71c5425993204dc63c4f3f80be01746818ed502723cfaa11c05f00ba508c64a81431bdd508e02f813d026e31d280dd26f2035404e93790129a8b018402e8d75195214346af48df80ba32a41ad88df027635141df8cdaa8430bac47a541f8a1a243aa0ecd370276326aa0cd417283231ec02e941b8266326aa0cc05d199a505ea0b8139027e37d2a0bce27026a3a9aa0acca502663212a09c1351dd5504609a81391c65503e02e8ca919b604cc6444d4580ba32a41948d449ddf34e477781351cc5503630986a4a8170e3c8919409875e501e3b98826a80b097469454038c0a4a9a97dc38b25f550060b281a2a7ff1d3418e53fd827204fc6ff53fb816e029c17f53f987020f629fbc06100ba3b9c69881391e954fd6130825f1f054fce43188d70486248a9f8c6050b7d4fbe2ca85e6a7db018469882611ff14fae008801f046d4fa615b88088d671acc12453e78c9e194c10653e5861a4f8e1c18378a3fb07240954f4789b247f43cf450380320084013802d214a140a3c6c4a908da116420387770f1910de26584369e833d1c1308f40a7c30b3c14a82faa43f02b490f53df89264f761f68460a7b703ac0bb8154a7b308241294d1184fa0a0413d8d10a7af0e1435051a5856a46929eac1b501de049a9e9c057037a1b929e8c3bf078e0dda9e7c3fb0ca94f3615e824ca797106402585bca56b4ad434153c983d213742c153c7898e0fec23153c5a566160a9e1c7ef0fa617ea9e0c7d30f654efe0958358a5ff0e0497f53bd9c7a39042868deca7771ff49dcc7c50b454ede35890f0a76b19d42f8868ea767190c18f53b18b16168a9d7c4030b454eb69d687c90b4a18ec321867f225a0c7a9d6c75110060c7c9d5c63f0cfd460634f869b23011f5e3eb85faa7531a7c0d281a3008a0262244c07f0fde1e5c24453a78d36129c9d2c57509fd4bf6307858b25fa17ea9d1c58b0f861efc2fd53a18c1a16442fd539f8716181c04982aca73b0e3c1d8539b8092027281ec2db0c5940c68188d3d087a40f29ccccf91f7a10f47df53978f821f9a9cac6af0d214e4e10d85a8a7231354315538f80f601dc2a6538d87ca455a9c5c1251ddd4e263fe867ea70f42ac3535385863a1d54403867c9c5301d403c82ad054e181471453838b4a4e063e48750a6ff0c149bec11106394dee182831ca6f301d403b81a6a6eb0e2403a807726e94dde332919b8cae466a9bac1e703494dce22a85faa6e3162c2d2536f88aa14e23f9c6710fe54db603d807724f54dae009802504614da627190b2a6cf1fbc9b2c6c10c551fa63f487eea6c71fbc3e485a2a6b71f4c2fe5117855a02c405282fe9c53004c01282369b534aac2fe4da18fde1b043174d839b063682198c6650661360e6c18e2902ee36a278cd117104136866d08f188d8b1d549ad4331866219f43628806a6c302c405282faa6bf1b043f7535d8cae4a7a9adc8070cfd3686709817b1b41360e0b881731b054d66167820504a94d5e164934ea6ab012404c53538caa082c1be535180e20ad4372534f83fa09529a6c95b0716025a9a5c3cb05ed4d2616081bf22d54d1e06480d318a54d1612f81ef044d4d0e02280db052602629a0c6670d4d4cfe06f81c501814cf624886a0a677152c867533987960be299bc0df266b071c06053339cbe111c72d5331899610d2997c2c705f54cb625e84dea00b0f2c1df9004885303bc0da80570dbe45ac8af86b50e3a10a4126481b90361fea995c5a9265342f433f53278b16169a992d319018201dc1be4e8f85d2432a73fd2a10bf9393e3168e078d82200a6f8ce7f1be204d40a18f150bf23b626f8ce4f027a37c42fc8e069c9f393c2fc8e8ea31b463429d53238d5a4c861ae8692a63f00cc2388082a63b14dc22c51a58502469298dc44b088e3bf28d2c081234a09ba0a9c1b501de054a98cc07905a2030298bc6b50d954c5602785b3046d4c4e027802ea62307c4141826ea61f166c986c6770ca9459615a82f122ca09ba985c1c901fa04c2450c4c311414c262fe9307871a4c161368376904b1ed441287b30fa6183c2fd863b0d494c0e1b8925aa6030a8406d8098860315b42a542f9860202ac17c52ff87360c341bb52fb812606a286fc3dd21be161296ac5890b494b4e3b387c2a56f1abc35049718c1e1a9a4b7c6ad0d41259616883a890f34b4c4b8852910f124ee2b1846291c313b427f48c18a5244a2450c3f3086d21e696989710d5a230443c88a0918323044708965124b181435048e1924a2304039806d0d42181c49d896f08064bea43cc07300da01c443c82e705164b5439a48c191c20424036807110f2) (q (ReplayFast.packedGroup 6 0x18a43ad549f80c2007ca3b8ceb00ba32846ad80b700a60084008858529361a842d790db0836347c235933d093a181c06b82b71ab23184254803d1a230a14415c82f0d791096a4b88df016e017c02e80530042004400f8d11194e340c6b68d77087212ac6a8947719de07bc415858529361a842d790db08363494235849d0c0e035c15b825d18ce00f41428425105f048c44d482b80be340c0f7805d194e02dc05a80530d621ab42b993fb19b234940d780d5056e097411d8d4307520c8c123871d22d620bc314914084770adc0d7805306520eb4123882b04753446a4b88df00ba10fc21d8ca51ae2353c2868d110ae604ec66b549d90364642688c0b70042004400f858529361a842d790db0836348c24e860711363444632549b803a0044a4cc19b0231525e0308d311a6e10fc69a5493827633326a2c0b9014e351426f47438e261d0aa47c0612383358421d8d549a8b002c07888df1a8a4702a3fc2b703de0a14212546d814e0044a3644258d7a021421286d50e3a0922a1ac01d00225232a08c3c524dd473e12e93e8a38302e405a8d6989fe13b42b34d45801603c446f849711c6435267ac05f056e0ad467a4d1585020a146704c6991ea0ba444d48df817202dc0538061003e35d469c8d5f1a8a10fc21d8d6f1af6354ca3b88df0d361a74358926f11ea137c693849905d20ac444d48df80c2357c6ba843b1aa610fc6b78d4500be341405c80b5014e1604292895511be07ac0cd89698d4224fe24b84de81e3002c4b480f10ad215dc2ba8d3919b635ec05b868d127e349c937948124cd24fe02e8ca9035e02e4053801d0022034c8d584df09fa354ca47846b00be341415b80611abe02dc029801f1eba181c24d8d6904f631a42588d15007e03ce14086bc81e325a400580f101e635bc21c84fd1aa503ce005896901e215b42b580f30872470449f84fd1a5d470602f84fd19f924fe49f91c109fa00740088d550d421a34a3f51c1814e004427e8d550d1a17dc30186050b620264674803d18bd24fe02e893f09fa355464f8cd1035e03543468d0d8956014c8e08d0d00e20af436e86d10bee02e405380210022180c30285b10132118c6748c5f1a9a0a0c2388084a38302dc00f827b0c0a17da49fc6a111c700740088efe91bb02dc05382fa81e715ac0058969003a004469a8d710d1a52244b48d351ae21a3461b8969001634d46b884fd1a9e13e434680f30d3e0174652801d0022046446e88e30a8e064c6b2847518c9238e05c802108c6153a46ec93f126204948c888dd0ff642ac897838d0b870594186837881e325a40308d5b01e225a40308d5f01e702e405a856681e325a40308d311ac21a346af856d19a6035402e8ca1035e017c67f8c3900a6504447189550cbe46443fe87fb21561aa435282c1065212bc8af916b001203c4079871d0fe2170c12648e392d2018402e8ca1001634c46af8d610d1a15ac09291c111c60d9c00e801102320e243509481073646028e0c96900c214746988d5f0ada334c6b0868d0cc619f43fd90ab00c2017c67f8d3123820b0415b8d41239e347a8e0c06100ba328408f800b00c2357ca0880d50d4a12bc8e0541180c201cc0378d590a8e32ea8e0c06100ba32840d7805301461be4295806100ba32840d7801d002204640b7815502ca32ea4b4c06100ba25a4223843d2382420c781856d02723d828e0c06100ba15a42bb8f659e0e04e47b24f5d8172029c24684de92d325a40054f598d423bfe1c281189d173d5c2208f589d0f137c61bc6030bed25a627e806100ba25a422090631df215b4a32496992d241b477d856d02723d624b4c5690aee3bfc09c8f5c8b931ff43a6937a8b8b018402f8fd5286a3f4a289cfa508963e8a1f3d0850896422a005c00b00c232041f38e75089639dc73c805d1bf615b4287c1391c590f9e030800b190239e402e8dfb0ad204f473b400b8016110c220805d07ce143c742856d27fa38ba287c0b9016a15a41f4d1290acd0f9e02e8e8b1d0e380c2bb9410865b02e405384de8017322402f8c7500ba31b463d80b900a6524c63881af0276321c2b48c852896322c255843901aa1a3400584270a1e144c19683e907ce01b4039806f189a320c637854727bd0fa602f8c75016e029c16082b718fa470463c43e7835e1b948a983e6865b321c63d868d00be31d461b81ef03ee0cb463987c30ff616cc2d3867d12d10f9e092824c865b07dc0fa87488017017c63a805d18da30dc029882d12aa0c9c19682c1065245ac8af877f001603c4079842f0b921714a4a432d986e1d6a193c5c7058645ac3bf842f00160fa41f3915f065a0c9ca4ac67d0e921feaa49c56d0ae25246643843f1909523e350948d87120462a45c7510e4e099aa44d47f0d41521e2ca85b8a80b501468354858d06113c3c3c7871009520e2fb85f50b2a16f2a40c0b7014e17dc30282fa823b0adc02986e522a60474123547f823251f61c48366a8f716242d1547982723c32a3bc5b3240117a63a683208bcb17a432485e4a8eb3b9409c8f48a8e73bb409c8f50a8e340d4a37c43d205151b60cf8094a8d716cc9f554698a9205b2a33c6450c7e1452a32c1391ead518e2d786a0a8c3018402e8ead026a38b2a2fc65f0d4951763038093094d516e05b80b507720ea2a2cc7fd28af1d3418d5455a8aa314c0bb8caea8ab) (ReplayFast.packedGroup 6 0x3ea4416806303de4fa4210811c901f03c400585590172029c02e8053003e404c80d880f087a110c7258fcf1c023b8477e8f1324be033c130893f28ee435c76284df1d6200dc2358499036651fc6cd4fcf8016404c407843d088615647e790731d1a24fc92f90d702723dc27e7c00b101e14440789013203610f42218e4b1f9e425c72b4fcf8a22156405c80a724be137ca1a90972519392e2ac80b9014e017c02e8e4b1daa3f3c7ee925f0a223fc2407c00b01e2404c80d85590172029c030805f00ba203c7ea8e471da21124285925f1f9a3fc47eb480f8016404c2ac806100ba203c7828dfb0892497c77c893f21ae0514756480f801603c4809901b0ab202e40538061101e394c947901124be142c80a8ff1a86a137a407c00b037a404c2ac80b9016e029c0308053003e0adc09e81391cee3d8c92f90d7127e41844078f5d09be4a2c6ec907b096609ec94882811fe14fb633f912d0639489e05b80b50d620ea280dd01300c203c4005805f00ba406c81b8eed1f8a3ffc288909784c221ba80dc0610016017c02e84431dce3efc9f6850b10dd404e030805d212e404c6988c9b1a6e10ec697893f29260074008949921ad404e84b80f10016156405c80b7014e018402e8011003e497c8098d251aba329c25a81bd0a22406c26f943f0d36181c24d858118d2226c13d922718cd50fe4168c3b00be340c02e8ca700c2357402986a11fda435c34488f519b2255417783ad064e450280dcd772027002c2ac909701e2404c694948f127e50fc284901aa87f01846b050138ab2497c05c80b7014e018402e8011003e137ca1f8d1f1942142c80986a10b02181c24d889b18d209ec9138c60a87f029c05c84df0ab2497c284843b286a3474a1f90138d62404aa1fc0b70022007c35085810c0e126c44d8c6904f6317c913d2271a2950d6268801f127e51dc24c82b111361a8434486b112aa23d485194219c0e464292fc69d2936160284bc0f100161564030805d18f2320463d8c6d190e144421d8c7f127e406e7f69013a84221ba7f6c6b10d420f1c2c04fdba76e0bea7b5c0611ed63f6c73b844b1ce93f6e22184411d093dae0309491190103c600580f11ed6237c1e293fa9edf14444374f6b8d3a1a7c2ac80b70b020f4493740f180c2017407888df1ed634c464d8d37087634bc49f90d729253dae030805d1ed640dc09e8ee69ed7237c02e843d088640ac49f90d728e5237e030949711be110c6f2c4412089237e81b856f889640d2212c0f31aee10fc6b840f1801603c41e693fa865b4194224908a847710f4221907281e31564078858081e7110c220909881e31a8405c80b7014e0f2c2be925f0c0e0bf2005c0b7001603c411d84250ade110422180f3065a411486d8584865b10f42218425016e029c00e8011065a24fc350882f291a0bf2196c0b9016e029c815926f1bca137a079c23b0ade002c078842501e60cb4a4d8584865b002c078823b0ade03cc221843d00ba526c1968f5b02723bf2196c00b01e208ec2b7844301e6526c02e832d1ee2217609c8f12865b002c078823b0ade110c079805f00ba007c1968ee11daa51dc1308ec5105e51b46cd828510a520be00e801107160462196c00b01e208ec2b7844329360cb409c8f44865b002c078823b0ade110ca4d8f3f047615bc078800b065a217424c827d105d217611d82610016217446f4de184420c84688d3810b512176a1a885c91bf0984429482f888611ac41781391b5d20be15b8261019e110c029801f0066021436a871d027251dc79a81ef28fe048412340f3884a20bc221843d017202dc053805f00ba014c00f86a1127e41c477e8fcf251a15c47ae80cf056e3d6c26f9069035e11ac303849b096209ec6ea80f31fd920be221843d0882017c02e80530042004400f90991fb241ac78690190d4251dc06782610b5e3ea420d803708d6181c24e8de1050a20bca3f456f801603c411d842500c201742b788df089604f478148df8b8a01841f380b700ba014c0108011003e40dc7829081088e034483094770b0a3e94a4d80370d4216bc86d841b202211ac99e8607093a0adc83d8dd9095234422b7c23b01e2017403088df1e0a002c2b78571287d237e11d800b01e215bc2b8806100ba237c7b381391e1124fe05c80a7127d237e11d8449001603c42b7857100c2237c6a28f569bcb0f1485b82fa9a8b018402e81391df103ce01980f291bf029c05c84df001603c411d8425003e51dc24b86a111be50d44b48d450716214c42ec2e910b935160058c39803a004408c496985b609847d948df8d420074008948d00c201749fd813d1db915be21280b9014e018484484490896418c8418581293625a2212c0b700c21ac421288df187215bc8094c3980c24fec807844b2021237e35880b70882110c46f856f27f6406246fd01b212d109605c80a700be0174029801f019e1094220843d0886237c1308c3920e2425c788909f28ee15ec26f8fab1ede11ac24c8037035e51fc6f24c3980ba15cc2b794791ed5237e7ed856f1fb1109646f8061027a04e421248df80c201747828f07089615bc7814425a11215cc7b1423b81e2002c030805d003e237c6a29497084a35742e28d5b194235842228d4b28ee33ac0f7949f0d621ab42b993fb19a6347c06a825d1872134c11d4c3980c24fec68f8c3910fe)))) (q (q (ReplayFast.packedGroup 6 0x342261cc05d193e10e46528cab0aea1a346c3489b80ba226c6368cab18721a34a3e489b913633f44718c8a99fb1a7c008801f0d1a08c44a4d3b706cd226e288869f1a8a1a7c6458cf30b7e20bc44d88bb04422522626c38311351e061c28c3918e60a1462646d98a1e0024078806100be00740088cff19f231d467e84391a02341c2ba868d1dfe361a287c0f100c2017c02e850f0f02111c36c8ed11fa615dc09c8f3c9b0f360435046d98a1e03c436c8d870aee15d46ca8dd300ba018409c8ee69ba715d4030801d0022374c73d86a1023214a4a3e4dd38aea018402e8dd31baf04e46fd4dd38d1a007400894889b2b018400e80111eb238b26c3c6d90f02111c287800901e2018481a8e75210a31146a24d85a9364a026a2c68d29053116346801f06ce4edc3ea46d98f02111c28780f100c2007c6a28d870db207cc0f78d951b0a3fbc6228fa29b2b02dc030801f1fe63e9c14c827a9b0f018473a8e7b1b0b1a346c04d458f0200e4223850f001203c400580b9016e029c030805d00a6007ca388ee71eba15dc0de84df20663d2c2358607093612cc066827b1b8e3f8c15e86bd05020bec7fc46d98f02111c28780f100c2017436c8f09210a15dc09c8f668db303c43c084470a1e002c2ac80b900c20174010868d29023604781900f1a8a06f406782610db220a42fb85c127d2180c259846320f9360605c80a71d0d351634d914291bb0a1404246d9817202dc05a80a700c20084008801f0bde180c30284df08c6188413d809920f2421c7f786d91bad1e06287800901e2002c030805d204a39bc77c81bd0f02417c06884ad20ca1a346a28f57293615e43508d8100c2017c7e69481200e098415b88dd248e09226c0c06100be3f3400f81f303de3fac7cf8c4585321f5246ec06100be3f3415b80530e3a454c8b5935100da3fac6e9829d228d1b662fc86d88f7b16542db47818012143c030805d1df203c42bb94648a27200c341450f801203c4030805d087a110428994710a1e3b92289c067088210f4005800900ba144c7b78efa8a2710f400480f100ba15dc2898df9027238aa289c0f10aea15dc2898063087a0024005801d00221e0428881390f7a1a84417811911ba226c1c48f4305d223d23dec0f1087a00242bb81391ebe1a3461b85128f0311ac25a805d1e023aac3468c3700ba017c7678053003a0044350882f023251b446e81951b2a3b6c74c806d056e1e02289c009087a110405c80a700ba144c26f8efa8a27019c7b7800a8a1f04e42bb8f48801303c402e850f09fa002428984411b023812289c4fd1915002607885130d1a002427e800b0a1e12d428e80b9014e017c02e80530f7a110426f8dff1c9231140de8511105a2554341806510060c9c9b247bd81e2002427e850f001601746368511126202e405384df09aa3212004c0f109fa0022122c05d036606f464840098016143c28980f10f7a09140048c8b1b033a242bb81391c690026005850f01e2144c3de82450a220ffc28e868d0012113c3c288031aff1a0c4aa400981e2144c346800b0a1e1ef41228511037a12d402f8e471afe360424c84931c92395473e807307ca00226c0cd870aee04e46c04d7f896a11ac12281bd0d1a391c6bf8577018a00cc0de805f00a617dc2d98d8500ce04e4711947f1c41361609c8e249aff38f472a424588d612d405b805d1bfe24fc24c85770aea35fc6f586a103660914a088df2848b017463680c50066381402f8def00a6004400f8261056e51fc35e8d851bd9002615b8261019e014c8b580630efe04742178009048a457a723d4811c7f4fec1e6c3cd24cd38f6062803300be39240298011003e098415b947f0d7a38fc6c2c27d0b6608d23dec4130a1e11042898c8b249203c2287c51301e2002c0308e4b1faa39d40308c811cf6394c346805d1bf606f425680d100be391c029850f1fae45ac38e85f70b6638f412f81ef0272091c716832306520d841df8e688a1f0184640805d1bf6143c29580611902394c02e8dfb037a12b40688559016a029c0298d8522d61b9c38e87bd0ac213dc2bc85490a963fc499e9013878e06440f54ff180c2320473d805d1bf6017c72380210022486c03381251c7a3f760f782469b0b029c030801100da01cc0378d851ce638540c78493012d394e02f80611c8e0adc1608e531cd20ef49fd4fd78172018403680731b0a4f7c7394fd589fa03c27e7c6130b953dae309838f2681392e07884fd00c215dc02e8c810a1e37ea713c0b5003a237e1c2816c8f0f1e1c226480f8eaa0c822e2c54d0a6e2512289c51301e213f42e285771c4d171602e8df5027231ea289c0f100c213f463d8e5d0882397a210c4211a6211248124421888610ec69740f18016156402f805d003e03c440788df1ed610842e284b5084a144c6928d6d194e340c06b82b7087214446a8882d28ee4f4c677915303de097412383230652350c913857c8a27171421285590a12144a2e2c0610ab201746ae8ca11ac2142c289c57d0d1214944aa442180c2017421085c50a26112c781900f0a16425a289c06107ce17142ac805d003e42048088f05088e034425682b7037a4184a3b8513006e02d4053806100a615f42bf86b103d605bc0cc8dd900da0a148f2442180be017400f84b501e610f4221844120d63f64786901928ee06f428880cf04c2) (q (ReplayFast.packedGroup 6 0x25560378073014e00440cb934d091e32f245dcc5f0dbd225e13791d126a1171605b85c48e3302dc66e85c58d1a49bca4083cc879f002409a8009026e00241e781090a0d1096325865306b10f3e3c080090212211c0998cd90b8a02e405a8425079e0fa42be44258f0200240848847026633642e28d6d0956109402f8d03016e02d40538053004200440f5816f070a225c34d90db0b5e349420d82b701ae4324235849d18d2319c091806d00761c6244bc7811ada12ac2128c3b00be340c00480e9108e1a8471f86890ae634946ba82b701ae06f4288882d12aa18a48af83290eb5171605a80a71a1624fc6b3857121ae35d47f6851103d606442e28cc0908f00244238897026a04dc69b4897908e1e0402e8c9b08863bb2423c009021250643c0805d108e326c22085772825211e004810928321e0409a8897108e14442b68d38912f002408494190f02225c6974847801204d40849419016a029c69d884703d615e41c286a10b5e14a42fb484780120424a0c81e7108e044445d49698172029c91748f1927e02dc0538fdb24dd1e063c0800900ba018447881351dcd23c647880090f0204d44b44d0ba252433a4b4c06100ba050c78248f19a1600243c088f119fa00d4030805d0aee3434346946b12d204d40328f031dba3b046968ef31b0a365c6c08d73031e03ac74d4d8580ba018402f81351da200d4029806d050a091c088856d268a3c1c38a84ad2691091e0f782b7101635641d586d50e3a490c1234d7380ba018402f8ed1056e15dc78180531b02063c6b98e9b0df201bc0db84d30145360605a80a7002207ac04a8097093a4eda6b9c05d00c205bc0c7925d1d3534b602e806100be3b44a358ec103de0adc34680b5014e008400883bf1a5a07ac191816f048e1c6c3698d591b2e31fc2d7849d0835356614280809a5b0efc1b04d0d826a018402e8f089a171e0400488f11a1604d46864d0f85d20eda686c06100ba51347814d0b821215dc2834cfd87964fea63fc0b5014e07ac2bc8c65833a1a82478c0090f0223c4084946091e3002409f8780832f029c008819711e125a64b480611f6630fe12f8f86905f004491c478180c2002402e8d3119421e0461f882e98c30adc0514c4d82f6313262fc07103e61ad2626c0c7010530fe0308c3f1aba0174650852901d231340f38366989b017c0308cff00ba328405a80a70ada07ac6af83cb077e15dc0de8d1f1a82356c15b80d7065212b4416915e987f018402e87f9826e32823c0c00900c2017465087811aba142c6af8109017202d41f4478180c21fe46ad800900ba3284698802100220494099812319a615e42b68d5f0a5230fc35087810c0e181420d85f7064d1e06256805f00c233fc05b80a718be1e0415b82c11a3e401417e478198c2017c0308cff016e014c00f916b0e3a31343c04c61816e018400f80710f01317e05b80a700c2035c9a58d1e989b07cc15e824d0b8217d4a274c458d4230fe1e3836691e30e0c04a48e38c9614023fcc00900c2017465087f9105f04cc66947f980c2017465085710aee357c2858d5c8f0716dc36cc64f0a09143e030842f99a2335c21c8cd2864f01846b080f19aaa10e46b8400b98ca10e462f40098a1e0024078800b016e02d4030805d00a6007c36c832711c610bc6a58cd3194232042bb8d85037a356c1ab84ad18c200fc065847b21b6347c15b86bd04fa0a043c0c27b1a1d10be05a805d085e31fc64f8cd1037a15dc6c28d4f06ae14a46aa8c5f0196343401e8ce90b6217da217c559085e15dc66e868d0f02332c9fd8d8107991e0602e842f0aee32442888c7119ba1a342ba86250d4231144178781189918962ac8d80885f0f8421c84b5017202dc05a80530ff232d466b81bd0a2236141ab8c6521b6348c4788783085e17042e386251ae523c603682b701921b9a1abd169228e0a741ab48e3864e143c00480f100c234c46978ccd112f10e42bb8d34864f1b64287800901e2002c03081b3064e31ec6988d2f096a10e41f08d35112e238c62e882f19f9238e36d80b9014e014c03680c7007e1b9c16082bd09be34b4685846b010605cc1b98cb6912f0184698805d1936144425a80b9016e1e0c21785c10b8e189469e43278db2143c00480f1001601841938c811ac2238c0308d4b1ab2318401f80c7036607542ac88970aea30fc350489780c231846a585831ab61a6c358847b188a129c9fd88f10562347c17488969ab31a340ea8559105e33f42c1869b188a520a67ec5751b0e1a82417c82f28d930fe05c80b7014e0184029801f09be11ac303848d04f6356468784b3057a1af414082fb1a3d0c9e287800b064e15640ea869b0b06361c0d9805d19fa32ac63580c7187d361e05c80a70936137a67ec0f10a52002c2ac81d51b020c9a44dc2b719f90c9e00580f10012143c44d86a10aea32d42888326996b017464f88f588723292193c0090a1e03c400586d911361a842ba87f90d621a2c25a81b30a3a255447a865f0cfa200c3608d87064e129a3fcd44b19090c9e32b88f5105a147405b80a700a6076c0ee8847064e51740c9914105fa31a43fc8cb49b0f195c416800b096a06cc078851d00a624c426a862b03ba0c9a6c0c69b1b02160a61fc06d01e20024287800b0a2214a425a86d90a3a014c61f8d55087225541938d458d06381c3154cfd857a) (ReplayFast.packedGroup 6 0x19dc2ca85e081e703cc6b887d11aed03ce07983e68e2f4e5c31647138caa0fbc36fc59d005d189632f87168c3f0f8c23684588c3b0ea41c0837c886f175c21b45c5840a442a287cf7904c230fa1e7c0fd22990db61b683cf1326087c4cf43cf8432086c4d9436d92f6262c110897c86d7187405f861e848b184c35388210eb21f1c19786430b9908a6324864f04120b2412a4053a76e07aa005c6610b124eec33f400980ba014c00587810012211c114844308823c341228f110ae2091a122c05d0452110c1228247827e3ac2122c229088601742208f0d087a3bf449f85591fda017c76a8f1311e23b8413089691b3602d405390d728d63b1414281eb0716214a114c05d00be329c64a843f0876329464f8cab11e232641148ca90a1251ac649825d10dd08a602e8ca70ae2065e0a08c9081db466434140538016211c3c0800901da065c21e80530aea15dc02e86a1127e04fc75540538ad215dc02e8053045206b40d881b31d3e0dac77b422980ba3acc0dc81bf1d260dac7544053887a00d42b4857700ba017c029813f1d563a8c75a8eb312d2171425a8d8b1d4a01b40628261056e1b7c369871328d63a840f782851ab20444113419781da15a42bb805d0016211c3c08009192232a4122822912aa065c1b68247189d065e25a805d014e00444b4934d032e327c235848f191e0f8465180eb02e214dc22c878f02a9091e02e800b01da1e0442385770ad232a412284b51922002401d80c702f6091c65543278a6e328a123c05d00be325402985c519320adc36f86d31ab20204649827d105d08a634f893f1871047636a8715045103b6005824700ba51443c0811d01da51ac64940ed80ba002c1238ca5108e1e04a28868d0012391c64c80d70956017c64a851d00a601040f7825d10fe20a443782b7084e107c33193e9049219f438d87fb100a1ad43d186c301da05340d98516848f1e04005811d00ba211c0048109006a1104787824727fa3aba123c68d00ba017c7698021002251ac2bc8ec304be07bc67e8edf019e0adc12385af083617bc235849d0b823664124871f11b9091e067805d00be3b4c12f80b5014e1a841e381eb18fe05bc1238d98823b017465a843d08823bea005c009026a04741e7800901d2211c3c081090266002a078c4391add002e078850509da1894287856d0e3210e46a98511064e251421c80b9014e0084008893108c235342388537001632e40c780968e3315b405c80b5004200746b78d4f0a222514193893108c2359429b8475197e002c0c7816c864f0c9c61b85790d42129c1e38c7e8c4b03c405c802109a215dc2ba856919b61c642888ccb128a226c31286a11c4e32bc29b8cd508c2123c6228c5281e31a3442780f0823b002409983cf108e20ac0048781023a31440048135108e20ac1e785770d1a04741ff851d0f02113c3c288030ada35bc2888d7e98a303a4084813519ae24fc4b485c518a6332c622d34700be332415b806d12aa15a4a0781bd096a14448af83230652516c667482b823a0f3c004882b026a226a45dc54b08d1226e6b8884f8aee3372415c13300111c5e89f86a4823b0024099811c824307bc8e7411d82421e0422083cf108e002438b8579023a20ac6358d81093a079c63f482b8d1a20ac416c5af0bed20ae05a80a70d420f1c1c281ea823b0f3c2b685790f02110400480210022106c294882b18d651ac08e804118a920ae05380111b0202640f3860518fd04761e78021002213dc20d88470f0212ac220805f28d616bc42786a10a92342c1e38e2718fe31446318c5718aa316c03781b507ca07bc12e80d702391c5e2558441014e017c010801119923374629868d1c8e332c06b82b71056106c04c80970b3e16bc2d9827d0716331c350804103de09742b5822919b61c5c288882d27a520ae2208c530926337434684d11135064638d824882431e0422084d1079e002407488470076032c0c885291056337466a84710242226e88485f68243017c66480530042004420d85af0b66331c0908e3f199520ae2948021002215e42b6882b0836226c2d78c44913711046b5944508e21444498482b8ada032c03e806d0956110426880b700be014c00f846b0946181c13d882b1a0e35ac68b944507ca0af462f81bd0dbd20ae03680b700be014ca3590db105633dc6938d211a12226c0de83e5117520ae0298cf51a2a20aa214c0b900421244231419180121e0442383cf019600ec22080e901720084294842919ba15b4a2285110322118a214c3cf00121e04423852909ee032c01d844101d2017c029842928d615e42b6884f08d612440c88d0b0a22349c682812119e1213e01080b9016a029c008841b08c216bc2a590130d4110a61e780090f02211c2948021017201f422080111a1a106c23085af0b66331c214869d0d6215ac7238c6919b510a63c0844100be33240f780cb001200ec03e806d0956134442381090b06342c2ac8547199651540d08caf056e213c40a8429071e5272686c44100be332429480cb0076014c23584910826342c66593eb0242331a685c3cd06cd04860f782b704ba2374a3f86d5024249c2634c2b119961444634419188d602d405385790ada4cf41e381eb02de064404183610daa0c8c37593d5024e06f46614c3b8a8e05b24aac5750d410db6037806d00e22554628836d18b1))) (q (ReplayFast.packedGroup 6 0x16449565411a4e64c9a3cac3ff0f294e0e9c18320a81b0c341d28376a7d3034c09053df8cee1c4a9eacb310aaa26ca9e9c4ed279f013c0258504929b196c4a653cd871e432a9e1c61b274245449a053bb861a19d432a4e539ca609ea35fc6bf0cfd4e2e186837ea7130e3c9265329a6524ec2921c2db24854d969d09151267d4d463308663183d4d361108ab2a697087c9264a138442087c50950e7a1ce4ec29a4c2530bd5394e2cc8e52a5ef1d5497b53478f821db29a2c3b70a3a07542bf533f8c36199c3525333860a525297bc63f06354bc613682aea5df00b413d52e981b2025296dc30506da0c6a966c26d25fd4b2e18692ff073619d41ad85c506a14b1e1d39318a55b109c28f92ad0cf94b163b387faa55b200c3e685caa557075495452918b12198485f4e598b22186c72c52818b7e16e420b92c6a4e74e041905267a8123cf292fc30d24bb19dc1aa5251844241ee83d90a6a48f1714455524383aa0eda91cd3070d4d48be1109227860a0c6a61fc385187d486e1fc93ce901f203c34c51fd8fde1f4c9d051e587024ada8e7c0e305ed25364a68698a3770e04186839b06f1469600488d68e9f0e3c3a7519985b60ab28b4c20f055d457e06e8096a2b313442be51538d460eba8a6c4f502d6152a89fc21f25a944b632d929ea2170c3498744c387e6130c23143f187e2209a743cb531d0e2caa86dc1c1038a0dea84bc30d074e0dda843c58b20fb439c2d2507b860a516283cc58b278540ce1fc810521d611a280dc48b097613fc27784ed08d1404e33985eaa00b39a433e4e9b985e308c5f88e9b18693fce89686829fe319a42ad91709fdf11a425d84a69fd702f41d44fe38c1e156c3124fdb882a4b127ebc387256d3f563ec87c127613f4e28e92ca9f9f03dc08c4fcd8cae19645a7492d801224b27d9c00911d13e9e00489289ef3520c2df4f6f817e11a274dc6131d353d76084831c9eb30c1418f4f1380423c4a7abc64f0bc13d1e8dd867c9e871efc3f14f3d8cd60e3c3534f13817211a2783c3fb08d132be2c886610fe24e2231cccaf0c6e18e43008effa78214fa657c80d25b61eb4657487f8cc221fc9d04ef79d82388671088209de7184c8a04edf839203f40b64edb871e2c32769d4590d051d3e3a7937a9d4717b42ca8ea28f7b17b43de4ed1a29e3b3e3f2862a9d871a346664e9b8ab63a6a760c66728193aa62c588389d4719cc2f04e9f8c262f1274dc427211d3a6630990309d274ccc63d4e878c3640c273ecb11071e2c02737c125223539a62f487fc9ccf156c9c54e63843e4eb240dc81b0cf9396621385ca9cab183c3124e5383fe16f2725d0ed0bd539262138e769c8f183c8a04e3f809e129a2e4c5c9214d38f62ff860f1c4f1f4c41186a69c4b08bc2de4e239cb2399c3518e629c431ffc8c84dffa2260c726e9c61326813666889937a9b2f083c1904d958f124bc26c3c0091161361616382fe907f002441f4d81a54217fa6b2c6591ac935fe0ff82369ae7191418e4d658b164b6a6acc0d11e8d12262aa84889a5b06dc8ac4d278cce3f3a3c6c3e30f19348606491a498bf01649a446bb81a21aea46ec03d11b90cb602c8c5e847708ec1964d178196494268ac2cb267d343627192ee9a0b0e14974489b81b249ca3adc6570eb5081e103889a8c3f12a430f4c3b839a30ea626c03b189933f616690da99ef03f48fe4cf5819e4d1a66ac38f2245333e0e9881c8fb703143ed42298ba608a22a2c1cd0a8932fe24a829d196b22fc65a80989973119423184ed07da141265ac017003209ec05f84628d67171c3594caf8c8214fa63fc1650a9930fe0b2854b0ca60df245fc0ab015a09ec0168462915b133416980c0890f120c24388be8f2b04242824487987e1564456865b00de01cc03687ef101a1e5c3d684870a7a0ffc4ae879511c122fe24188ad0cb601cc03687ef117e1a6c26887950af931ae16d83d898d308841464c5798ae228a3cac51d187e22b4294807300da24ac4bb84d5090a1a0c3ff879498af18144b34c5383ce160a61fc07300e225a42ff4c3983fa094a4b4c65b255522fe3cb8484915b196c0398071115a180c49e88bda55617fa456c8ad0cb6259c95588b980e601c42ff48b3a546088495687de915b22cc4568607127a4a8c2c587d90f8220e443548b380e201b4110828d0e7e196c34c48ad91464a8c2c587d90f8220e442a48ab861a0d4241cc21f0b49120e4b48c39090622cc039806d0c0a181c45f88c71172100c97b92a2890722cc4b4807300da30fc45c84d5090622b417488870c0a22fc46384032599120e4b482db187e22e42aa883923020e342a888bd0906233ca4e87938ab24af2241cc3f1172155441c896905b646041c6869b0d3e079c1ee8551117a13b445984d500e601b4294835b09fe160445583ff0ab2120c89190ab0f2530fe61f896898a313fc3258692988b183c3154c3f8c0e30e644382e710b125a6463860f12d2221c039806d00e20a2c39a8c378f7e17fa4b4c605117e231c9518945a29e1f94316493f84364b52498c2c904b123c60148015046d226e19b825690ff4a8433e486f8c66381c34148538ca60d52427c0dd0135211e26386268d67000c359482b83e64f32414d04320a617e47f447d1a82e34da3c7c0e301be15fa3c0c67708651c7e2ad92048e33184c3078bec87cf) (q (ReplayFast.packedGroup 6 0x35c8a451f9a61e51cca774fd3844219648fc84e104421994182831b0ea21d543e488070b4e3f4c33e55d98a0a0ffca18d431264d575e32c82210f72566e3e0911306420c6c08486432b361412a28c659103e2084a2887f0abab51645a455b787fe1f042d354e182562edcadb838d29c152b65788bbf150a0b94a5687c126e1574e182866b0de55746173826aab9f183ca9691510bf957368d384d8ab971dd436845138f92144a843c6590f12203484387e50f7e18b4ae4c27f2b253f567ea9592912f0ad444b53338cca4ccaae3ca9516362c545138663043642f2ae2c65901d942f633e90bd26e1570e17e80db01be0692ae0c3b1233e1a0220ec41d0bc14e1e9c387e2a4cf0e3c3079266ab7f0c74a4a8516ab7b0b9caddc06704d51eee271855b0a75158605187bb0ac151ae186946b115556e6175871726e147e618291f8ab6f19a4271855b231a1aa2adad347075d56ce0998516a9db0e1401494ecaae3162c40f88230f8a1cdc8a786c1264e0a3c2fd95710c5d407e2ad901eab6310e428c55af8e921f0c9b855ad811e06a2ad5c1250a42109c78251e380f6478aa28c4e128a1516610f9458ab534c2c0968029062a5182ad3c60f2b4b1a94ad1d16f26e15686ac991510d55567e175862cab3b1e243b58d0eab370ffc2d3557180fa0ffc2289570ab33183c33491f4ab2f335488fd11f244d48b6110922ca03f183c174901eab2b183c713ce272b25543e307950f2b27162c2fe550f8fb21f4c88988232a1e0c72ac8c63f2239563e2c5958aab1b0ba4a05558b8c1e17f2ac4c21f2b014d4e9a99460ab0f117ca745585892a0692ac1cfdb081a53a2ac0d2272aff4e049b8557d860a55ee1109579a8624dc28ffd1ff0c6555de17490a32aeb55641d75573a72e18caab8c4d109414d6e3f7858b26b555be3a686eeaadb309c57785a90f820ecaab5c5910cde1834ab4c2430b99559e23484a0aacb131c90d8468aac74f042fd556195ba48bc5bc527b82ca49eaaafc455090155761738630aab71354240550d8cc65432aacc6c10edd422e213908aaaaf0404096555585d62ada89bc451226d554e17482e714a1551631687e52a8a1f8aaa8c4c508c9553e173862caa9b12ec232554b85ce21baaa4c60f298d551e22883ff093d55168a790ab2681550e17487e89b430ba46d055418f5a14eaa9fc2eb143554f602481a6aa77183c79e55398b8a54de19d837692cb0df44b28378aa6b199c5ed553385d218b2a98c7670fc54c263f287e3229e42ac35286ab0c764c22a97c7e50fc6453c85585ff260e52aaa96c60f0cd61a92a95c60f23eb1e248fa552987524452a93c4c508c55496a628e072261548e91382191509548616b8252aa3f0c1488e551d83fe538aa8dc5950b7554660d181a701b20262986c595261939fe73f867ea45b48b418d551794ce086456955158c06006404784171fdd544e1738288848b19ac12255118c1e1d6a7fdc3050cca0cba7f2cffb1b923f9401e8d20aa1f18fc353550b8676542aa5fc0af297d54362c8860d2559006e03b801b29e5542e02f85c52a1353a41bb5507803e083413c80c0a9f353e4a775505a1da1792a81c077015e02c41d494f2aa0301dc0129460a9ff04ac1a754fd822a1412a7dc5910c1a17f2a7cc0b704f553de0e281a2a2970ddc1ec82c7229553d632b80eca9e70de41bd807929d153c603b807906f53c2e0928f0aa9df0e14a74802f29db0584a3054eb85d252b2a74c313062a00ba88ec65b2239539e1748af09fdf3fbc25254e585d20ebaa71c2c704f55386a358358a9bf20343d690b2a9bb104ca6dc3ed08c535ce6b9853aa9b3183ca2f53418b22186c98493408d2b17b434a54d78c264412a5ac4e10c8a52d2a6ac15106f145ce182866522e5534e32584f70d1d5346a0486a6a77f0e6c18693bea99f086418d54b188aa154445e87ef101a09b43e990ab29620ddaa66c7ff0cfd532e30787fd0ff6453c85585ff0a5e517aa64c55b28bd531e72791909b2f04246cb54c58c2618aaa61c30d260953062f385e3099643b2a5fc0bb03a64452a5ec60327ad52ee13f862ca973156c35254b78cca19faa5acf5d0a0945ce1079172a967438c11854b1871a52aaa57c675061a51e61c29478a95b0e1439c876d075e0edc1c681d506ee06a4136807d051552ae30785fb0c761a9a1d9c2e9070a1ce43b690a1051e09b403e837703520e340ea83b2a9530864913547986f20ddc0ae816128f1529e01783130e2552969678188a48f4bfc1cd9246a947044419054a1850a0c82a4fc4271a4d526e11094998cbe420aa4bc31b292b1d343d2549387da119aa48c7a70f6130565778c27044230543319082a8af2ef45778c271712493617482212499420e8c890bf0ffa190ca2b506d808a02526b7d06d210610f46b7548f82121474734ce690d05523602693dea59f196c967548998662bf461a8b930442489c9c092d48e9f04440ed874ea8ff0d8c1eb547d97160e3c5df54798b8a4efaa39c6770b3a1952a38c221043e288aa36c4e3184151ae2e28376a8ab193c3259454a8cb023c20a84a6a8c30df41bc82d104f537fe32b8dfea8b704941108ebea8b3088450d545584a217aaa28d1130f820c7c3ca85a6a89f42f433e544d89da13fc894944b87da50fe026841aa86b04249bd4dffa25a1ee431f8dfea827) (ReplayFast.packedGroup 6 0x47e43e494ad099e3e5429987ee9d370e140d48089257a3a640a8852909c23dfc92684cf8cb20e14a56879515be57245fd4089874a0e9c1c28529257a229ca328089264a3a6c8fc850506d610342498433099d3a6ea3283a5070a14a495e88a72a020e3427b90a5093e114487c91e128aa3a6cb1292d6a50f0e14294856b257a1964084895f250e4f7e6178c232c12303a943c529070a3c1e7bf924d1e0d47e61c2950123f1493632c8fe504422ba4b048af09e0f55fc1904e99a57a0e34294838528c20df40d1802d041609b427c865528e619743c0836b2b2a3a6a4bac0510ad64af42bc85750d360e34294838506c23e74482815d06e60ea440e80ab017e0b2c16a89751d32119478381a91f234d542824f0782de064c1198f069eff2c74552930916913c1e7bf95d51f213a6634d85750af215ac95e890502ba14a41b08385114e53b4a80946512be06a428283ff081a124ca778e990c92541c10793270f823c1ca18830516c60ecc55a4f07963a0ecc5524e99a94e58da4bac64b0c9e13bca44495f89f213f40c993a6920b0e14a3089650346069400b802d015202f427e8469093e0262028d4ed070a540429486a10c1201447ed8f07074e0e9463f8e9906fa229caf9915b0a0a103499e849d27be06a41b584330ada133c95948a792be25d44829309114d456e27e818d0326160c8ad84a09d330e941c68529070a09b41b9827b26a600b4a39865d067e1e0474c84fd093a069a74cc36b2b2a30d474c8bf09e0f0e14350860900a23f6ca80838d0a5224b41b08f070c921974789815d02ca0dcc1d480ab017e0b6416a85671f3a4b5c9268505081a125ca7785832a0e075410793710f861f2c3d1877307622d8c8878bb6a49b14a40c68583091a17827cecafd16aa2e4c9268bc89e270e144b294bf03c25852783c52906c20e14ad4892d0d4218240288fdb29da54049a98655250e05740b2837328b60ea405f82d91e0e17862fb882880a30e14350860929da0e34294864b0c9e13bc27684f92c6a05741b9948900a206a4b08808f092a15642b390af21d61334a2a85ef06ce20a457e8b5518460884334962680a314a4325864f09de13b427c963502ba0dcca4483a509ee0e340f285770ada063c17e84a121f24784ad985e11d3614a427684f7094243e4789845109f20e14a80805125ad17862fb85e09f2b0e14b124051870a3e541078f9d00a242927ced4552c493e561198f831f2a18a47ce55b3874a478487c8451071a0e14ad9833b25ae17acb12548986c20ea405f82d905aa11a487685eb291258de2f78828ac6b53b41c2946106fa068c13c85c503c20ea4095836706a956ce57e8c2f16aa2f2461182210ab656cab19c3611dda413c8208fe70bf22e4c0928c22ac470e14a3080172a315816b11818d0b010ff63288653022e13f41fe94e8a5df01249aa841b01564bbaaead5d508aa3f96b028ade9eff3dfc7ce85f91f253e467e081ef1fc936ce7bb8f831b663dfc7c881f3007e3482a2dcafd16aa2e4ca2d8c22ac63162c2fd55ef8ca60e149bc95eeac5f13f40cc84a09e67339475f81391e655226a448b54ac5b284c58e56278d52207c3e2962715fa2a4449f8c349a9b11542018d4cac572feca16c669285953865d68bbf0aa25382b14cbbf07662bc2b13c60f26e245bc3555625a7862becae48c20ac47141c24b857ca21f156c8874c6b9c8e585c1c68c6aac432c6c561925116c1587ea9486a0ac3b154494f561b85960ea2a6fd4df168d3b4e76986430a2558661c783aeabf357e41bb55df8c1e4504341838d0ffa577c1bb56178c1e393c341510f89c6443ab0ad6110349584e5bd852d175954a6358830d0ca60e140b292c90a9e15942b1857300f6118c0d29529003202ac04c56118d42126c2c1560f977e2bc45c5947d249956161c281652b0a153aac6c55b2b19515e5de8b89071e515ab02c21b14e53b3e3e28ece8c8f19ac1c796048a5b088432c866b129a48bcacb83050eaa14b4323530985d2183c84393090c595836a80837928c20df419d820b2a0d55b6ab68bbca2b315648ac560ba61218aab04c55129a9581e1c2815d297d57960a89541aa822032ab8c6692bca1a9296bc385177e2bc460b82e90cd2183c5a482212ae21a9c1c6837704da4b5cac956058c1e580e17494d0ac0319a43358b84aa5f19ac2ad84e3024a5794a9653098c1e4c24297952eab93183c334855b0d4a4c2440f95a30c5a453cae4556d95de55b41108b46abff1e2c3ce55fd874a0e9c63f55fb8ace136c2c255af8b16196411083052b5d57e61369592a31b19a42ad84e3231a1a9291cd2392b250c2e1c2816506f20e741cf8c7e801f0c2c00755f7871e1b1c6e94c7f870a54040b294612222007c060845d0ac631faafac403272557ce26e84db0181560e3299582a9ab156ca6a55f182121402af7d5830a0957b698383aea9bf2e249288aeea78317ec9e0853c8f2b1544a6f46df8a4a4ca43ca93848b37166c36f55b38cd2138c1c6833b067e1aa4a1688210e961da43d383212b660ec2af5c60f05d255c435254d589c61fdc7f887b5071a535429d542d8f4642ac271855b0a2e1aa408d942cabd3103428255e78cd2049466a95e5a30a145aaf1ce2129b15786280818d26a5577e136914f2b25206e32f881a8a27144c2d255dd965e4ebc59155db8572))))) (q (q (q (ReplayFast.packedGroup 6 0x542c1c683af29ce1544b1547d1861a0e141bc81a5074e256c04c920b0afd0ff61c286a1061a53b40b790d70ae606640c691c521fa0de41be8f1d1d8a3eac7d48db7074a171403781b502a6015c25680cb2b863dec37c8c611f15088e1c284ed02ca518401683fc801f14c4186820b00a20e1474c800f15fa30bc5aa8bc918460884334855b04460bf611083210636042432185072b6e0eca111c7510e961cec85590a1260e1aa2007c531061a53b4028838504460bf400781a302ba04ac3e8400f8446003a17ec20b06cd003e105853106460c3474c92d7001e01441c28109022e0bf40ae819308ae232c27f83ff081a229ca0891f9044210cc2f78afb15d2422c56948cb89de13ec7f744578d3657ecb0242fd870a0de41be838d04da543a111c20b0a620c8c1868e9925ae003c0288367061a53b40f0812b03ca3a641c2950102de3bb4111818d031e14042838e611b9a192c2778415007651e445383a506e653bc17e8fe703da34847ff4223861a0c8c1c2816f21fa0de4a30837d1e563e5c1d281ed0b8a054c10f82fd1f8a1bdc7ff82b724e1003e2c58659163a2a9446588cf168219a4271855b0c1e57ac35295710fae088c10a881f08ae047c00787f09d330e140b292bd06f251841be91112c0e158c00f93189b672d24a588b368f6f0e140f0818d12c914c61c2805104161edc30486a11c4619646d98653060654a428084ff0a6204241ff960f282244742a88fe49b670e14028820b0f6e18243508e230cb23c6c298960f249a36cc1b095a91f2e43f40ae8e990ace02fc26684c5254a58ca74cc57f20963a6428381a901ba4d5274ccf970212045c19082390eaa00b434c84670a5e41026d9c38503c215cc1b08965209605440c6850109c21e542ad8bfa8f6f3c1c78d835f0f6e581c2b380bf015a136c26682fd1ffe4114314904e8f6f388c7838f1b25ae0d7c74c858b0cb20e142bf901b09b63dfc3db930b2096410429a8db321da3cce277840d09fd36ce776904b208240dc29785110f72574c5c247b7870a0de41be8965034a09b40e7807d0f6e36ca78dc38502ca4af4b0389649d333c1c1b08e989e0f0e1432984ff1fb61034496950329d13a661c295a91dda07844b2818d1cc204d469b420b80a21ab4105864d061a4c82105c38512de18243568051041608cca5783a7074a31fc74c8e9b870a25bc30494af074a0e9c63f86ad0cea1a4c19d81e51d36159c26695e10d5a193c9da90af20253a6e1c2857d2c0a136cb064e87870a25bc30486ad295e0e9c1d28c7f1d0e3a66afd85809d0f0e144b78609074a0e9c35686750d260ceca8095e10d5a193c9da8d872be64acc2be84cd0992404a4bac4970b09082e356838512de01443048f132c0a05940ae8567017e136c26684c9075216141bb818d0b8a09ec28085070416534c80985f09277199c610453196822d242ad8b411692481459b43fda57a0b2e49d854e80a30e1402882cb07fa1824350856b0af206a4298830d28f20ddc32592ef0a0914c61c281a302c2057409581a900fa4af429483611c4625d4b078db3044214c432983032bb114c61bb826d0f6d0ff6165852907fa24b4af743fd870a014429494ed06f20ddc0ae85c5025614c41c282cb00a20ddc1bc81651cce14a41fe8e229ccf005c00c8415011e09ec0d480bf0aee559a711cb9317920e3c7ce43fd8a520e14028837902ca399cb07837704da0b2c2c583fd035201f43db8ae9156a156cae747b7a45a0c14ae48b8487fb14a41c2805106f205947338361114e0ddc16593790aee15b40c783fd0a0a1034a7c81ff0bee51c47cd43fd8b16399c1b085c504da1964270864b0c9e13dc85284a103fe114487c9565253a17ac3e985ef2c02388c3db83171f350b2e29483850212045c165830306260c3411c95a906c2516c2c583fd0c121a84a948e67223a583c2a8961315bd399e58e8aa516822c3cac68b4887fb14a408b82cb062608e41c2830d2b520d84a2d858b0606042402883fd02ba05944af86a122b615a42468975223a583c6d982211f3214bc7c9497596822c3c7338b4887fb14a4496811706261944326830302120e141bd808904da01e42e2827b017602fc16982c70ace25d42fb831d0bc61d4421a87d307fa207622886008597042402885290cb20e141bc816505963c1c9ef42cb870a14a4028837902ca229c08a815d02560ddc2e2818d2a02045c4af915b0ad257cc13c8239059614c61b3834e85970e141bc816506c2516c7998f7f25ae08846d940518a520e140288653061a0dc449684cf059657bc7c881a68597014418684cf06e20e1408b82cb0c12026435085790349133e05580a907510b2e0288313022e08e427e81090a520e341868f9d06c20e14ad4892d06e20dbc18180890596069426796110d3615d424f845121f2207405d95c323c225d4b07911d1b66088478d85311f3136ce5748e67156925d658e8aa51682407c5a4481d86c21944326838d2606207416a85eb0bde3e6c9e1853395f608845a944cf86de581c2b380bf26050b2e27e8529071a3e741b086510c9a05bc0f08577033258bc981845121f20b2c16c82d50bd636cc9e18e8704422bea044c65326da561c2a74051871a14a432c838500a21a6c2ba856b0af24af445389751d32054494381a901124f7c7bf8e9b249a14141ff8049264e) (ReplayFast.packedGroup 6 0x19642948b55119a2d04587858b0ce20b6418180891692138c3f887a5221d0b665528b55070a014618595c91691003e007867b00a2194c189830d07fa140427f811706c208e416c8f97044214c420d83ed041604241d488ca8a630c3418186530a62257cac145319116224c45286650dbd0b6600780510ca60ff427f867b061a14041b08313022e08e47cb85310bc20ffc32c83850c121a84a9486830ffa1f142d193b10c760b622f0cd872b0514c603c807511123f9c1418dcc87fb0144186800f070a17841fe86092c3e14c21fec00f00a20c342f086830ffa1d341fe83031eba57ba2f0c051061a003c1c285e10c12587c40b45e1861a1a0c3fd90ab0ffa361c1c295a9060657bc27e80890bc2197c32c858b0fe222c445b84e32a762c1245bd53b160d02263298fdb02ca02222f0c5e129bd229e5e9855117c914c632c88a70d061ff43ff87c50e9a2aaca6f85310f71229e45388b70aa25712555c6590b164dc49d7822115ae2b5455584e3266522de565925116d1229e563925116c9205e32c865f0cfa0b643fe87fb0b161f143d195dd253e1544596910f16050bf62c593ae85b32d1cb0e8b3480a3003c32c805105b20bf445b8223114e141c34183ff0ffa1f149d894532ada205c56e48a78446042445388cba75a37fc1108add0aa22bba45bc00f00a20bf44538e9905fa0b646d9800e85fb003c02882d91e361a0c1d487fd0ff6201ca2b96210e9a42ac3b982fd15660e3c63043a98b16196434185130ffa08843e293b107fe13fc2709333155e3f8c55642d980a2003c32c82d90752088c4538b47166a154407648a78d061ff43e293b107fe22dc27f43a99d320ea458d8aa3168e0ba434188030ff6201c36090ab0ee618b43098b510cee2c6c630838d28f10ea674c83852a0222c434187fd100e1f143b993b107fe13fc3259479071a0e9c1d283b11b0e0754af9857f062f1564a4e42d9801e0b645868b1b1546199433e82e9100e1dcc76d83ae85b3003c1c295de80a3003c1c282d907521824111895500a23954111867b0cb20d8434187fd0e9a0c5ca6f87890a631544ab043178d061ff43a687c50ff619642c59371276208841ff94b50cbe1d2499983171d262aa2028c3850752088c16c800f0cb214c446580508a63003c1c283a905b2088cb11815d114d0ea616c800f1d320ea42988e55919636ce34187fb100e42ac3d187731b663b4c1108aef15ce2b4463084e30ab60e3489594790cee2be26d9cbb51586198c690c221210514c674c82d9001e14c4a6f86832c421fec40387ff21561dcc63094eb071e2aca630c3af225e0ba42ad8ae6920b156ca6c45318752162c00782d90cb21a0c28987fd0442087c3e293b107fe1414270933314210ea616c800f07521a0c3ff853111971a0c3fe87c527620ffc28288b78c9651e41c68e4691632c5c72a87d18ab62c521d4c00f05b2197c33e87ff075214c658d94eb15450ea6007865f0cfa1ff48a787c51d320b641c2950126e24ec410783ff0a0a193c1d4869b0aea15e424f9465120a1144819815d253a14c498243a98cbe19f43fe87c527620ffc28284ef1d320e14789815d0fa2023c73381a906ee15dc1d48f6f09411f46789815d0c9e197c33e87fd0f8a4ec41ff9371041e162c8a78d87070a5404852853106ee09b413c86012be61144250818f2c22156472a4531899e0ea416a80bf2a0d0b660078109022e13e4298822305b21f444588fa723f24d4433e87fd0f8a39a49c282210c862b749d78ad091631f442c583850d06144c3fe87fb04421f148a790ab268222c44af91f891632b3c9d78ada8fa319641c286830ffa1fec3e2914f215601441c2858b26821f448fc88b7275e22c23e8cb33275e2c9a16cc3850a621824350857912aa088c084800f0cf60d84482815d114e1a0c3fe874d229e1f4433d82d8914f196434187fd229e014433d836105b3183cafc83a9017e119416c453189f2045c007867b0a62232c4538fa723f217bc27c81170cf63e9c8fc836b021239a4110836715f2184c82948a78b16232c007867b0a62144c11088a712bf002444848a789f2045c45348cb801e14c474c84f9022e1a0c3fd90ab11963e9c5a38b3f23f2156c7608b509197003c33d853109f2045c6c388a7a3f20dac2f783670c1e414a298ce9909fa042400783852b5214c4a6f85e11fe61f4618e8321060a4d322f0c67b06c22c3459f8b2916362a8c32f867d09c6049417487fb1dca21bc3d195b08a63003c33d83611d320e14a8087b70bc205744af915b0d42123429883fd0d0657cc3fe914f0fa20ddc40ec26d2b1d1f4633d82d88a631edc2f0800f0cf60d846c385308bc33a64789869b0aea2412298c00f1d320e14a80815d12be456c35084dd09b61234af9867b05b20ddc8fd85f72b8e3d4c80083ad20450b6616882d90bc10ff600488d724a222421d9c26d1039082e0b2854e80a32cd45a39609167d003e298830d041619641c2800f04464f7c298830d001e088c10580510cb20e146d9924d07fa141c1ff93270f921f043f796290aa22b7c1d98bac87fb0e14105800f0a620c3411186591b66493430494ed00a2042408b83fd0fa205440ae812b114e3e5ca08823903fa0ffc1aa864b09fd229e186822329da0e14a808659064250443a587550e9a0ffc34c876b09fe192c277947929c2)) (q (ReplayFast.packedGroup 6 0x3e663078f9907b20b6ca6353b98cae15540764ed19da217ea9c1c04f1b854d6e32c935a9e3319ac78c9122a22b0e141bd807927ae181c88a5161838201dc07091608dc30154370485780f201d41538856885712c41f2842aa6f303ac0d68154a6a303f461d534d8976123c04b801908c54d1e09f81391be53ace09c8ec49c670174a078eb31c6604e47014eb3826a04fc75953278ca60de2992c16526470e141bc53178012243a984c13502663372977c05f00ba19443248354a5bb33e42e38d30a5af4c5c03452c7ab26083c13682a8a53f19441ac4c618b2a018402f8c60a5330b6c1ea52878c0a1b642de527f85ce531a928c0932515314e3588c52a32f180c8cb48dd8192237244dc3bf1135403e302900e9f9b196c7e6524d84be509a916c7890f721dac88994a1076d482e32c8788a40b0bd417980c0a40715443dc51f9841e09b4153515b81c245f28a5c27506f544be0889384a23f0b3499b4e619cc234dc09a8eeca13701d403d84a4a11701dc03d854ea10708ec6bb401b870a01dc03c80af0162496c00d5075827e04cc64c50338a461494489493b8cbe24ea811c38903ce06a280fc5590b01179e33b85e6a01f166411685b8a01300bc0b094f29fe728bc22a8a2a9fcf24041d84fe59f36373c1418fe89fc7505c666941b18f53f8620984a69fa70d9c81d4fab882213bc2824f9d80ee01e41be4f818d3a06a2718cf9d20ad370e03d8e309b7b074c1bc4db79b6e3f846e182831f1536de6db827f050a36f26dbcdb705023e027ced0710d4641d2452c16311493e661c6875a9a2f00fc68b4f9780524a62718c3ed005d091e1238e31190e3e5609c8e00848f3e4c1238ca69f2704cc09a8cd89f230d5493f8350927719a449d415b85aa0952083c15b0346070c0834f7f8cd64b727b7c45f093d3d766919009087a403a795c4f502c60b2c2a4854b08c6058c875415f82be152a735c0091b9a218a710ce211cd53c7633b8e9b0ca937366e68ce527ea3dda78dc21904c93c4e1aa8f078202195277dd08d288a426a74dc30f1df5373674d8dcc9df70c440174ef98012218a772c2d704a93b4e2ac85489d37098c12e8cf89d3334ec8008e9384c23f22743c4e30ab644aa733cf531a7604e47784e55a14a00bc08a85009c47024c2514e219dea04d46a14dcd9f624fd468c4db38eb22082690c0f901f6195263fc35d0d2131ae32f960098c317b433985e696c70c441a84aaba23e3cf24bac2eb281523a617588cd89aa4bd2465c5511fe122de00488e911630bac43148a589ea152a3e8c7d1162d222e2f487e4902f0d9ca7f47f1963a0bac51b47b79c42517a3d2c39d24050ea6570852115950146007851d07520142044c60f22090146007808900a2197c36f8d210f490146007851d00a202243db8c230a422fc23dbc385061a540435694af074e0e947d388168113003c28e805101121fc43db852515922b2c2ad95e28fe3162c007851d00a202241868659070a1fc44458ae915a64b5c33494d50ab6183cb0586a5088a4ee440f488b870a0c34a8086ad295e0e9c1d2895f102f08ccaf98e9b0b091ede1868385102e0e143db93091672147c59147b78b161eda40bc65f102e08849b888898f8642ac3df860f2471205e58a851f16211fc63f8800f0a3a0144044830d070a0ba440b930925ad205e186800f0a3a3a1ca578221071a0ebc9a393708fe3003c028860f0a3a022418687f125ae58b45db86690ab656923f8c30d001e147474394af04420e34abc93710c7e1f0c85589708f6f088485f863f2af117861c6897088af08849c14089861a0e140b2808922220df4a30837909b6007c9634089870a05941be9461011209e463f4051801e014422b85e10f4b2b4428f8ae68bc3197c28e86590b16178433f93290ff60ffc27f84e10e92148c1828aac88af003c22b80508dbf2ca428f8b3e8bc32a545498531871e5442296c5230a4a2b2222bc52308ae14945ee44578a4a162c5b38b210cca3f4a028c00f0a3a19640288e230b16115c5628aa5156a0e3c182866b12e2207c3a687f1063a1384af844579c4614741c28f071d323dfcb07852d0cd6115a296d30916c5115e110858b060a14b4a288bb70ab654b21fec48d0d4102261c294bf03c215fa028c00f0a3a0e144b786ad00a2192c326850109fe1edc4ba40518a3a4c8a007c385001e1ac43508609070a003c35886a103ce022402892ff23760e6c0ae83d9058e0bec05685672791014600781e7070a1ac4350808900a20ff463594df0cbe19f43fd87a31a422acc8878ae687fb0e1432f867d0ff61e8c1fe865f161a537c8878b3e87fb1ac40f38c6a811313b4ac24051870a003c35886a100a20224304430b9df6327c2208ef881134dd435881e7070a0ea42948089061a4bfc8dd839b061605741ec82c7125a452caf9915b035102261d48529125a115c18180892bde04241fe8c2f1726308c335910f292a0c721fec3fd2af614c222bc3a90a520c2c22b8afd185e2e4c61182210cd60c14a4b910e88af14a41fe852908ae14c6574952f1569115e294838504425724ac08b8487fb2bc4abe8b8a80a30e1400786b10d42014430442d98ce2138c22a85510ab6443ca48853880a30e141d4852905b22d545528b41061a01421d4c3850d621a840f385850b02125c24d960709fe0694276845685b3) (q (ReplayFast.packedGroup 6 0x54e41e80c700da04e40a981df0e12198c40d86250d060b143fd86dd0f4612dc28d41538362206a077c07d204603b435880ef02a60d2421681ad0366544467b8e1c885b1ac406380ed00fa408c0ea80ef02a600cc1a485810a52279428e83ab09a2077c386870b0d9a1b4c034954b01010d2609c8569191a0514700415383aa31dc2c08c8909ee10c44ed8c810a2231b467b8c6f25764cec70589dc81df13440ea807d204603b435883ff01de33dc925851d0a5213dc2b481532a220d246368c890a2252144fc434982a600cc02d8cf7018e01b41d581df0e161c24369808104fa04e470184b5085a1b743718e0482a733dc2188dd7190103be21881d5018e01f481180ed0d620eac2d681ad03be1c2c37a86d301de3204019808302a6160495d8e790a3a14a486784771ce5054e64681531bf503be1d580c701da16b40d681df0e161bd4077834918ef15a46468e1486934aec64490cf190614dc0ab40ef81de0eac06380ed03aa16b40d681df0e161b4c37a807d20461ac40198443010631dc2c092bb0a52433c09c8dfd0692073c6f4812b01ce05526fece0308ee37f263bc4430ad232347ca40ef8756031c07685ad035a077c38586f51c2203bc63b85691c2a110c0a98e009c2b321c709c13b18d903be70280ef02aa14ac8678de90ad2322c2218e8c9c230eac06380ed0b5a06b40ef870b0dea323495d8c77219e37a40ab4e0b8a6e320a6f4ce910a6e3a0a646c56903a21404278812a98ef016c1d580c701da06b40ef870b0da61c240ea806d0d62160495d8529219e31dc6448e81006612c40408de90db931de02d83ab018e06b40ef870900da12d436e82b31c1631f416082c5057e31d46468c77040a176412a4e0b8756031c0d681df0e161b4c01980811bd309f437144778a6e11dca7a8a008dc70acc0ea86e31c1a4fe2371c1d521260f4a2d6c431018e01b40ea86b1075631bc70a80550886386c70f85691c3a06cc25a81df0e121b74a5083491c26382c9f040ed83aa1ac40b7817302f603b42d694ef08623844371924b1c36110c70a46e39c2203b4a7786e302e605ec35884f70ad2537c70f8349027237a21a4c05d039e468c095833d06920d1c1a683a1004600540158f132be616ac20d5511836606bc70154df82de05ec216c1cb19ee04e4702842d0a92535624594de885b05b495380150056125c2164e1181da53bc0ea86e302de05cc0bd86b118de492c29494d51c21540e295816ca9ab0ee4a6a8954a9df1b8c0b7817301da075435884fd0b0212fca77838107ba540c07b950f809a0462a85c04d083618240169201054d540e8e38cc0aa0316cc11c47458e8a0bc2a7cc67b0bed53be1dd94e68dc7075435886e327c30e041eb524b8b0215142804e0f8976137a371c16f0b5a03b40ea86b129de160429484f709fa10c43718e0f078a0f34a758497017e02f425d854902da00a400a802b0206106c1bb860504f5383e35881d527f138261b185f306870cdc1a18d838ba61952371c17302f601f40ea83ab1c3a31bc6c18e15036612d402a8e1f00ce382c7068e0f0dc6492c7044e0d905a0f32705c2b905820afc7078e0b1c1a038c9f083cca9df1ac40ea80ed097e53ac9fc54ed883600ac08c54eb878a539e350849724c551a62c08e17897e498a2d6c5ad09fa01340b78fcf1c2d386616086dc9c2f01340b9816f023203d4660ccc1028a04ec6474cc1998204e474e45ad8d624a9c0768e190a0215a428e817b02e6385ca7385ad092e05ec0b9816f29425384a6f94688b5b125c0bd817f02e60054015841b0b5a528408186550cba4d72a73c49719ee538409580150056106c2d78e1ea9c302a405e84de9c3307540bd817302de1ac427b85810a8a31bc0a28e1a9c2f05ec0b9816f03aa1ac470b8529224e160428094af0a8a528270bc0ed092e05ec0bf817302de07543588bd500fe2b4c5f894df1c32160428091290a8a2f9c22a8e169c332f7c27b85691c31537e25d94da9c3318145f5865917e253842ad860f17ce41e4228854881db05fc0ea86b10b0616142ac852901da52fc70c8bdf29c22b4c03f8bd50826537aa70c60529bf2fac5f886592b3138660ea86b10b0a160c92a84fd0a5252fc0b9817b1c3233dca5894d5905a322aa5fc6b1254d52c609c93fd088237eaa48c0152921386670a8e19088231ba708d49719ee3842076c1d50d62161428e865702fe03b2a57c1d1025d4d1e9a3907518f152b6537807f143d52866f4813918dd525e0ea8fe2a92b01c40378d9ca2cb07c413f916483230af40c854918056106a8a4c071056a09fc8a447798ef21b6aa44c6ad0b09462e2ca918a859f08141678252a81311f414753579ba60baca04422984524d5c2de432d80ae01641994191865a0642999c65b266508e60278238a8f3198430d86a4a8cb193c2a5854f07f6549aa2dc60f1d9e4dc2a2bc4d508064e5e31593970b454a663ad94c7071a4a62a28c1bf288b12b494954318aba028aa13c4ad037e576aa0dc7cd1045503e26a94c48f0f1e1c33e53f58aa61e22657c6570aaa3652398c60f0cbe195c2c891910eb61edca63927f0ffa200c0df82eb05c20bb48a787cd0d824ae49d085fd0b961734a6284b300b60f9412186e703f21e446578d950a6a11bc22c41f983f21cc413753df81ae12b48a452c78b161f243e992c70b49) (ReplayFast.packedGroup 6 0x3a9e21c843d1ad937ae7a88ccd027a3a9a6c8c13d028605146f54d8d870649aa141cd8d050609fc6c84d8d9b1a0a0475e52c7802e025c153528ba8ea34ba940cf9b1f92097c69d526ba1e6072c1bb4f419e8233728c1d1830761492e12a8358a493289c5098a52a483196c24452318cd254d28c4c07b00f201dc1bf86530a9d45563019154a2b71fdc38281849bff04446ff51558826426a726ce5f1c76394472680d722c911de23b8cd48a731154ab18538a23f01d403c869b0d3a0aba83ccc39054d41d632c90789f6f083c15344b189624e327d1c605276d3e561868f9c98b701e403b830d21e5316662c8f9518aa09fc62d4f9585020a0c6714f7d80f201dc6704d0980f201dc1c1837a99c30e041bd4c5998b233841428d088c3b02c4057807900ee0cec30e4f178c064a0218fd48b063d3c4e307927e9dff180c2db4da78b2a369a36cc4130db2465a76ec5550f113acea2793b09d23129c25183ff08a24bf2746c3831d0209dca844e8389da103427f85751edd3a06017816b29e539fe206845f251539e622e85630a91389630284191c4939ce2cc822d232d387e30292af08265174928857520350436184810d063907d60f781f506351b1633286c5244d3876321831a9c3705948dd4e0f891e03747074e1583ce1602708d1550b45383624c92949c1719dc1ac4e099c12115486086411dfd382622a85512781380ead189709bfb19bcab44de98b22183473f4dd78ece1d2a6dec2db258d369e16785ea8a870fe42a184689b3f0d441aa81cf1e2604aa661c27721e5330667684431f4532f600b92409977011404e4ca5808a00bc08a809c9947087ca4c4c978b2a323e30184130b6d322611e9188990718142dc4c7789aa18ca637c41309fd2c26266911e902b55cc2d4480b839a36f23a3c747280a33ca3a3c74704c2097c7c647479efa098c7db472f80aa1cba3a1c30706391cbe02b805b1941089e06782b503e200dc13f826305e21d0c113472b8d3e0692388c02d004a007c00b83852a111c3e32f93288e1b013427f470b89c64dba359c04b21f604640b58378853f13348bd41af8d6606bc14f46f58c0616fa374c0f701f6152a373c6130cce4412363c07905a6456a359c17b053d12de25b86b28c6f031403446358362035437346258c4a1f4c2fd94ab0c6e1b1a312c8230fde18d4353451b897a10d223bd40727390ee62be80e10b010a7e6d381711b3d06be0bb8f1682a72a2c51b82211445047610c821b169d03be0778b0904322ac2077c21f04362a4a076c03d050a047446e40c78d620eac06380ed01de13f427d8153079a0ee41c486a1053e0f9428d83bd085a485c40a84770dae098c38781df035e32ac64a85af0be20cec16a93d90ce6382228dc0ef09fa054c1dc81d50d620e242c08585079a12fca7583d8853f075435883890b6a146c1ec829f0465146e2da83cd03aa1ac42c283bd0a361892371c2611da918962da84970c11146e24b807d0532542a1dcc0ef09fa054c07683ab077209f49db86050a361fd41f245ad83be1c3c3a3451b818e00f404086d10dae1cac38781df014206c40d681af19824c4428d81451db20dcc77a451b993a0dcc64b43cda83a051409c8eec87730ee435881d501de13f42c083cd0b090ee61dc815301de13f4076842d0a360f9414289968a3703bc026926a8773075407784fd02a61ac42c2858101da0f3421883b8885b10b40a281391dc110b62168c98879b12fc1c094e687730f3435881d50b0a031c1d592a7092e0ee41f29217050a11dc36b870f03be06bc88d899a87cb0f940a28eb288ef031c90b880b0dae028438781de879b0f3409c842d827634921f2ccef0276324a1e6cee11932110c76e43b9809a16d49274349804e106a193c03301010b1669081188473438c900415383aa03bc35884fd239a1602089c389034903be0ea86b101de050408985850b023234123411381de03b40998153022615a492a83cd018e01f40ea86b1075632946508fe3095608e40d881ad193a323c1dc83bd00ee039483a82c5194611c462686db0f42136400486290e5e32b2162d33d098a151c9ee42398076031c0ef870b0dea1b4c041846b08e2328c26293dd0a56151c9ed8c8e822713dc07780c701da00ec1d5813302a6075403686b10b0610c40898ca919423f8c0d9805b096a077c38587090dea1b4c36e80810472323c1938c9706e6327416282b9195a4d1c26094ea864f0afc1408c9d077a4d1a11ccca902a24de499d832682271ac40ea8583086213dc07780c701da0eac67b933b022606b40ef870b0dea48c2089c0c719ee03bc0a9803b01da01b435883ab198632ec65e81b300b60f940ef870d0e161ba4369808104fa0d2435b811303da084c65882390b6a4a9a1a4ccf701ce46ec0964153827e03be0ea80ed0d6203bc2c2852902a60d2435881d50b0649541e694b08693075407786b10b060f341a48c6c879b33dc8dd94ae869303b40ea80ef0d6216141d580c7035e077c38586d30236322ca4b92490b5e16cc1e68c73242e31e20a9c6b103aa160c2c292550a3a156403e9023018e01b41d5883d13b627940a98c85190212ac1a48c6d292e06bc0ef87090dba260c17093471c1a322a1a4d255190212ac0638cf7239631bc07381ad03be1c2c38886f50f42055426c852b08d611c464184c527b9)))) (q (q (ReplayFast.packedGroup 6 0x466a2c7c1470d5a2d5432f86b1163628d4175867f1006201c36087730c6613449a281470d622c6c51a82eb0d5a2d5432f86df1e8e051c34e86b1163628d417586ad16aa197c33f858f161a0c341c6837910061b043198727298e186430b846b1186231c06a86350f42136448081db136d24060b0815d00ce0d9ca7f823d04d11b7e0a386b1163628d417586ad16aa197c35f458f828e1ac458d8a3505d61ab45aa865f0cfe53544034147946a3c445a681470b1e147436f8b550d06200c3c289011636552c55195a524422cd2ad2c51d1652100c033844e9e233c44302890121e22c6a788c6df16aa051c2c7851d1546552c51a4901ab4a1b7e294858f92022c6c2c081e30afa1b7c5aa9127161a163c5a38b3f025e04942ad8f110a422ca236fd5c30dbe53d2ae1c901163638544db85532b8615f2ad2cb550cbe19fc40186c1028e5692ae1c58f168d24064808147291647faad2d48b0c6553563b99618a7930b6c17383d9070e2a8a2c7c8e129aa4afa0a3c4d10afa160c28e852903aa2ca45aa84d50d062cd44038773028e079c8648b1b1a1e2a8a0a3c4d10afa14742948b5516521a0c403877309aa2cd42c181d5028e2c6c6878aa30a33181c957414789a215f459484d5166a26dc28e852916aa2cfc334935d0aa62d1c27692bf028e0424ad28504828f13442be8b2909aa2cd49e4858303c6231446489b70a522d5428e8b3f0cd24d742a98b4709da39e406082b3257e438495d8cf702a21a0c40286c30ff61e8c3fe86ff0f8a135c26981d51186231c0c195a500fa141425386e90c0e180c08c8aa3169a00c428c85a30b4a111c200821522ae051a28cc4d10c8216342c791570a3210e418551578246047c8ab55a587024cf2a45c2eb14694206a459080a40f13b49e99206a72b17b49ca55a38772137c2be53878c1e184c61a51778b22186c2e650b980fe155485c828e8e2f0b9c38b4ecf8c1e3b3c9d84ebba70e18aa6f5c6131bd5363e038917685073aec1418d8e8a7b154429e421d843a2852939c2430df70494199421d8df61d343b5821d155249cc55b82eb2c3149ce93986fb0ea21f343e4821d15522a5c5688ea9159a568cab58aceab471abc339868f09fa546a939c6fb0ea21f2454b92732b46087c9b88ad0a86b14a447052738df61d443e6821d15522b3cab58ad08df72a5c10e94351551087610e86fb156e449c27c93ba8df72a5c939821d021214a450a86fb142a0eac17c82eb2b4a2b3410f93b319c63e2c3b58145286d56968cb8ac70aa22b2c27693ba8df7569434c87550642087cad18acf05d61bea939d395156e087433a8a97142a0be41759273159a16e42dd869b09fa1a3a939c21f1f19223e93992d4843b2a5c10e8acd0212161cadb8a14843b042410e86510c9e4c342cc8acf15a2183444792cb156d223e1d58a1505f20bac6e68ee52005087632885870c9e2a5c447835b156e285417595b7159a4c345678ad10c1a18b43f287e70fda1d348a787c70ee60c741908743274253ec8869437075e18fc184821d03b20afc25885caab6f087c939883884130d4c1aa82d5041156ce79d8ecd027233e20c8c1f3032156c62d785f0ab5314a487b55a58cb62a5aad1c5ed1599566610f9586880f00fc20395958ef2020aac3c65b0fde1a643e487552b0d563611087c50e9a561e70e85a4ab0b015c02a814c9eaf192c7ab5145a28a1aaa76bc523121d319e09c813b18cd3aee03e82831d760a1476b558387ee43b2932c0ab24c9560606c809aaaff45bc9d844618976118298ec4b3263955f60d28045034548f60258047034d12c603984b08c4f189c91e8376aaeb03dc0b6515f808a457aab9c0f7038205b204bc0d9008a025aab7c111029255bc9bd556d87ee10caab4c4d510dd559e26a91fe82bf15940af5529843e54a41904ffd9a323ff42238ff68e2f184c38b893ea7671f143a693b30b49559632d90caaac72a0c2c58a7eaac346ec97f839b01fa4d641ac51b38cfe0bac8d95535882a141295ac1db256954be1c581a2aa534e042d355118d0605243618804aa1715543dc54ef87060aa2a75c0671a75539eaba862ca9bf171470548df91be0ddaa58c02b0032046299ac07b098a4cd2a55c69b0d3e0f52a50ceeb1cbe04d469a4e619cc252846fa81431935528609e813718f5525e21385cea5a31ac41c492d0a9173a9c2238d5ca90b33dc1a953978c0e137a29ec455104a14f26f5c589272d1cb602f872c879b0f346f5547589da197c89485050a3a0ffc7595455860a44ba915c28724560c6aa27c60d0c550c6632185870826465c18c8504a83b18142de5405a1ca52a29f0c3ff08a24942198c1250a460cc2711c6071c451e46328864906a11bee30987e88daf12b40df86dc82ab0e241ec4005895a032c238853702aa1bec37c87910dae11640028082a4db0354936532f81b60a4c99753db89264d52396c1fd0e594f0601c84470b594e7691184dea2fb11042d642098412095221bc3eb086d360e071917c8bbb17746c1538da7c609ea9bcd3e30b8a0dfa9b7c30f28aa51ca8bec2cd22f94d1e05e8434a6770fcc21b531387ea1412988c0d10dc149ae0e78130a423037c908445b89520f8c22d4f0781fe3c1a396c3ef262516b606880688a8713142a141b18e5a0eb40d885ac9ea30e2c04381a89d4f3a9c6a8844120d5) (q (ReplayFast.packedGroup 6 0x3b5e2c4952892530e2c04986070561248e1c5860512dd22c62b6940090a7361c4588853125a171ea0c81090012017c02e83cd2b664fdc28e890f0cc64e1418288d7069e497c1c689230b8e4502458c853125a00247d981d51162235c6c38ed7214e201c3b9907b076e083c16d8e6a9163017402f834f071a0024ae0890e90a7017c02e88b110a64bbc9dd48b1a34a3ecc00489291e7a208c36088b10c5924a63078928a03b19cc34950178b12109c2d192d31a4d39ae02f8e6a9dc73b8c80b850d203955a63328560aac3098c681553d809a54f2a98c4ed2151072607e930b03924efaa88cf830d1a3e2a3c1c60308261e0aa83d56b2a6218b2308c61109a618aaa7fc60d26974d2c315481990320ccaa6ac4710fb5533650c851f142952762a3949c9b4701b40398da2a93b0c341bf54959402156c4fc46258c1e1892a46c38306ed17e62fc845aa34f12a423884d9234e02126ddc07100da01cc6dd548ba14a1412a39c65509eb13d4279802ea80f288c1748a58a79316140e3857c9ee719fc3fe914f0ac209fc2fe4de98cc237a246fc13d1ee50dfe46f837ea69b131c23148ad80f222b2877c06f21dd12de06284b6a69711b42fd534587020dda856d0a7215a3cf2950d131254253ea989cbcf0aaa277a8b5c071056a45aa8cad19504d50fc61f88dd2a5e7024c3038fee997352c465c52c18b124eba956d5830bd549ae637864f232d439e32c90e6a4430bac9a542718cca4fb201ec03d04e10d2600983489bef1654a0e4d73819635ca63ecc7d027a37da8cfc3b1233e46428ffc023023145de3079366a28b16040e191249ae711c425486bc8e03154c0c287010dfa444c3d68d72a24b0ee40f58580a03f075480f512387621dac3b6874d0ffe4b0271ace3526123ad2887c60f2289437e10f9578a1975244282508185820afc7d7506187163894162505f81fe49aa28ac4e30ab6145281ad5891509402633391769f6f0c44ab0470b8aa21c2a7c9c0dd26993a9e0148ea680a3167c028400f8b3e003a22dc46d08b538563588e148c6f00cc31b4027898e477a00dc0270035025e0cc80969ea30634ab94f2b80da5252706c0dd1c190c4e18995069db70e148044ed38cc64ab2725c6731c953a9e00a8f2a9b1f19a48874d5b826e3e4a00dc0130035353e18794729a970fac9894d13a1c210c42514b5581b24a525a8c6570cb62d225a6c04b22492cfe1649336966b046402688e0864f0a0419343c380920fb4249841a87770eec1e186a085a70b4c95248538c96214a594cb291d4e110c21f843b1a9d2ca65948b35089211146ad4b35a0be112c6a54b29a1024182006c00d20692c6e29486ad0af92c3632486512ad92a8e08b81150b3528d616a825885c70b8c30a862c936f0b6c464c4d10c65231e1c687f2918711442768ed28f4f0494a8846e78c264d9a36fc6131d75093639d828e828f0944106410f96521b7c58688c916361b9c51a82eb136e076c03383b70eda1c94135826903de1dbc36087a70de2051c2ac88c3118e47fc31684d309ae0b0c59f8521029a053c091811f021e45ac35b871d09ca44ac12648c983b22d54462c529224d1b7e59f86df146a07645aa81250a52446a373c1470ab23b6c586866b03b22d543568a351a261b9c5a88b291b1e134433985690d1e17b47888b1b1ea24f241c686a9103e1f141738aa305b60e245a684bf118a2324a5f87a50c0e021c59a81a508060dcc7db85a89ea328d40ec8b550dce2d445948673028e15646c784d10d5a15a434785ed1db62c347888b1b00ce2d3425f8d130c661f9c3f18725215609ac891821b071a2a8c0aa92af01c64e5a788ccd505d64bcc4114edb8dce2d440ec8b550ce61ab40a38d8f0ad21a3c2f68b4d097e134451a8b291a26231446491271636019c17586330fce1c94135821b15460e1418692af0c0e4e5c59a80871ea2038c20181a51a3a058427d948c9b1f07645aa8d131db51b9e68981d916aa1b9c2688eda8dcf051c2ac86e69a27079c58d81470ada15c44618a3505d62cfc36f8b2900ce148488d8d251ada048c17c91a9058e0b2426984d704fa0acc6898d0303e6363a76dc5292911393ea0386a8968f14a428049018f8a161c2d146df83b22d540a381d10c3314a409580f5020214022f2c6b10712437c96845619c9e19fa0ecc6571b2a464440186c1028e15643db949d03b218cc3098b510e4e0e34305867b0ac22c6c76d8677061a17942aa855106ce26dc5a3835102ca4de22f2c4d10bc915868c888030d82051c2ac87b7293a076431984d10c262d44393860b0cf61ac42b085850c32179659a8a35028e2ca4033826b04d2083c11e858f169a17dc10d85e515464954870921c8c331474480458f8b2a465a2b0c1470ada079c4db85550aa62cd45a384ed11c2158c637840d165243b42fb80f283b30e34a458b1b0d6228d417393c91546079c1c389b70aaa42dc59a4147828e1ac458d948b03b10ed6309875a83b31b7c0a386ad16aa197c3588b1b03b20ed4a66876c83b31b7c2c78b35028e1ab45aa865f0d622c6c46188c71e2215441d7876d0ed207740ec87ff21561a0435386a90c2e18642b04f118dbe051c3588b1b0d5a2d5432b90ca920355a459446df8b1e2cd40a386ad16aa197c3588b1b0d3a0e3476d830d06f232bc4db8165168e15448cd46358aaa) (ReplayFast.packedGroup 6 0x5862977c38f0cae3fc45ec46e38dc64af2973cb6b25ce26f4580919125d6526c401855515522d941c192c90c0e235c5b752e796d64b9c95e855925921eda973cb691602464497594992936200c2a8820f15521b045b28929207a4b263078b6ea5870e2c04981a4a56704942ad8f18a55b1ac40f38154a537183c46b45e583ce4dd42f28e14997332e4a935289a6f20d6293ccedf06b1490e32c9362a197524400450a9a15205b4aba90caa42b1f0c3df9592a40b348c28052018dd22cd25e6c5530aaa2f324ecc55113b147ee4de855316d13cd605592789d4302b405e81ea87cb0f946638f35027a3a828d5c21904362c92663c3e5198d40a694483d69b9340a46e4847108da37126e4d02708f63722814cdcb207e11d48145135a26a28a28c0d44d24f526de4db945ca14b489c9bd820f021242928b1d4b5266545862918bcaa2bb54447c65135844228527a2c42d1e89257e338895ea14b4bec92189289faf012420d490f8716243a7d9d21505513e9e327865325593d86297878c9e0f02bc05d80bd039607144968f0709361caa7a0c1cb29ed3cfe06d809a80130024a4548ad801222b278ec00928e513d600484f4969b00245a64b3f80122cfa551c0091545179600485e49e2f002499a4f0780124f122cdc0090b353be600491629db700249c14d838012360a746c0091d193b2e0048f1c9d0300247404ea580124b0a652c00919491b1e00486c69d370024a844e6b80124812584c0091611398e0048eda9b8700246e147a580121e9272ac0091ca9390e00495f29c73002474d4e33801253a2703c00929e537ce00494a69be3002478b471380121c4a6f6c00923f536f600493369b6f002498c4d15801234526c3c0092535361600492b281830024060402f801200ba691c00921491f3e8a787ce98f30bac630c1db076d30fe28c8050925b002405e94e12789246e004809325f651749289161034d24563038fd6921f181c04982ae91af1b046de862c916f0bac53048b189a215646294891870e0f72431c0dd09bd214e04e939b008a141241fc65304151b8e45891288d030e140b2837a896f17d42dc4235870a4b9a05cc5ab0ca902de1748a14814f0baca7340619a1e5564a99405f801230fc964827709e9017630184a6804307040c681ea803f037c6c2401d8cfa381c9c840119e0e04aa004c06100be017400e8011046a04640f38681287a20fc429806100220074010883f046a046425b81e7291200241ad801f017202dc053805d18c2218c6c3931711ae246c9ce821f116e049417d8ebd07ca0984663468180c2004400e8021107e08d408c81e7096e00241ad801f00ba3cfc487886311ae50ac89a42358012243c25b883f00120184010835b046a1a0443186e311ad08d641f9423046a214e004806100420d6c9f94235a8460024030802106b6007c02e8c6110c6361c46b891b046a049410f8c92907f214c25bc5290041007e03080210d5e007a161c2c3096d1e9e29187a68d03018402e8e610796091a2e3c10927d910a69ef862a8043008477c40b58d620e248ae4021925a0184358802100be361c1b1801f1cd64a04a4083d10b8d0086004890f0d021ff43a68061017202d402f805d0d62348c1a780210ace170c00f8d870012018400e8011107e046408883211cc631e410c891b078a2494448402180c21ac400f8d87001200740088021122a156c214883f0232044471983cb18f110a603086b1017202dc053838903ce160c3508155272e0bea010c0610d6202dc053801d002213b495f92a70852008428282fb23020462691c39b00c134066808ced04ba348a010c0b90042181c231424584860912371c1250dc5007e008801f1bda08c263cc05f1b6e37c463a825d18f137c612f82631c8537b603083870022007ca214db780be38dc63982611c71332e7218c7904be38e2371c05d0dc6329a429c06100220174730801d10a60f3262cc43d1ec1257e09283052b7d22de030805f00ba007400881251daa508c429805f00ba0494a1d8c9490a7079c08c406190a63d048d5806085ef325412e8c92846b050c09e825f1bd901869fd8ef900123ecc030805d046a0bdc1758c99283e347a17bcef9046a51047d94235846a3be4429801d003e0bdc3718135116e36dc72b91d72402248c1b346e380be01743718ee085ef08d477c8fb305d604f40a2814310a6017400f8db71be63a9490092ef06cd08d677c8fb3016e029c02e82f712be0b9421682350c43332c752813d1e8908d611a8ef91f66257c17280a7016e0bdc05a801f03d618843ea81991b6e09ec62c4db79df2017c6db813d1f16097c7da4db780be017475e882f84be3b2a11acef91f66257c17280a7016e0bdc004805d0022007c11a891b0436338c75e813d1f15188605a80a703d60e14310428398b236dc09e82828c4320bc429895f014e02dc17b80b900ba0084008801f06ce31844b786030132118c13d86211f4e37c462c4f41803e00447a08ef900be029c05b82f704621d1a7dcd1070a52238a7a0c05f1df202dc05382ff10a63ecc02e82eb1f720d9c9778f410a5210b2977c0b5014e248c0f54fb99df2017c05b80a705fe4fac3a34d2b9f72097c695525f8c1a54ca2e1c3850b85469630290c6a283181486b50a78cc2429a70ec7c50e9a387441c50a78c1a1582138c30504e1))) (q (ReplayFast.packedGroup 6 0x2a524d4c6650cfa1fec85594d90ab24af43e840418cca19f43fd87fd0e9a200c3e680410eae1b0418294a926f6489c084820f0db226a455b8abb1572049426a833304ba18ca4d4c67b06ca0e2c302961705b6373416782a88f4f019c26a844e8083199442f8a271496293c085804083df07bc85690bc83df07bc332867d0ffa1f149d8874d1426458c1ff9371100e1dcc3d382eb18c226a23d3c6650cfa1ffc32b897d145a1ee42a987a69427199433e87fd0e9a19ec1b28a131301570e09a8ef0a9ff4c2c64d50bd94a619ec1b28a1283df42b433d836503de284e0ec85f729d507be332867d0ffa1f143a68a1310061b048a787fb10be294c513858b26e24ec485e8225149a53fc0f74995a95226524c0ca2726fe2602999c6d9232e484e08b81151d4944c6a2e8dc31c451e9e332867d100e1dcc0ed83b70cca19f440286c3024a1e9c0a6810904c64bb45174a139426294c55f94a91631284e9b8832d9426492410d8a9483df162c3ab86650cae0c149999213065a07bc52749b7936e24a25afcb5f22621834950880304da1b0481e82a8ab83183cb0b8e4729b2509ea13862aa09f0dac8274995a6f604444ca55bfa74211bca2755a5887a34eaac9c12d025e4c2c8d180ff005202ec9c650bda17a162c75994f1841e0ffc1d95455962a4dfc4e753e79a4609dc9f3492d817624b2020c657008241ea083c12d025e03fc08340418082172257cc2e915f1458e83d83ff0b42458a96bc3f509fd059e0118166a233196c76e405fa71e017a28ac6690a290c9e062832683bf03540ef4df1881e37c282fc6b122313a9e0158ea6881f165c2074da380de368a1a3c34720bd49b627795e8a2af015c8ab522d8cb648b28c4c05525ad12c602d84b098ff1ab463f4313804a0c4a746c66528a906c60d9926c81a7034c0d8400583720012741c69b1d0514e62a885389d0346247404e098aa23822652c0751949077e0d981de83f30afc0fc4d099a123a3274dd4f11d35042e3368e58808301043ab8305065a042a1d9c90f076649422c6c4010b1a168a4d4d0ad135155e62a98b2e9f4f192c7d35573a1c2127aab6c019012201347f75569a0ee424421e8d7c8d6b1ad44f65559a3224a6c40155098982137a4e2c4fb0ca9139e4e28553170d07be27381eea9fb1ad44ff855113d91ad62a985551801164e0f3902301ee044a272c3050fe51076305841c849336cc4b8410b821607be3ab81250fe60ccc0f782c104921c6c35a859309ca1d22856c60f215953de5158551145d1a7634d869d05512ff6096919309e214024f4c9e90aaa2ff2a79d4f3130a15444c454f38aaa154c53554e988a217faa6fc98b0aaa29b2a60cb770aaa2712a5ac5532a3d529e07b8b34a9171acc976548182c200ba0b3c3830056005474d8e0704ea059c06054738c9e53f47525443862a05b2a20c019012950f65388555131d30164c6855514dd280e5018555180950ee1c581610af2068aa15cac92847086452e53fba9b2230c2ff4acb958e15445654b23963e15445915385a7f64e14894541fa41a160aa0cc36325a14fee0b593faa81715542a98b7493d327ec2a889e897fb154c5fe53fb89da4aec2a7856319713bfe750857e881f103c77f53f3a6b24fca1a9ce6b03d20e1c1ec410182020d4a9fbc047009606a29f7c59527de0faca6053eb88224faa9e2c6b1218913d627a854884131924328864f041203d409580bb039e4f129f9c25505920aa29f5c59508324cd25ffc5530aaa2ffa944c0f501ee4a229e2c59904aa1e429dfc4191d4947f622a91fc9c9f393c2e153858e1a04629b1c5c526c54e0ea2c8a2ea6c746ec0b493be9dbf0c341cd91bb25fe3b7ca6f533789da195299acd231d954c661d283a701814b2618692c8a62f193c5518500a5df3bac09c8d34a5cf0c3445592c9a90a4de2386c70d0a014aae22892bea33f12f4ac14e4fa55650025e6ce4f0761276667b835891d709442f348d5871a170a420c26d29190d5607a835487470e8c0604429939615545ca41d983b221048c887fd10061f148a786c125d623ac568949b021d0e5e5e689d913b907660ec91910ff642ac40186c10ffa453c3e2827d108210a41c083ab0cae23543c483971ec3181c8684397872e24265e9855513c50e5e32f860f2bc64ca49b8958f12e258c4316862b095a07c41cb80d708da242444b41d99082076421448eb8cbe183caf1932926e218acb1880431ec107661c081e70d623e640ec8ca314c92366046841a91ab235446c92c90c5a1d6c3db862b0572035ca28484188522c948c887fd0e9a2dac42088e7a6fe277a420c7fb2156200c360865f17d2183c4b8862d08ef0e3416d92ac88534b9c21491910ffa1d3423b89cb26fe2c4223bd191100e1dcc3fd875721561ff43a68665071e3cf466a8f6b26ee25c48cf83af0972043c0d986c526f63fec0be884127d110a623b92e70cca4bbc47588e716224c5c1cb8395173e526c8c888030d821ff43e2860f2bc63aa42149568a5df46443fd90ab071e19944b892ef021d4c5e8c887fb215625c45cf52efa3221fec1c787570ffa1d349bd8f7f0266467a23bd2e717360e3c592830525de2f8495e855910363c6409d8476a5df4b9c5cd8b2525de15445e79317159a0ba4a05855b17b14c5e1c7866517d2183c4b88aab104e083c3b9892905b6) (q (ReplayFast.packedGroup 6 0x25940e7837883970ddc0e5837c9cdb100c780448d92aa15a424685489bf7319ca1482851e89322e6fd93091915351e6a38f55027e39b2969d3c903d616127a5c4270a4240da7a4d30b295e4aea666cccd1e963d227f5c0bf1fd541762c485cb25a6169200cc019005a01ec78e8464a0b7351c82e844120b5445e35686929e9710f47a5507d8cb241f236fc6670dbd41de21c90768fd71fac8564d7da122445c6be508386d61c648294f0f8986003271ad4690b0938b625f84de85930b249ec4e0580fe0a3a6b5c5371ad537ee71a813f0272381211dc23b210537e67878caa86170c2c6fc842f026638b26fcc1351bf237ea84cc4470882401a716d449190937ee715843d1c5937e609f81391bf210f46fd507398e6097463a4f5fa0e63d7c22484451ae13d7e6aa844b20dd3c067af8d5502723c02783c1d31e0d36be786931b194d319e6cd8c671b5d08262ca8208a0e741cc84c84471aed4c269848caaa773083445685ea9ee3296c5338caf13053c3e78784471e013c0e2aa920a9bcb28ec5b88aa91e262dba1a7ccf7069d15be2b78de491eb3dc467c430b86163c0c47a8ca0a74713fc8aa8d22a03b1abc80e4ec39f8a04f4766442188423b0a062d3110dc203146e54fb5a1c200326f2d0371bca34da7b8cfbf08823f0a078cd5301e2357a42ecf7110ba35da7bdcf7b286633bc1308f8a9ef73ed4ab08f7a9f5333bc7d484411f490fde28d83f72199176e7fc8ff7087a3462148c2912a390fde2ed83f6a61f33ac676843919d14b169d19370a383347421c8d1e9e07111c21e8f02847708ec8e04f9f8a3a1124221928f04c63e7a94dc4bf0b014a0e0719282a22f110484e4f438bfe3d0c46950ada09234ec223902ea09f30742ad8c289d77183c75d400d801a413ca378d348adf15bc69a843f1a6115be221856ea14b34ec824844120753b0e761902aa09f511c21c8d2e9ff74e1c8274ec39a6e10f481b4e238e4609aa66cccdd1d8633625ffc419022e4bb25f9d155082651ca56bd2c50cfd27ae5f9855313cd11a623486d893ab2ffc4f5442988522b5c2aa89cf1cb2275256bcba3172a39645d44469a2aa104c3018fab1fde011c0048e73012a02b406e8469221126762c8861b267e14242e54995932a1554abc4999933215542a8899c933326642a98ad6937726ec5d28553139938463e2914f2762551cb184d8d89da32de0f783ed0a9d11662ab877508b131e6987859b1d952d86331941296bf24a49cf945d1c4607fc03c804f07da398a4dfd40b137e15444e14b5d8c1e3b425acd147012a13742c24a1394264a1a57fc55113fd2a9e03c8075222d295e0b2946494731b642098e73142708bc00449c78b164ca4a789370937715542a889d0936f19ec2fa4995935a15444d849818bea403a469c60f272114c6a2084a08a27162c70842cb8c06520c37a41ef89da0b2c95d4041808214942918bdd008207bc291852516cd07be29880410a4a148c5cb4041808207bc5238b610a262acc468810e8a2701040f78a4716c21a0c4038773100a1b0c3fe874d0a26271c0ed8c61029a043a289c041021e01040f786830ffe195c2898e1f234a2de490189951711144e02081ef148e328c5c641ef8a2607bc02086650cfa1fec3ab87fd0e9a043c9bf88d3131d07be332867d0ffa1d342898041021e489c107898126f6042436c88070ee61ffc33d83650cae1b8c0f789a794e2480c54149819302199433e87fd0e9a0104087800f151252a457a49818082043c33d86650cfa144c3fe874d100e1dcc1b281ef0082199433e85130ffa1d344038773214a4dec08487ff0cae29c490186e31505234e1c78ffa8a27199433e87fd0e9a010452b8513158652a408745138082295c332867d10061e143fe874d0a26043c9bd92270212083c94386d907fe2eac3d38b9e8a27295c332867d0ffa1d345e0810f05fb087c913414d8222234c1904041829a010417e85131301234634188070ee6200c39388d093032844174961691a30b948d7821904d604fc73442fd94722bfc55382190d06200c39395bd16ad053646882fd0082053434188070ee6260433d83650a26181434187fd0cf6195c4bf81db1dba04449578a3d1cd253fc209820f2905053634188070ee605344c0c9a718f228920a6d4f50d06200c289814d148628f41c186072535234e131814e829b11ac9dc94c1029a25fa468c2fd00822bfc51c89bb022205345ae86050d0639a43fe820f22320e0c5ac858f16bd0bf617e88d10082260428988d29303234434187fb21561ffc02086572406144c4c0499589da4af493d85630ad6537427f498194821e4ca6c48d39c3e28f217ec8d100820bf4289c2eb2c2d0bf634188030d821ff43e28a430b16144c9d8820f07fe26dc51e82fd147523460208a390d061fec85588030d82234c4688e470c1e585ca6c82b9037e18ac1769444829b162c10f8512808342b4020814d0cca19f43fe874d13022654509414d8082199433e88050d861ff43a6867b06ca26046c6937f1622019ca2a81250296053464d8171261632da6c6c9cb00ce273c0928c9b2b2604b409780ff1b1953fe82685791ea53fee33292270d7e09747fd516385ce2aea85ed2fb135324a400f890e83df0bac9bd9437021204cc09f81d503de0be468c41efa9fe54ba020d0ad03de01044d44a139e26) (ReplayFast.packedGroup 6 0x4a6c2c241f78c6a2e5c5cf899d173907b60fb80790cbe19fc40187cd0a3a1134171919b20f610a49b684ed11c21c342088b73005e07b433f87fb2156200c36087fd229e25c4a6c860f27f655241c68391072654cc95c862b04de0bbc68484ad23a22254372444d8cbe19fc40186c10ffa453c32b844d1dba466c46989d4889b4bac48485550a3e27da171cbf90a3e2f4a0fbc44d007a197c03c86830ffa453c3fd90ab10061b043e6832329ea1ad40fb842905c651e446193a085c71fec85587fd229e4fec723961704da0e34174830d291a2b6a0fbcbab127a302c5fc8909298a109c7798ec10c260b8c26b84d31a4e525c2b08c5f03ee0bac938444d8cbe1a0c3fe914f10061b043c294f50aaa113423c95250c56183c5044b7382d63632498cc0b18023a1c5fc46358a3e2ecca078ba287770eec31a8930896f143c67f8cea869f09441ac43138c9e484c282407980f214741a78313078b417c70b8e14869f12dc189c079077632bc498430f8a021c347e742f5828e4faa03ccfa300f20c3c8fb928318a60bd4906834e85eb00f403c830f0cf64a0c35881e70b0a4dd41c482db1d4e13b45ff86a126023a9481184fd288e4c34181902302121a0c3fe874d063a585c0874079861e00f41898595078a0bd4a0e92950c0a0e1c15780790b2a50747128b72878b00f40e48312869f47642b34313861e00f433d83130c0a0e1c17a8f790bea4a5420c8c83055e192403c8fb71d490c4e01e8313061a0e041cd92ff0b8a0d3a189c67b007a17d418783c507960c348dd940719ee005c014811919150c3e01e83130b2a0c3c302838705520ac4a0e8e2900922dce2088b6184ee4cd257fc6b1283d0c3e01e81c90625051e1878146839319dc186839b25fe46ec2e281c91c150c4e18984b7807a0e6c9564313807a19ec1898605070e2bfc1584313807a0c4c33d84b686270e0401e865f0d620dac33d85f5061a0e6c8dd944f07b233dc0f483590c921d1ca238f71227a104420c86b5038205ac7408119062644a42b185771afa3bec351905a95ff2bfc3248b3f8bea320a25bc381073651aca558649096d2bfe97f82770c0a3edc1c08f9507360c349f99279288201247bc49318a4a148c4ed43bb8a4a458201ec03d008224c43028389218e447c4f5841108322b5413b82a907763a6a56ace55005e13f4a1d49eba83a484c94349dd82ca3632498c03d008219ec482c363062f4b4405a838d25060c5c629486f821e20a61c486b103ce3e62272c6b10cf6183c1e4c363253109361268750872f1354aa542c38aee3d4a01ec0410d62500c161851d0cf60d8c02086b10b3e50cc1cb936123ee4a0cad18585279207a41e48b3f1b7a2c246f686a1056632e401e85af1ad100f66e78f9b10524a047f2803d1fd10e5e16180410d621474a19867b06c60e5c27288e10b5e52fa272c90513b90e5e6e78f9b200234ec142826329990b0e0208fa30cf60d8c27291f71e7e4a0c16d886f0d06200c360862d0586182c57f872700820e5ca8d8dcf0822537492295052086429411e84711ee23c6c5634397a50647dc16d86830ffa1d3433d8363072e52fc2d792ed021252c49bd90ed001a37921cbc86f0d061ff43a694f5072e1354b0b8b78858717d44988dcf1f9210d481d8d3b2502429416144e58cf60d8c0208ad509ca4134a8d94871a7613f4a5591a32b863992272c6830ffa2bfc02086b10cf60d8c3a68381297e0f541ee85af071a139497688e1021215dc2b6937b257e3c3c6f244e58d061fec3ab8b6129ea27ac27289be95ab1a0c40186c10ffa453c33d85f51f36400469d826329ea50f460295bf15aa296a57fc10f15fe0b6cb0b4aff8d061fec855865f021e19ec1b180410d620e042f083d493bb41ec9bb89dd0a3e2d924eed37716e5241632b8aff13ba4ddc3c4881f26ba2da44828b66a6bb13549ae49dd8aaa15444ee535d8cae45da57fcaff26ee2dbc28f935c95ff155457f535da6ee2e0a83dc9eb0a3e0e5a4eec9dd0a3e27c25bcc10f13da4dfc5bc4b618cae1a0c32f88030ffe4d743609203072e155446989fe95ab1834a7d8b610c5a2cb456a8b7304fe41ea226c555089a24244ead5bf13c1113600e84d50c1e1134504842713ed1ad633e87ff26ba0e5ca3286b513aa54344f554658cae1554901801d13fa18344ff545589821334970448989aa122293cd27927c5513e9ac9536a8932e94a648ba2a88f17d42dd5407a9c60ef41bb52e5a5ca501aa22cc1d185230cc3858c08a8833a9478e5433ab02213c2c25429852a4ab2a0ac99114e601fc5114cff8a1e33fc12e8d1ea5cb0bac9725215a42a4dc28fcd23d2a3118062c587b10f661f043e9937123f21802972c2e715893b267648a010aa227ba764c5550aa6300a234d2e508d133ce764813919e547061738560a1330bac7a34f5d9eba42648e044a39c86128a90dd21b0949504e81d95a5205d4ff65058555181944de89b857c8c73115431c517da7fa50528afc09722be1612716d40b241a38b49694037806e45f2a05d5a3017a44921a7c34f06f144de90692d28d73020c35c86daa0fb18ec83e487fa89e44dc43f531b8b12173294bc4d1252d4c263158e1189a23842745d461220655d262cc37d039655d2217c42f1d16111c62c5103817609ec0e54f5597e22f5422a8be69e8b440ca994f01a616)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3aa4442453988f246443fe874d021e2acc17e8a2088f346443fe87c52936043c2c59371078b197c3078f728663035c86c41fb83f6002c107949883f707ec58186650016083c18bd0bf0b16043a0fdc00b041e0c5c2aa800b041e46443fe87c50b52100ca4c89aa8017002c01e839725d627a41988bf5003a2e9c49c867b0cbe46443fe87fb229e42ac0fd8c068663002c01e801d072e2e9c5988b7706622fd21cbc00b003a00f433d839712124bac4f48555109227cc502866323221ff43fd914f215607ee1e285590abe157495f84512a92183c9fd82ef05d217ec0fd8896878b4cfc3548a03071a19dc1b392e686630c141c78330872f007401e800b195e274a067c55b0789002e0058909003a4bac1868479072e1c3ca4d8843293208948c887fd0e9a04349758ca30aa6201c3b988050d86200c360914f0dfe1f14463853929fa168430780cf2c6218ac292878c918f46443fe874d021a328c4038773100a1b0c37f87c50a3a033ea4c8217044a526c0ed8111256a56141db814f071a033c9f18151030601b43ed86d50d9a1adc2c680689087328c50b470fa3222014361865f132a043ca3a932902120ffc470851d163e076c0a7806714550e5e8c887fb2156200c360865f11e623bc4dd8b131756526c651932907fe0e5cae04479a3221fec85587fd229e1f1432f89cd13da26b442193712936085caf1954912e2563c17789e7037e157444b400b92120c349758555118e11e400585a18e1e53f2005c00b0e1e28248c886770ffa240499b4479a9321554201847308f216845ae89e2918f15544ca91910ffa1f1448d800b0b46231c2c38677266d246e20189aa9213007402049058c263b4a463cb330aaa26d2435c5010e1a53b427f486988264e8a427c38b1235051e2ce8146903b131465c4353814a0d4a3f5c31525111e1e34d8f068ebb480489447418e821d741cc453989da4e121ebc2e721710f162718538872f1474470401d872e007401e93750d6219ec9eb87a70bee07641eb836305e60a841e292d1204613f41cf87eb28250f5e95680b507360d8a1cbc3d7003a09f41d5803d072e1e1c65191910ff642ac40186c10cbe29c4435886912e25524af1860f284d1e1e8c888030d821ff48a7865f19464baca1e84e58b161e1c9944397a3221fec85587fd229e0e1c40e8c0709ca4bac97f839713d120761c392eb23221fec85587fd229e27a42aa8a0509ca4b349fd47a78d624f5c1cd942925fd17ce8c887fd0f8a4ec48a7858b10061b043c343d7803a0f5c8c887fd229e0e1c08785f309c91e1e307934a8be7043c40e92fe87af00741eb83870d62079c20ecf99021d0f5e01e8b31195e26ca1cbc26d27f50c5e83e919a803b0e5c18b83d7007a526c8c887fd083a007450b821f27660e6c97f8109255a4cbc811401da93646443fe87c50cbe328c33d8a152582100c9d78525003a287a20ed49b083a24c450b441da9361074657897a883b526c49843d7872e00f418b83d72322200c393841d1456086c173826b00ce2c7a20ed1910ffa1f1432f85f30cf628a49608403275e1494519801d8b0e19dc2fb84d5003a10743c345f387ae46443fe87c50cbe086c49f95f5217e161c33d8b270bee19dc173927f191246d21ebca99141e46444018785152e149420187a681374e6c42795811976026c9768afe872f0c5c01e83d70be6231c1cb91910ffa1d343ff803d0cf6195c4828a6d2406386c53f49058bee24221cbc5f314622cc45928525072d231e33b865f233627a4458d2ff237605ac9b145f3959a2b648c888030d82234c57a43d7807a0f5c463867b007a17cc8c888030d821ff43a68905116224260f3838904320c8479c8109034633dc6794905a322200c3608b4b164a503c59848c7807a0c5c1eb91910ffa1cdc32f919b29be4f5410c92ff04da544a1ebd19110061b045798ad9281e2b3218bc3d7007a19ec1b18317130114b69c0945287af19ec48283d7007a19ec484821b06c653e47cd43d78cf60f5c296836325a202d41c6881b0ab24a0c62943d7807a24c48c887fb0eae1ac433d8a9f15622b64182899d0712079c1b18ae3118e0f5a4ceccaf133d264e173828e930346443fe874d12122604ac68a2b1e0625f24c0c97b141e4dfc508493199464bac4c98555153124268c887fd0e9a4baca6093d526fe4b6a458ca871dee22c4a62478f8442287a269c2ff077748343c742f58b2a50742088e2516c20bd201ec1ed00f200f4269851d0cf60d9c33b8595061a4c346cf903304a24fac691865f0a0e045c1dd44d3921200f40f686770cf601e41b38595061a367c964838d0d06201c3b987ff0cae391c2699187134d24260f6803d0cee16541869336912b234c54b44f59b8613d231ac2e704323e0a269cbab24062ef20fbd1c3239616020f6c67b03da01e40fb860500364abc4f584190822088e4c08ad483ef00f40f680790cbe19fc40187fb0f9a1b0485581f70cbe0c341c28223233619fc3fd87a32156200c36087ff0cae18d41c6837704da225430792a12996134c5f14895914e24c49c8920318551ad618689d906f118d64b88dd30eb63a7c57c86be89a7200c360862d0ff61e8c85587fd229e4e4449894492682532c1748aec83ef197c292852d03ee1c64a99444d870a02a40f0815d26aa0692214d4e127910e4606591a685c7) (ReplayFast.packedGroup 6 0xd845cb8b21047a0b3c1828bdd0c1e5524124862d17be0e343f287e70f8a1d3439293451d5252a4132865117b22b241078f70849319ac124832e86c32f74175954917be19cc30782eb16420eac31687e50fc61f148558ea91e7a2f645b38ea30bda0c34ac18c9d20410d3e5ef8a5d03b20c8c8c888030d820d3c3078bdc869f2444486875b0f6e18ac31681bf095a035c15c82eb25250cb67818a52849f196432d8b24841b3ea4660844b087e33aa00fc3610c96007c9328ea10d5a14a43498507041a1d8c2b88e43082a45140e28d2306ba0846329864b069d083629486ad09da44da074c43f0ff2320200fc01f0a52141a00fc3610ca603a464e82f9003e3454a4640e989ee08447db836109de194c0748d23083612c419681e11c86136c127820c865b3edc19644b183fe4e7c119432d8422194c327864b0d5a07840f28b1b0d2643241ae823304a24ee2108c4ef0ca6192c8cf90ed09922c6a074cfb71fba13dc027841500620ffc0ea84ed0ca6192c270832d07160a9c1589493034e09b41b9869b02a233dc349835d084a1764074810f1e862cec5988c05168503a663e82a704da196c3008af9042212c40748a7f15b22a22258cbe9180a2f82074c0671a9203a2108cc1b0f2a3042074c0670a42446c6928cef190e359c6ae80e902460bb410884b095f32f3c5fa8a6d180e019c30785211af11806153826d0c023d0c5d58bd314e22be45fc46018c022f947a1d3b10f861efcac74be597ca2ef454182eb2acd180632d85510c021e243fb87e50f6a14ecacc8a650d464e42300c4550c0242ca56cc4551e850cb60ea8fe515b20cb47b98f86865b0cb4529ca5305ce2afa196c659065a16a43e08fe905ce554c9018a4c9fd32ae49018abc9f0f338c7c384431f152be617580670a42349256ccad91a1e0ec41db94371432286c1c68f03142e156c99186590aa2579256cc76b0eda1f143928ad90cb216a459987890aa23fa457c8a169fd308849c98a2a95b33c0cab38ad9166229b410c95ba9fcb3f945668b9b179e2f845928d0f0aa2196c8f74fe58cb22de42d487cb0f821dcc7f28b9524062e627f2d437016e0eda7eec64b220d3ede3258fb58bda441a30ec72d23150d8605980b100ee194c32586ad0a521a4c3118fa70c3a4de219ac33506c13e46117822d005d3b6e1ae867506cd0ade6ae850b1941040e32a90e302063b6a12ec2b704ba3f727b9c32d24922c6410c8abe82ab1abc0aa4d1b84ba346a7b8c5ed190526767ca899c96f32de489a4f69827604f466e49b393663b027b0c80b0acd3d762a891fc901f196c10c880e9e7f1ac491a4f398c1e2e4a75cc65b101d384e4aa83cc9baf55ac6eb937a8c3f20bcaff861e9bdf32f498a4dc783a200426c8c5d72661356e1078cffa32e00f264cc58f007920be254846d1001143e15291f88a1b20bc2878c9904ba33fc2868c94993333ac2868c928a1f143c13182611d71091e0a1924d027a37ba0cbc2471b2231c46ad819698e336447098c70905f371c2868ebd105e3262779d583233e3bca77fd5570a0138867108a1905d2293a710c2eb22c50836016859d041a477c7254c9d817e47aa21ad257086a146c77f4c7d9c4231f40a1813719393abe881816d28c138be75087629b8f33fc7c34cd79c5e335c09a8eae9b8b19d488b4c5d9b8e317421e8dc49cbb2bb42194e5b9cba31ec21e8e5a86ab52c408c8e3906a907b60f68f0f88261bd24eac64b13a93c1e26692088d2317b43484f0385d60ba450e4ef38992160a6ecc42700fe3762769c55913cd35be13b814682b74d640ad837681e303c46b74df1a01e00bc1178df09d3f181411784191ef103c60788441088e418a74dc6050b3208b42de4e878c9e38946914e818ab24412080c1010ca93966ab98f5c9143443c54843f5a4ae228421983f50a91391e8c28ec09c7f228428d913d093d38a62138f689c2f19f440186c110fd1f3e3e785fc9c2319a499f941b1cb1379602392e89b9f1f9403e8737051d35f62768d7c9b8715643eb4dbd88260b2a6bed3d32965352e3098cf29a270ffc94b4cf3a6be553a65ccb0d227a16da657d3bf062532262d5831298570c34a4283789817196c51849a78cee269a466c555119930162ad853c97ff162c30787d696f3087c10d8a9696ef162c307945696bb3b3c9f08ed09697183c90a40e581160392581c10f043e2c0a599d38328b2086c54e4b03821e08845104af9843e2a62576d4b11a952b6e08889a4956752c49364a038c1e2fc24f4c69b0d3e0f724f3c93b0d51276608b953d0a09275632786531b3d274e7998e55082a045c28349cdaafe25c24dad0e11a2612924d9d16f28f5059e98c8166935b2fec2138c0c934f497407a8f90933b0c3463c432d8b3e0cb24c0c60f021d25ee3079308927f422c73c80c0926311e4020408f811e38fa496cfb5093d246e27e81a8921305841be49018c1e25c475d8e11103d1e363c6963088f307ec38784790c0e4f12477c4972789231e87690cd0992314a442c1172b59210e34d83d88e1f00741079499003a0c5e107865f062d0f3e8e383cf034516860e6892c8abf08cc00e41fb83f6010229cc275018107ee23c83871ec207ea23cd1910ff642ac40186c10ffa453c3e2865f075611e429c858b26e2183caf1954912e2562c31580d7037e07c42569165112e)) (q (ReplayFast.packedGroup 6 0x30b41c78b91061a0de41bb81610a761544606853d18622d9c4e98c210ab62be25b3c27700a12be66188c3f0d360e144aa856b17de38fc2f78efa8a7b0e144b994bd0c0632bc2099197184207fc2ad89d312aa15ac5f78e3f01e114ee33c838d070a09345e3838f17220c341bc815113ce30b432d880d0f5a51b429e853a93cf0e341268bc70b860e3c5c84679849a2f1c32d83850cf2279c61681651d1e2bec8b381d5280255f4084805f223a18fc32d855922e1279e33c89e7181a30d4312c4550c49279e33c865b049a2f1c7478afb0cb6459cab2869903aa0b6c3aa92fb1b2e24a233cc67915f609345e382e9075e1da48558af9185a30842ad89e695f33b4c95e46798cf230343038e1f186230d449d89008cf3154461686e3257a49ec61081090ab211443348c35270e279c3eb881f0c864ffa29ec55b1841093629e9223049914f65a986790cb64ff4872867914162d4c29e937f172119e633c853d283119e61268679186218149db824c8cf314f45c8866b071a2d4c61a8971103e1f145b345338cb62d4a126cc35049a30c42998afb0a7a2e445a98c2115f230b42f7938706d619e49038fac95f319c427195ae932752a410c87510e76264a126cafb16a6196c358824d0a7a2e441c0923527fa2f2a126cb53049a1ac457c424d981a14f45c8830503ce0e2457d8c35172e1ec45ec8109063a1d2c3ab8c210a7a2e4418287f3071a09340a8816517ad2f660d186e3184205445ebd36918592e5e29e8b9717212f2e3dc8b97a22652a45474b679d522a3a598c2192a2514f697f8c3504da2d4c54793870a7a282c08894bf16424ff430192231862099457d4b218cb636a4321911c8a7b0e6c8dd92ff0d6230840a88c351c364f149568c2d052a156c29e8c0d15f352f40288c30849b4ab40f38389034604240d280db00fa55f416d86b115f22bec04c94bd18620884126832095f34ab40f38389034a2b6615093c4959319a430794b894bb0e3c51d4a539fb240641308d6c85af176416b934e8a1b14347bd49db94e62cdc10c8ade92271484895447587c611d498e95cb010524361918125121a1a3448887f9244a464c6ae8f63027e39da488d13d0866146c015812d1b5d2436486913d0866146c015812d1bf124363fc922523263d9c73d813f1ac11fe6784868d1e091f2e00b92688efb424483b909c8d4f360c266858282a73b04606411d823a054a34ad3f704611a4608b8d22823b186c08e94711549186e545811d15ed12c632b84b08c03074c6db452f8ce61a52258c69925ee466a23ec55b00f110ae3f98078872b04943f98f190eb215643b68fe6865f079c356905f1c2a38d425f94e123e605543d2816501ba044a13fc6730d2109063098bee80f301e4590423f841e007203cc395065e09fc1208b9703ce1abc03c8bdb047e2f6432d8bdd259652f45b38bcb1eba2f5ca0081091bae2972197c07917b62f7c1978a5c872b276c03c8bdb0c2648c411f8bd90cb6297413f8ac92382086467983d717be154c5e58bd706c3104ca1a427f80f22f6c52e8241172e09fc3578bdf065f1cc45ee427f847e2f64302824121e22e5a120c07917b6184c03c8bdb04820e349ab8a5c848309045558b6704fe2f7c1868bdd00f22f6c918823f17b2196c19788230fde1a942ac83610fca453c9d084510a5e4afc5eb4361aa662b24302834f870625ba197c07917b61f4c36094fb2a6609b4a468ac884ff0c3403c8bdb23221d6c401838d0d8254cc564948d04da37a45ee426f861a513c35a4241848208fc5ec9423159218141c18bdd00f22f6c6f4896f17bd090603c9231047e2f64136824129a20e341c78b67061a5234a15424184da083c16d827f15921814a77423f80f248c45ed858917ba186c52e821f0b4a4854962905d0f861f2c136842b0ece1dcc39487550efa55ac2e6916d16ce090411f92ff04de2e5c17280a7864209ac09f83b680f30cbc5ec8b2114ba56640538b9716420cbc5ec834f14ba087c357836100f2182c28c8bdd17964b14237945a814f029c5b380790c162c8479e88270ee620843ac881f0e9a0e3c18291831efd029e1ca838d14ba01e430580a6872b0c341978bd906c201e4305948d17ba09b4ac7914f0fca567c52e434f865e0d3a1b0ca5d15922c841978bd900f2182cac687e52a9d0cbe1b085ed17be508403c860b065e0d8452e85ed17be36442ec867706461654488890d0c5a18ac17582e105da42c4a2887b686c316541b08ac90c0a403c2db832f12264faa1b0ca5d065e19dc03c860b24fe441c5ef432f80f2182c488890d16ce0cbc5648a5d05ce2c8432d821929521d443a587550e761b04855828f0cd61a9c35286990c5e0e540df84ad08fa032c86c432f96ce0cbc2f68bdf296e1ff43a68361041e489c5904361865e17b464c8bde865f18145b3859500f2320c2db900f041e2c843628bdf0ce654849f74265843e544c39c91130f82533c321883880f329741b08b9717ba2c8413282e715920cbc5b380792b122f6203ccb6709622f7c59091730b1e01e2258c6050b2a19cc75185ed1ee21ef42f18c39017e4912197cb971642183c1978fa317b10cbe10f92cd242909961b08b9717ba2c84132860f2a9218b45ef87e5272a1f147548bd884cb2f7459082650c1e55243168bdf0fca19cc3e28ea917b216548c7426596ce) (q (ReplayFast.packedGroup 6 0x1bc0ab86f92861006605280a9003219340428f3b00d236e467c80c302de04fc0948e45008a0d52061c06903be36e2034c3911f8e2f5c7e184ad17be030c06284d90f3a1b4c0348083006633e2034c0d91c8a021479d8069015205bc0b9829a818b2f5c7e1847b018a3ef206ccbd71f860e447e380851e7612b45ef80c3007605ec1a38fbd018a573404140c580d22f5c7e180ad08d611c49ee8fc0810b02147228cf9003204d41d68ecc810b02a405580ad1b0e36e467c803301be01a41c88fc7003219343298bdf17ae3f0c05280f91ea23c7c0dc80d9010a08045a683df018a3a6411b82310b3e16cc13e8fbd08f64a143bc8408818b006405480ab015a361c6dc806d19f200cc06f8fb117ae3f0c1c88fc7095a2f7c06282b9056a3eec1b78fae810b02a405580ad1b0e36e40368cf90066037c7d88bd71f860e447e384ad17be030c6e68f770c6e031414286cb05761b4c7e594d5010a06f47e040d981be3ec405480ab015a361c6dc8cf917be2f5c7e1804b009a37347bb8fbd0c6e0a148db928480d30e4495d801901520c340348db901b204a2034c06900320dd47d7807106e23eec84083911f8e06fc16d828119f22f5c7e183911f8e12b400c86510c9a194c5ef80c300aa00cc9888d730d7a37347e0847b02063ef21d6c0ff23890d1e23d95cd1a2d077e5eb8fc307223f1c25680190186036c06c8cf91f623cec02a85d5068e3eec1d682b903be30b438445d581b256ca1c8c39117b10f8e1698ec2872302a467c80190ca21934008856d1d850b7667c82d3826a2d4a00cccf900323f140548ec302862d7214dd5751e3d006600c829b0ada3cea14dc1d503633cec5ed8cf880af16cc2f8401997ae3f0c7e384ad17be00646dc81b11e76037c67c8fb10066015c7e0847117de0e4416e8d5880af33e401980df1f62015c5eb8fc3095a2f7c061829b09b235643ce8dcd0da61f6c13e828117b90a6e5eb8fc3015a11ac23d829a836306c467c41bd88d611ec7de83ed269906c60ea8bc680af3f2c02b80699f62037c5ec405797ae18a47e1401980ae3efc7e38bd71f86036c7d8801900d218a47e540699f8e3f0406c8f3b0366036c7d88cf917ae3f0c0348faf056a06c435d40699f82036c67c8bd71f8602ac0348037052e4a9201bccf91b9a00dc7bb406997ae3f0c364877b0362479a00cc0db1f622f5c7e184ad17be030c00c86c90d9e1dec3d081bd09b218a41ef846b269a3f2a00cc0d91e7606cc06d8fb100b62f5c7e184ad17be030c056806909b218a42358fc91f9600647d7916b05a61dfc0de4019a78e4d3442385d500310b4e05683e10537536c7de41bd97ae3f0c06d8fb10c523f2c67c87e10363170490f406981b2016c5eb8fc3095a030c3cf879b0efe06c406d8fb119f22f5c7e180ad05760ad47e58faf00d2118c45f83df05361f842e0862680d3036c7d882b51f5e0aec7e58cf917ae3f0c045849305a63ef46e693c080af3f1c02b8cf9037a3f040348fb101be2f2a0decbd71f8612b405481bd0f3e1e7436687770f161b4c1f18fb101b6037c6dc8f3b08e231345c843e385760ad41f1445b9d2618da1f1ccf91f923f2c5ef8bd71f8610dc7de803908da4f041f1845b0812098c90a41bd97be2f5c7e180c309b211c42368db91f7a036c7d882bb1819015e5eb8fc31f8e015c6dc80db01b233e47d881bd0c5201a47e58fc91f8210dc4178fbc837b33e402a8bd71f8612b4061879b036343bc61095b280d32f5c7e186291f964cec7e4405797ae3f0c7e384ad17be030c056806d00d23b3402b81bd0dba1e6c26c847b180901a65eb8fc31f8e12b406180ad015602940d88f3b242233e47d8805500d230b68778c2199ee3c7a606cfcb086e3f22034c03317be2f5c7e180c30d921e6c03484d90c523a4c23d8fcb086e3ef25f7ccf9006601547d8806d17ae3f0c2568bdf018611c41c884d905021e6c7d790ef0dae3c7c1b98fba836301b45eb8fc31f8e12b45f781b100aa33e25f7cbdf17ae3f0c061879b09b211c48708fc097bf2f7c0568bef180b49147de4bef97ae3f0c5f2c44719f12f7e5eb88f497bb0b4c7d74bdbab6604fc8e68e4497b302a467c8b971e752f5e67c80e117973cec5e3c0a9172f04fc5c8d5b316bb20447224b5389fa3912094cf3b19f256cc09f81291c892bee2c580931d2213445ae453d84321ff4403874d0a7919be337838f0c26534257cc36b20a52a3e346901094170ba49c4497384660be47c6453d86420b943b987290a79251609f826a9277086417287e50fce1fb43a687250ee60c8429ec26b027e46ba29dc6730d1d14ce36b91ec885f09dc017424d8a7a14cc4a289731ce63a1c6378413070642dc303853b141609345e389550af22fbc72e81db085d14f629989450c0e09345e38c310a7a2e441c7866b120230d229ec53d128a4e1c18685330c0e0e0c1268bc70a765234a06909721e60e34a988a8f127e24ec045919929a12a3e4a2830d21e6054429d8a0b185a154c8c68c208a6714cc61a8c0d0a764ff440687bf215609345e3953b17220c343078945184224ec38f89710d4a30b41c68559291a4afc13694e893cf13b4799870d1a11251629d8a0b15f609345e393870cf3076c030453b8a762d4a29ec26d18622a3c1268bc7186a4e1c17589452b1d14ee1c2824d178e25cc33c838d13ce) (ReplayFast.packedGroup 6 0x153c2488d8c86ab230429494a6869b55dc52c43478e9a1daca1b8a84867311ac1cb432d89da152c97693d31f9d0c9e2f6852f0b2a1a3c27f86af08321044765835c85bb2ca447090ae85a7417c70a84d11d010b361c2896e857717b429d42b58d324bd43b984d1076e0754a4442b38096001214dc7a526320102096c33902590a066d88dab0a22362a10dc4271219080623e8be683bf0c3493c41bd8b221f3c2e541b98b2e16f20dbc39f27f106c613c940c833b093453e842714cd066698c938a832703bc5128a110442290a0b9c38305621a74048842e82af0594307958f2c6209b4228883f06f904a6307860715f5041e03f8e0503121c1439e4103a326555c28240fda326555c08340fb991e104c8aa831281d72c142ad8b06806f0694abe80dd006d039e18695fd0b85036626e913281a3183c6a240cd808a03dc0c981188197090c00140c58cc22b5c2e640c3a5ba34f2058c4490896205204bc65b2809021630682eb2a0d016e1c794d0801f0be41198069012e003c042949b00b6028617482e7144d02160348097001e021411982f906ce3e0c175949915290216a4c8a0e801f3dcc04282e905d6003c28e80a11431003e0348f73010a0ba4175809701621ff43e2800f07fe4ec4581400f9ee602141748069012e0bac4708a191666148c00740b18cfe198c50c40a1812e003c59980690d06200c3c28f73010a0bac17482330142002c50b84ed02be17dc5bc8367080613548179049089e13f4a4885770256505a050c09700d224c40078b330cc613b40508e790bee2de41b39413215a146c88590ec801f01a404b95c50aa6003c1b640a187fe3acc581409f945a086c54d4097865a021617c83670bee4002034c2f904664b9408e805b86ce3e0a029ce3b1ca2098c63d403f8d3e1a6c81489e880732754280403789364e5c4ad403581fa4712019c52b219d0066026807701ee37ca001c0391e7633e405880391e76000c2bb8fc2800b046407d84fe8007000c00280391e76016c67c803f0032000c01c8f3b00b607ac01a809f01421ac41d5800500663efc13e8053054a0a847d88dcd0e8a00da02dc0331f7e00e479d81c31d9a071c7e3851109a223d403c40358006001401c8f3b03c633e401a803fa28e4ba47228015026a04ac7664035803200e479d80050006078c67c80d10d620eac0198fbf0956016c15280531eee0a741508fb11b9a45247d74003800a00e479d81991c8a33e40a18fc501a2063c78f819d00663efc255805b003215b42bc8fc70d4206e40018fbd009243d424e9301013200dc7d8829d0d9a45ac7d74003800a00e479d818f1e3e06647228cf902863f142b68fc7037215e409a8ecd038600d401984d111ea03ac0378fbf000601a401f8fc080d300e479d8005033a1a8467c80d1033239140c78f1f01d605bc0198fbf0956016c24a8cbf0a1e3ebc6e68d2d24c23eea001c3e101a212ac3708d5923120acc23680031b0e3f0426386151f9500ce00284d100723cec67c803300d239148709147243a025a034ccf900663ef401c8f3b026a3b340e18cf71e3e438492c8fc109923f1c01fc5370c3d00ce00280391e7600640198e45026a3b340e180848067025c0cc9147093a014c0e184fd1d8500160028ecd007e3ef41f18cf8800b00cc6dc80cb09a200e479d80190386470c097812b19ee391401480ff1e3e05dc0028fbf00b633e447a814300f23f142b68fc70372030c1a68fbb00d20b1c9c640c396c60f040f58385034d001601c8f3b238639146dc8cf71e3e05dc0e1812b01ce00fc7de925521c23f1c0028fc0806700e479d8cf9016200fc7de84d100723cec0668ecd038600cc47a80859f920fac1d68433025e27542e84033818605bc6dc8cf900663ec40428f771b9a485c8db85ac810b030c0b78db9007e3ef467c80331f62032c02780851f820fb406c845b0d961b4c19380c50101036602785b30466106c6bf939e810b030c0b78db9007e3ef467c8fb1019611c4254931f010a1b543148e990efe3f2c2d984370be23efc2e091e6819b00fc16e8fbc818b3ebc13e91bc818700fc7de8cf91f92030c06282d31d99031601c8f3b0386186409791c50bee17d4014802327d5030e67c8fc51d86050c72280f52a1d02c67e28ec30286470c72240858066356201fcbe51b7200e479d803f010a02c49308f7d2351021601c8f3b010a33e423d80c304fa4a1436d87a11001030e01c8f3b24c23eec0428cf900aa032c0368019018605bc68b86d10eea0bec8ed82b3058e0b3436e86d71f5e3f2c0dd81b71f8e17e47668f1f1f8203f4a4e930a818700e479d92611f76021467c805508f6032c036801910021e743cd878b05f60acc16382cd0dba1b5c7d78fcb037606dc7e385f91d9a3c7c9a88fc0807f33e46dc8fb101861ddc67c8fb11b7200fc061c47b0daa1f6c46e862904fa0a047bb8bdd1f9500fe7d88cf908f600fc366845b285e3efc3148d911f95021625784ad1f962c247e3403999f2075409f95b31c8a03d40428039025a04ac4d39346807302140ea81451f8a06c47e3813f1c8a56cc07a80cd1f7e030c78f80c501b213f495d8fbd273200e41f08119296201146dc817308ea101c23d8fc108d611847e140d9839e4c8a062c1d5172d030e0ea8cf72b6501a68408068810b075409f8e452b660c348c940698ab6)))) (q (q (ReplayFast.packedGroup 6 0x1f5c237808888e7154429486ad1c2a2c6c2c08a5109a207549eb80611da2286c23986051d9e29fa35ac52909da238465b816506a91a7629489dd11c11986303897a82431e2440f876b0f721d641c793cd07620bbc09046378ce63ed231ac37511c10d6e5138a3306b6109c4868a248a27196428943538aa2557a096c6b106a503fe07f812c8b3b16744754627a2aa28e230fcc5b16c118560228b5883ef03d40fb44f5a71e13d217acc5b05e917e619b944e8a673a6c509435381520d4a17dc1e71c360e6c97f87a7255a538c13c909315fe0bea0aace15224e52bc0f3819702aa194c2768e1520be12fc1c48f6082ab0e244b78117022a17943428e1520be12fc0f386b109fe23bcad88e35006e1c4c1b8815488fb02dc23e86ad145214cc51d830500f214a42698a4b14ba0e52299c0b7118a14cc1d283a7071a28a423e80790cb61ab42f98a5b1196297c0b2925b24f609b403c866908a238f453245f3870a30fc91a81d88a6702dc186867508fa0e14615826f0b861ad49918a5f04a2054403c855b09c628a423e865b016e219c29489d314b61544aa0447d88fa292c4c1853314761d3c5144533816e14a44c186ad0cea1a3c5148111061a14cc46088e1266e2cd41ff85ab2922076428c8b7928222992299c47d1496260c514811103b60c3403c8a5f0aa6156c380815108fa292c4c1811103b6196c8b392cf071a062c91693e3142911f623e80b7224e28ec514898326fe1d2c3aa90ab130628a432d80b714ca54b42ac86990c3e154c52f447d8a5202de533847d14b602dc4c1800b0aaa083c2588a28816f28a42f9820f08fa296c5328a670a66219c25894990aa2076452f847b1d4e1044aa48f91016d17ce23e8a5b14ca299c01e85f303b114ce533847d1452007410791910ffa14cc3628a3a8a67299c23e8a29003a296c1cd92ff05224464956898288fb11f429985f9070e3cfa2fcca150a6628a4533949b03b2175630194be8a67299c299898308fa46443ff846b0cae21844328041061a08d43dc8a630aa6165433b933714bd14ce2998e1f08f914ce53380b72a92299223ec1d914ce46443fe88030d8228a4a4d8a150c0e25ec5324361870a3e74a40946086632e841748ad285a70e141bb4235a322200c36086130eb63bdc1cb83312989084606b84ad0a6507b60ec81ed04222d941b089bd05a62dc401e91910ffa1ffc3a6823485a717b45b686670c2628ec1b089bd0cb61ab423e855116d214a48d288e105a62aa42d982f906ba18d223ec6ad0bda2db43098a3b19e6469455443618cb61554975878916e2207c2f68b6d0dce3b0426885591635084651d81d90c06084423e85ed16da184c1b0834f15510d8632d8cf306c247ea23ec21116e217d48c885950ffe356c32d841308f647ec3dc42119476387c55482e708fa08445b8954916dd11f63018041059a2dc2108c6af297907b61088b710cbe19fc3fe87ff0e9a07b401e8b65041e08d4a5189bc846b083c32d838524060c8418d8b6902120c0c0b28235237e0df20f6c0fb137a0444190820f192e07b2108c2110d5a11f430192a688fb1ab41ae827f16da184c57c421196ca28ec32d8211137a04442aa911d0f721e243f783032226207c3e98321041e08645548b6f0c0a0e0c9a0918b16d9084646d91072b5214a41978eda83b307645b585d503b22dac10888c5173507662fc847d03b2277c3c985f883b317e42ac832303b22fac0b786150c3f0d5495d461588fa17e62fc86150e9642aca968be88c2b239c59245f9864607645f582111736134e2948e1520be12fc0f38389297e00dc0b2815d23e512e60b28112842308445b58a6105d6499c5f442118baa17e41c2896f0d5a19d418683ab123e12e429493b5262e084432a93370a0e2f842a88bcf093a007c0d4421194c20bac2ea85f9070a1ab433a830d0756247c2948115022e4ed498b8c79266e01e40fb869117c219a40d882110ab6134c1c6842d179917e62ea86ad0cea0c341d589df09724c4c2a9851917c2481c29491071566230499b875d276a494c03c85d3239a298417c850c8bab17545f544b98bf20e3459288b72ac904861828f3d19aa253488084b9036604822fccbe90baa2fac4628b9b0c1e17e44ef81db00c22b349f2815103b6093c592811122b517e6186932526462f840a8918d00f1175632f919b0cbe19fc3fd90ab061a17e42ea838d12e22fa22fcc65f0cfe1fec85588030d82246448e89df0aaa2fa4307897129b255243158331837e12b415c83308bab0e14992837717c209b4a658be888fb11f45f045cb8b224dca2d6c3bf146a33246818141027631d48e38c948a772094385452f8d22069a287c5890c26207c41088230f8a1f1c360947b1a4e10e4315446da0ea4d9c2369242895f196c3fb417b895e0884174828f0cb6143c190817b03025672287c7550e9a1a643b5817f1a1d12be110865b0e721cfc39d91130ede0c84687817d0d3112a6a9c86b488f72384a4792ec867b322c19e8d46816f02dc525440f881e37c223acc9d235a038c9378ded281911c664e926288b70b9c10c9195299d08268cb83670411113e72f868d1d0910de68c868d1a5110be1758c768813019c203c21f05d609ac70e872287c7087c172958d1c450f7e201821f1a220bf21d6d1931cdd0e5e30994c68723183c316437589da) (q (ReplayFast.packedGroup 6 0x95c47080050d5e19cc3479127013e196c2f6821f13e62dfc608937f0aa64392192ccef19d210ec2228ceb219a33b204fc0050d5e19cc34780790bda095c07591271676019c192919329621fd4193832b013e2a6c66382e70796338a195c8e11672043c48a8b2d08ce3532193c257000a1abc339868f0bda0c943fa94b1167601e403383ff009a50fc08c80f7122a26bc04f861518aa32c40bc90e8864b0c9c00286af0ce61a3c03c80eb00ce17b459d9127160a3bfc28383ff032e31b41df8c7d0a020cac19284e10a26043a193d12701d6001435786730d1e17b40848eff064e091c0cb8233078e42dc6f78506864f095c0849127059e3bfc08480eb2252065c1df83c7268a0dec86d9442863f087c4474247832e0f2c123425b80b23862122c5b10be103a6219913d0a05001603c800504ae449c03380e90476090c07591270b5a09146818141026e33249128c9484772c1408889c081d30014075912701d22c14121807900ce16b411d8c75048b096c1039344847701e40339127000a2c141218257296210cc11d8a9b05ce09a439087672ad6043a11dd4b10d5e0e1c4928915287e17c411d40e980f2019c0028257224e03a44e08243060a0c7c10f821913e63e8c4cd40e980f2019c89380e9064e09145564327a24e2e0c24483210ea21f249b883268913449c10f83279f462dfa074d12701d601e4033800504860c149bf85ad063e1d4410f87270f9a09a416d80e9078e0c9c35789252ad6306a193c30500f2019c121831f0432375c57340e98d5e4fe2002c07901d62cf412b89f5224e2e041938bf707be306435780670222397400285010a0e321caab94d301d231c42d78c85078e435a002cb3d04ae449c5c08bf707be306418280670d5e0014026811928062fdc59e89f519762b947cb821900fe3152002c067129e2cf400284ff002e3a1c244432784ae449c5c08079167a27d49bf87510f92397432e8697000a08ec02583268d2f2cf44fa811107fe104c60c8de1122a2b9232ecb3d0a0e0ffc20989151832514c5724247848e3dea318d1db036d17963078c1e8913116c57243ad856e027c59d42b7843e1b3a12bc38912de095c0f3905f11de1abc1718e15071200de01b81cd1ad1095e9ba832e81e703cc89e8f5e848b086419087510e4e5742075c257075a449c1228b05160203ac708810e81d7095c8938b05075a2c042138a25203a03ac1fa8f4900ce0ada122d1270d5e4074349864d0e120eb412b848907a2091451643d1824a0f42244c47d048b0914065838d04b64d121e8c4270a42244478291931ced095e1e886af203a1ddc89e8257060a0eb438486930cba4dec3a8874b0d8242ac3ab8dd3071a1224268856f24e611f2244c6130c620b6c24443d18d5e40743bb913d075a184c03c856f09a20f443a8874b0d8242ac3188dd305b60e34244c38107a90f4612b870926f5095e3bb83ff075a1abc12b89b322b237aa12bd01d0eee44f41d6912703da095c7a58b7e84af449c35786930eee40740f685e507fe196c34b864b0b5e16cc3858419168e31bc9db81190052095c1e683d11b9a25fc51e848914211dee90f95088ef3222caa747778d5e31423bac77520ce110c6ab4775887611246b143ad8d5e1a4c32585e5075a0e1c85b87459f4621aa1d6c3ad0d5e1a4c32584ff0d2e2d1c2f2804d023200a4a8080f70e161c2480e912704ae1d146e687750b0a0c9c9414775ab620f423a2c98d14f229141828125079a447474b914702f2364a39ec2e71c091c2e8938bfc875b407435786930c962d1c8938b0b0e162c9c1d68a328e17407459e47098d5e1a4c08488e28e03329c6ba85111ab91b8657690ec8dbb3b6c88346db9fe6043a368c65918151b3e10c8ae28a47149429180788d9b328c08743c389da4bb41e1854e85ef0c7408742478d9e091c366813705ed1b3e665907304c6098471b46cd848e5092365c47d05ce5552364ccdf11be3ada35dceab19a204d471542a3a6e2043a0cfc2a3033e41b2159c41308d20acc93546b5800a141a31ac50f1ba5186688987ff27560c6a108d1910c1e552497588030eb61edc15c85550d820844315447385d65522230c1650c69114e7bd84b7088633ec68d8ce6864f49ac2f842dd84a630e4963411f809a52c408c943f0b563482040c97d05ba26244188833130a11f429484d5064e21ac4c589870c9613bc2788521220e17c40408cbd287e106c024811f163635b474291cb026a3c3208fc64f0c9614a421894e10c32065c00f8763224e02fca2a93488103148420185290d5a141c8358d510212457c0fb87f508c201940318de11baa3bf47d090690102047c10b845323b90c9e16e898908fa14a419384ff0a0e193c3298005002e38949e5869f1d150c9e1938fb90bda11ca193c8350a5213ec1938473931a18dc4c343278ce60c9a16ec98508fa055429484ed11c20ffc4be83550cb6153c22888132ab5055629486ad0d6a53dca79847310da1aec33991070d2605541ae85290d5a19cc88385ed14d229b423e869310da4c5c53586690ab61b24a448b1b27920b7490c8cbd1bde3c1c2648337041a271432a8221003e348c0468a168d9313440448a708d771ad42398a6f14d611f4534863789c6156c723891288e71ad42a894f314ea2a0c2a8860f08e61644ab18637150111ce33484730ab2) (ReplayFast.packedGroup 6 0x224307863b1da1081e3358eba83d345f466b4193a3920ac2065c35f049a372453980cb16f505de0178e331985048e2f79413024504de9e78236824717bc84140f990ba3da419240eba3720f72040cadb1549015e6a98fd104c2403201bc545061d001612b805706aa001407c85452aea1402002c25701d6015c1aa803701020014357912725c20ee42c08fed07960f1c0f181232151015e12b80eb000a449c01b80810d5e015c97083b90b023fb41df83cb078e048c993886a82472ff415d91410a36137c05f825902ed015e12b80eb000a449c5fe80810d5e015c1df83cb078e4adc09182bb124a495c09b81778a1a3e5c8eb82451f7104de10393788247449c01b80eb00ae0f1c95b80f904ae1abc435864b0c9e13bc276868f24a618240f483cb0be247c42b385eb017e0b3c16e405784ae449c01b86af0b0a0b8c71a84df0156015c06e812d1f460a7c435864b0d1e17c47d382cf20f1015e357858505c600dc26f80ab000a449c5fe82570dc238d40408123057609642868f9723ae3ee402b850682471abc2c282e3006e137c12b886b09da483207cc0370d5e10a2077c0670a42321a04fc7a506f100de04f891502ee03ac357926b224e00140eb8037010203bc1f283cb01f22c045498521024503e60928e6f01f23af2077c0ef1cde46ac54b4123922a03ac04091270796451c7bd82cf050500de48a8037032605dc89386af01d600140eb80810426048c05f80ad09b60b8c1e5850d059e094c00b87cb012a0a0c09b821f01de39bc0ec4137a77a083408889968247084c0c98177224e1abc075800503ae020411382470b023fb41e583c72452125c286823d059e141c084812306421d443938267026e0a0c10e41379f3e04da123c227042600dc0bb91270d5e00140eb8081048e238428387cb0ace02ec8ed82530a19091e24b91e4844f00dc35780eb25c216141e381e921a64864470835506e9084e01b86af21c2084c97085850992494c0f492450a61084e01b84db0dc100de35781e71c2a417c1c488ef05c600dc9e241d7a44a52bc2c04193a4d605de119860323c904de677820d1f4a125c21e8fa0824708640778e6f043903a687090cd0941027e04091270a02141c329955708262454119809e8103001419384d3000a1abc893808101d20e1c0918109232652c485b832b026e138449284670da205dc0c98a41147a1c7c5234193824a257c80f956e82ef289436d8f0a826f1abc0748387216e134c3a24123a24e3bfc07483870102134c00286af024604940cb8e01216e04dc0bb8d9b16aa141a09bc1251d3a0704a988b468247449c07580050102289408880e91c02048c13e83ab08fa065c64383bf0796019463e8e5705721d0417840e981020014357912703263bfc0eb8a25022204dc15d8a4508fa03a472441d7a24e03ac00284d30102064c77f86af024a075c7008111032e0f2c1e38ee10426366c93b92e8842701fc1428a2b246e3b120ebc125141e044419441938102134c07580050d5e449c1d5810923261f2ca5887d5065e064c33881251d8a11f41238ca70b8201941098a0f10aa2874182937b2ade085c3a581d50eae075c19942138d5e0eac89380eb000a02048c984d30f9652c43ea832f03260494762810908fa091c65380650b8219c41a98227146221d4182937b0426075c40c422788fa019489383ab0442085442c81d71daa0b3c8ce8ed9044e3b821a9c3cb228e0d4a0ebc0eb08fa020400286af1d620b8c0eb90ed0ff2108c40493e905823b841de8ef486a7366c1428ee08327449c512810909a61abc002808123261f2ca5887d5065e064c19087510f92290c9b88a46865f042415d926b08fa10cc652832f147a28446ec8a44865f04941e894ad1b350cae2698b3516e62382040c005224e134c4bf81250656464c19789890eba0d5427688e10a9e02043fa8ec506da245440e408188260202197c32b0212134c4be912712fe0014271855b12bd0cae07584d312fa449c4bf8305000a19c4894898909c62ff42838fb907fe065c1e392b70b5e262c289898e86532ff470043278a4211f2192ccab028a3ad2123c3d106b61e3c5434137846638047208125032500160028137224e0e245168a3f060a1abc1238a7b246a29dcabd90c91431091e002813710e20cba11dc52d245d04de09b82b3000a1abc09b82bb14f228b48938a3f130e04449bd875108fa1b04a078a68826f00145169127147e261c088937b0ea21f2453b8137276229ea09bc005145a449c51f811107fe2384a5a8a7481f30b9c54b409f81d6449c0cb8247059e4f42002c07900ce027c19280f9000a1abc339868f0bda449c11d8233043e33bc6398eff026e324a11dc915224e095c04f832500f20c9c2c59589047656da193cb8307be2fe2192c0f9013e001435786730d1e01e42f68257224e27cc5bf806726fe0c143a8845b0f2e2b8c35786730d1e17b403c8c1b122a2fd4894850709aa30441ff835281f3027c00286af0ce61a3c03c85ed04ae449ca588325287e019c07c8b7f060a116c48a8ae281f3449c07580050d5e19cc34785ed013e042419283ff00f2095ca58943f009a046403380f909f61fd48c9821f0bd237846498cc70e46245469085d1077e0f2c1338aad0ba60ca4229432584ae001435786730d1e17b43fa94b100f20c9c0338324864f))) (q (ReplayFast.packedGroup 6 0x46f41b483731b7e48f4792817913ad020e623838d06460ebc747876b0ede1cdc3a686c103ea020c10c824b0e3645b41ad828b1fbe01f41b983691e4a05e44c881a7238606921adc2bd072209ca041c3af0ed61d343b786c10e6e0c8c850828f064220ac0c0803b0e361b4c63b863309ae020a1aac35305af2cac16b8ad286570ebc5d042d78cee491c23e82f90d9608647c1832b0bda2e8450194e720060e3416b88aa86a719dc92383530cee491c23e86cb0cee491c8c895491006201c393877306aa0e348c38b9e86ab19dc455823d1e362b421a9cb11152e0cbe1749549021d0cb610f847c86570be43659000865310546914327885a1882192c5d700190c3e10c873c85e30b9c97a42dd951e4052169cd5d0d1a3582167cca315050a36aa9953f15790a1e21b8d24850300f4a8a8bf319fd02c6175821f0162101a137c3f307f617aa0dbc38901760e7c0ae81b70346069488a934319c1098e3078a0c84c30bec1b142599e8a2b2212bc30305a5067eb18819591861a920c7c8d529a1061e9d3856b019a4aea09dcb37137201fc55240d38d9204ec0a28cac80e71f2c02583671f4608c2038c51100f101be2ba84f90ad2180c26e84db12aa067c3018413094a01bc038832d1fdd01c60ca88ba80df2acc8d2913a80db1a7c24e891a80d7194c181831d021249b4a9a8e32804f01bc3fe8071004e01b41d5804100d601cc4b391910ffa1cdc3a6830d01a6063c451810f1ce62544743930d063224ac482887881a7034c43c802700e601b432f86130ac20bac43d40d3804e01cc4b3803d127a01b41d5804123221ff418687370ffe195c03586770b2a063c451822f045a3c74901895c80db009c036867f0cbe009a036c0d30ffa01b4038d14f2546009c0878ca310f501b6039838100da315c868406d8ffa1cdc036807105160b9c43d4073804e01cc0388d812321034e0398071030e1ff48a780d284a73a1c9864187804e19fc33188f680df4644013c02704c201cc038806f0e6a1efc069c5ff120501be130802710be034c446806d00e20b9c145402781a6061c4438187004e034c037806d03b604440c187050ee250dc42a4187804e01b403882e925621cec3b78c60804f009c130883b01a620dc039806d00e24ac439a87bf0bfe212a069c0d3004e0e0c1298257030e212c49e8555090e25ba0c3c02700e601c42ff860f0fbe453c38387e504b2061cacf8832830f01bc0368555030d09661c180d3004e01bc036884512de076c24181110305095e129838304c2240c4798261004e20ec2aa80d300e601b403885ff0c1e1f743cc86ad090a249447b84d10a5223fc334857d0b16370a129c38301a6091e303896e81a7009c130807300da01c4483885101a6091c2aa894109da39e44ab8669050e22a44bb85ff1c7a183c3e9838d071e208c47286a50a32279c9f285591d0615e468490ed19ee02440ed8280848f091c32d88ce81a7009c4288261120e01bc03689610aa6034c0c3c1db030d034e01388510aa601bc03986fd0f5a094a013c0270e6a1efc0698256804f034c01388a904c20a34483402781a601bc036807104b205944bb82631b3a368c013860f1b49098e069826104b225dc45c87d310460e0c483806b011a021c02f85590ac6159466a80c111ca09d4a06425981a6258413182590f65098e069806f00e634344ab41cd860a4aca0dec67504dd063e03680712562240a069c06f00e601c435681bd071643244b780d3053a063c7908529059d063e1c5896f053a1ab4864806f00e2098caa8846508ce073405e802b031e0b72131c6ad21920e2c4b7829d00de01c475382630a8e159416ec12b1d2a01bc0388cb3027a14a47914263871625bc0e681e106ae23020e6c6ad1c1e160a069c6ad2192034c795816505ba36ea069c52905e2368c039806d0d5a034c6ee85810afa07843638ddf06e61a8c6e840d380da01cc1788da3071625bc14c8db5052a370413e816f039a0dcc6e8826301a636b40f28571115a376c3148dde84c701cc036826318c50bc61c582f1034a07940f082751e2e3be458d42f18d5a43240b282ddaaa2553458d41bd84c206f2167c6ad031e52241718862837b06f424182cc837b14a41c2896f090e25bc356806d00e20b3c16e92350576118443c81bd11e624f495892d929f506f60388551122e251c4ae84270cda18340de42dd85ba23fc4a5806f00e601b403892b108c21cd44ac87ad1a190b76356806f00e601b4038859f18d230fc39a91810f5a0b744998d0d126d0b76036807118d21ce43e08551122e57d443942cf85ba227c61f889923020b3a16ed23511321184167c55111390b1e0ea88c90b090a3603680712561098613082858a520012130c261297d094e129853e84c325dc13088510d621a7c46784870aaa250485b923511520a144b5426192ee09841c6807300e20e6c472866b1c790a1e4bb8881119e01b40388219050e1cd4146428780e601c461b428580da01c44594261919e01c41308fa3110225ac10f8b4b12ed098695682db03ce1ac4037807300da01c4454888104320a1c91587350c8a0c0c3d69345264a0b1c4b090932286150212cc7d304af01c403985ff12ed094e2718956848f01cc03888bd12ed08de2ec8ee4844f167c33d800e843b167c0074013802647fa109c3a1074508361f5943e8113) (q (ReplayFast.packedGroup 6 0x4be439d83a107222dc21d0c2fd15a62cac97f826d166211f217ec39713ca0e1c3588fa303b242dc5f88bd50c1e155483a84511eaa0bf495f439796560bec5b8830504c20e343358bf112e220843ac842a84c309849684391812e02da1bfd599016d0bf603c82fd061a2dc433886530ab20e1c59586b1124a14640ec8bf117aa183ca96858b0fae207c22891190416279217ecb2b00f20e1c497855910161ac42b18925025a0764334838d07361aa45b8881f0e9a0bf423e412d87060ddc096853886eb425484f85371e610db6a588faa86d313043b1435b87de486a19dc67b05cb000c2fa425d9eca357a0e2c1c52c3508268a684f483db07b458040f784ba056c12680410676306407b815b049a00f4107825d17662cf432d8bf7232218643fe876d0e9a0c840848edd240627d47278c1282b709745d98b3d01ee2fdc19d8c1905ca0824107822d14f201e41758c770fca1fb43a68773244e461c5c0838d02b50d4e36e95a884130b9419d8c190c0a253c1a9841904120d6c4fa83690d12431a1b4c38b0c0a06e480786a10d1639521adc0f717ee155403c825d17662cf432d88e914f10d4e19d8c1900f209745d98b3d0cb603dc5fb82e5129e27ac4fa8a790aaa23a2104c2e5070629e403c82e506763064302825d00ce08249ac91a0841301e412e80f717ee373423884d51a6903de59e82090eaa201c3a6876b06763064172894f1ce63a1c63784130c4e09745d98e1f13ea0e0c28c83530dea103c87d80f703b64aa41bc43538a3a1a1c341824c84130b9419d8c190c4e04244a78e731d0e31bc12e937b06422e041078f0f0a321a1c104433b94f209745d98b3d081201e2197c8230d82567a172cae514f22cf410c807904ba2ecc172806704d61ca43f685e50c5909761428b3d04ba3064197824d04ba30648c887fd0f8a0cea12ec24d167a09747d18ae4869b14147d58ad486774dc460f432f843e29e2192c3050cca1b14107803d0b8e1b6212ed1910ffa1d343ff867b0cb60974258832102120c943718c1324062fdc2fa8782864b27d4234855517ed097610c8a7882b70e0c1868675037a056c45541058d121a2c6bb40838b2a0c342f68677020a179c2f184cb22f6020c70541058b2a4eec186867706764de4a9c81050d3e18743de41f38d1a35e2080c0d7095a0402062c6130b120c8c8c880c51dee0e5c948875b100609743e686c10e3a349ca6284ab01ae07ca16bc2212b0d0ab62f6867318fd06e620881b88197010406540d189de48ca041c5e323aa004202bc6771161000e33b804704fa020c2ca867b0006034464740038b2a19dc1868cff041e4cdc023827d0106015c2919191000612c4a79853d1375011e2ca8677061a19540238c5b01423a1a023c5950cee0c3467f820f266e148c02b8083055a0b5c001c59519fe4dac33b830d0caa13c433d838506ce011c1a9800304a21cb482690ad0aee1a5216bc99909610ab62ca8677191e020c33d80d186ce000e33d8003008d020e0419246814308b46b74083861a0e6c1c084a880af165467f867723221fec3d188030d821c9c0688083055a0be42098603041e197c0508a9515362a5c50783250a3e0bac8d9855b0a2a09ac72c823d251a10f42b48056855b45542ca8e25045a387c31394b126690286301827d01420cbc17c86331622134472c408381a2020c1978b1516222c4c28f84d52a96289a041c10f010603442ca8cff0cee46443fd90ab10061b043fe914f29b255242ac82db06b608b416b936d09da4fec2a593eb0a6609b406690610559020e068859519fe46443fd90ab10061b042d886050a46043c041834d06b7225454c434da9b2585c2ac82e9257e1f42068cfa325d6165467f913b069a46443fd90ab0a46043c06894d906b613442ac860318a626521adc10f0d620344a6c84d10ab2314c2c189951bca104c7f7434d8cee35f2192cd7d15390b5e3e883250ab60b5c5164325945e0b5e239810e857b083c25882fb051753cc78994fc84b7180c7f04027804e096a11ac0270469048601381208423009c1084273804e455a125c0270dad07d601393de83e7009c62f40a3804e028a080c0270dc9032601386b68107130c1f384c72276118a023c6770b2a0c346cf40038cee491c18685df000617dc17c83550192011c04140c98bee000c2e98cfe808f167c2ef82510cee0c347cb936b22f21cb411884211cb600c4023851d18ba03240068101084103260648d2f1a620f84a7a847f030256542054101827e15dc6664083a6d6020a001c5f705ae19dc92392e505f207cc33b92470bbe3fe411e85f702020e340fa8003163a0ebcabb876d08821c9413441f5871a177c7fc82510cee491c441834d08724fac7fb41018bee0c3498685d90cee165408090030bbe094418685f7188e17149bc946b00ee42d434f838501060dfc1318f8329065104466841713b507ce17c92e503e60c3417c92e5001e07d42d98ffd07ee176a0fac2f91b9a288a0f9d0010bb2400c0bcc60f15f9020e7cb872d0bb5000e97282f90006086412885df1f0654042ed4003a5ca0be40bc80030b8217d4800400380060c34126867724ba020c1a8417980064b9400782f9061a0c8c52c82191f0640042d985f50b8219dc1a883a502f20af441581f30e3645b4139860f200645fc19241799f06311c85d8fdf237e) (ReplayFast.packedGroup 6 0x1c403c804301ae479455b838f1ed60fc440f874d063a05f4166899681af01e41a78042810701c403c804323ca020c1a78ab6810711f430980710cce010c33d935705d618b41c683930fca1f9c3f187ed0f8a1d3437887250f8e42ac3b9913f1d8250dc0f68675061a020c06b831d0c86349c2e684b5047a097c1ac811b03ba052c01385090f56149a06bc17d01ae04fc13440d78212010c33a823d04be22ac0a080d7132e23040ef40d780f2010c1c281050d41020e4a2832080e3184c041807105d211f4aa782190fce1de40308725128901c603c804323ca020c309807104fa2d5c186847d0d96553c10c87e50fc61de439b90ab16620a3c6e9826d03020e341bb83851395020e03c804323ca2c443098079008601844b781db070a26aa038c47d0cce090c309954f0fce1f8c3ac87c7215637f42e78ec10c8601c41994079810601a403c8b110d36181c2f9810f152e26ac3078678810701e40348b1101060bac23e408380f22c7c06b80691622020c302810f03b2093c30780cf29ce2c8c2aa838d0b8626aa041c0d7061a01e445a869f0d36010c08786090c1e55140418b2681af01e40878079160201a4588869f0d36035c0ec89250c8e2a5a06bc079160201a473e806900f22c44a9d881f229e183c33586590d3e499c89c82e9152e181c58f8b231dba055c4d5407980f20764034820b173e23b434f869b124a010c30780d703da1b2c186954501062e7206bc69f00f20764034820b0d36249455b820100f20764301806904162e5402185510aaa2e6406b89ca84171a7c021807903b2180c34d8925041608442aa8235132e1a74565423588fa1a7c021807903b20ba434d892500d2086417c852906a60aec2d8836b0e323e3a108c69f0d3601e40ec89250086180c5e98ac71216183c174926703da0c34aa2808317a1082e03c81d90cb61fbc34c878904821f4c3b9881f03da11f48c3838d04160842041c08304fd084602186750d3e1a6c492889315a20c34a35934101062b3a105c65b0d3e1ee488987ef0e76533c59883032609080604b847c81af14a4230407980f201a434f80d7156e08845cf860f2af64dc4181863f0f820e5a06bc07904022b4430780d684030ba411080790b3e01a4021958d08fa08cc17c89730ed60f8ca1b81452a21035e23e8b792b71033e2c5846c816f049405b40798086181c2cf80cf00f211f4acc88a70aaa278c2768529289a082a03cc079064609f406b847d0c7e183c10f92152b72569c70181bf03f1035e86f847c819f181c0348b9517a6183c06787e52b3e11f2067c7c51d5211f203cc60700d201e45b28bd3172a0c14a9d838f016e207c413874d0ee6460a03cc0430a5201e205bd53b1b663dfa03cc59f016e183c2c5860700f2033c06b8b69289a13b42a7816510d5035e182860700f201a41008b9901ae13b443542018d360e3c1ca40d78c0e460205bc04300d21a6c5b78b9f060a0e3c03c8529072901a6142804380d2195c6ca806901ae07648c887fd0f8a02dc151810f2762010c8c887fd0f8a1fec85588030d82453c1008078816f01a406b80b703b108069d8860f188a2b243c640d781ae01a4100859f23221ff43a68211007a083c3628321063607b4084864308fa08d4358838903ce3e640d18165114d08d68c888070ee6200c36087fd229e08d43078c4508e617ec2378b94846b2e7c72788a68423035c03482010b3e01a419280fb05ca07b206bc0690402167c06b892713c6155411a8bed064a095a06bd19110061b043fe914f0402167caa4860f0eb61edc15c8c45095a035c108883d04961e6c26c95bf064a095c4f04211a322200c3e6859f0422016480483251242095e00181ec840322bc0878201042226aa100c10f1052080454b810f00822c4417490a700062c9a100c6050716043c23e90d108e62c420cac60f072d02de65180b680d32cac0348bd5032a07641008be70aa20dfa120c65b024357dc0904201832a076412089e500f219a495e927b17e215642288bfe832b196c0348bd517e206545f3871f00f1065612089e5032a01a48d28165257a36342b588e0832b01a45ea824113ca06545d0865b15a60cac084820103aa343c3b587890aa21b8c5f34201865604240ca833115a6080412089e5032a2e8432d83550d323a3c85d8755071a09b412b831a86ab01a45ea824113ca1544a008be6865706541988ad300d22f5412089e52a2e3ae419085510ea21d345f3873b0ed60a24195826d071a1a02100c219016d01a612089e500d208040ec812917e101a6100819500d1080612089e5032a2e8470f8331040201e45f8866924ce183c0c78b708403065412089e50c06387c5d0892f01f6104c64485bd0402083cacb8b710bea0d9c1aa42fd8bea03ea120ca03048207641c88ad307060bf45b8830d00f22fc433483970f823aa405b43978fb2208491c4241848206545d0847d05d60e44569838305fa2dc41868bf10c1e551417a824c84830bf41c88ad316e20c340ca892f045a3a1c98683670bea0dac120905287230bf45b8830d032a2e840bd81d908fa0e442a9893b17ce54cc276930d04810e460ca8ba10cb6280caa142fd832a1d3c5d0419585fa2b4c595839713ca0e041c885530aaa2f9c5ea84ed1e7e07645f880790442183c2c586692b361f6441081950bf50e4617e8ad31656))))) (q (q (q (ReplayFast.packedGroup 6 0x551412640638cee0d9c1a8405d80c630a4209804700c630a44b183130162018c61486030b7a083c617860f008e387c57893c509b62efc02e82e91b9e54ca058c0631852180c2de820f185e183c0238e1f15e20e149e280d9177e0ba4a9987e50fc61cdc855828f051254ec03e826d17161294a06909723c50196a918b4880c701943f2804700c6024c02840638162018c34d8e91185d02c62688c45185d01965a4820b1509018e0238c3f297a30a2025c4d50009011e0028063009602c40328c29008e0444617858b2b6e2a12032c047009607740318bbf03b602c40888065041e0d1c190406583ba012c0318047177e076c058811116a236f47648c03259e062c03e807f15e218141c18c2f055e203488e826d0f7e190cac54063808e02c4088865f0a4a03bc08681db200a448c7a3867d1d1a44bc10782b90ffa1fec402830706120ce437f874d0f461b0c0a69585029e0524076806300ca06ec0c181590dee1be437580c90146049c20f855d28cd043632f81dd17724014107800b0b1e104c3018bbb1c2e2ef2077c525008e02c408881dd23221ff440287c50dfe1d34ac685e90d8604343a1820f044a0ce400580ef03b62af41c186072ab22ef2077d585029e0524077858d019103be36a86f70fb6060c0da81588163012c5a48525008e077458b81db0cbe077458b9099145d011e4c480ef0096280432f81dd13a2149433e87fd136223440588047041627ea077c04b03ba27f472e89f1084e17d47e940b19362077c0ec404b809602c44fe81dd0a5227c42908435084e40dc4c4806705a502c60ee804b13a214a40fd86ad057627ec2048988809714a435681dd00962d1c7dc850709e203bc0ad819701624994750801f1b0e38349e4415ba3964512077c5b3048502c602585f11f71012e29486ad03ee02c40ee80ef03b607ec02587f502b6019c66c8cef1d42087c37092190e0230420adc52900961fd40fd80ef03b6044405886ad14fe056c677814f16661bbc28c81552415012e3e586ad03ba090c716804b10d1056e05881dd296203bc0ed81fb022214a43568a7f0fea056c022804d02fa100c535851901d20a3417c928e82fb07747d08f5b16663a8428c817c82b729fc35a841b07fe14646f08a1a816303bc0fd852101621d3c5be40b18a4207741a9852901de07ec0888a7500ce02c40ad8e5d046a1ad402582431822087c76b843b19d5090e35681dd24d638b211ac11107fe13ec76b8c110b564eea058ca750d5a0aec0588c1081df07740778235047b14845d742358f96077447d852903f60d4c52880671a6e3b6c11a84ff0d6a012c677821f04322ee47438abc846b1f2c0ee811f28ee104c677821f177103be0fd81110a5207745d780ef14a107ee5178067167214840ee8b171362076c66c926523520bac14341f585d62a12050c0a104a5077611e82430d6208d40ee81fb03ea46443fd90ab0ffa453c186838125fe3b7c91a826d2b1e4d04612423d847a08d40ee81fb03ea46443fe874d0016083c18d830307024bfc0ff8f971d5d090e12181fb03ea46443ff8b5113fe542c60042438baa08f411a81fb182a07d211ec10f03f607d411a8a9d1e2628ba11ac6b10a32077497f81fb03ea002c108c299276d082e10f8e1c83f723140ee41f583ea07ec0ee839b185e0c34a46826d0c1e4d6c7d18c2883f7488c76441f595e22d240fa8ec9150a08640fd824d0bea1c5c3098c290ef20806084878283f73b7c0ee41f5950a2bc45a881dd1a963b7c12641dd83ba0a140fa8c2917162d2481a8c2e83eb0a140ee8b4917160c147d18af1150a0014033845a83db234c00241dd83ba00120efc325138507760ec828516a207742ea89bf16ea1e2426a87e5188a2e220eec1d9050a2d4419285d5165e265426a9177021d07660fd8b87168627ec088827082fb4864a054157864601020a0c3130b2e166420c836081bf04a402840d78282292452c800501be29cc26a80d681bf165452c8a49071e19ac441815709a2037c70f89910aa62a1420991972212096c313845f11c23e44152856b0dd1037e52c8a2301be580a0abca591492035e1c780d68283292406f8a59071e19ac03c913881bf183c54840d7840e2a4203cc65b146d01a6222800480c3037c8e94043a09e5112002c043050a01e40218141000a0b344e5400580d2001402186ad0a5211f415d80d705d601840ec414188fa001403480d729460504002804300d21ab403c875122261f240ab8553255e2e6455b852911c20aec1ff945303b1055e002865b0f710506002806908fa04440ed80d728720c8206bc0790086083c10f918b03b101a60348b9d008601e416680430a52001403489e101ae154c2aa8be317a2230427688e1021231bc1ff81d917da0cb4a0840d7808614a4002865b08fa0bac15a40619c3a1dac3f282c7286d0016030804300d22c9c33986ad0a520014990406180861ab44628b1100f201840ed93d71355018658880430d5a01e49578a9713020182038ccf11e6e04e4763406981ae01a40a082e9075601c42e0836b0e3211f467982f91891050603483ab00e2184c3658a970cb61fa2090c6590241020e309953280d301a404141058c26199c3dc913924164d9c8fa87c70fca06fc98d862d058207d2041cb11156e01c432d8d4b08f901c6041807101ae2a5a041c083060a) (ReplayFast.packedGroup 6 0x1ffc32b83b524060e342e1803a824f19ec5da8bb723221ff43e2937102922c5208cc119024d052610f8a4e824f273c5d88127000a14946ff8b14824f15545d18b1529362aec30383832ab22ed208cc9cf0a461a0c40187fd0d8204642aa8ba30c06104c02d8bb5000621fc07b41198cae1e22086c35d21b9040e33886fa82032d0408889f881df204409584f10a0901b600285b7215a504c2cb859524e9018e1178f9102323eaa02dc04100b6011c33d836300c644ec03680b10b6a52fa058c005215a4334a09406d808216c4a5f406380823e8c023405b808e00f42c789b71e1d011e02080050a4a016c23c86830ffa02c43fd87a30076195c9fa80471b1e27ca023c04700b611e434187fd0ffe02c42e4810900761fec3d18657240603bc9368005071203f446385c90212079c81194bf00c601b424d830a81df363c5fa40b18d6211e432b878909ce0e240f38f99171901b69e281e700d9016e002852500b6011c2af84ed07021ac432f867b0162042428092ed267a4afc2ac856d10360e34a3f40b188f217249f6900515622e3432183c480b7016c91181e70d620e1c02391910ffa1d340778f99021211e40588b8c81df488c0f386b1070e06a4152801c816308fc7ac405b8d62011c28c84790016083c36294c10961011e23c8a310cf617dc002867b06c653aa01dc05b0a52040402d86ad007603bc02380b116b600142be82bb17762ebc92b810c8203040c077803b02022eec02d86ad01622d6c0028baf0a3604360eb95aa820714a402d410180b603bc02380b10559011e080805b01de00ec5dc8005008e13545d286ad187d0406077803b177204041ff80ef00763b3c5de4101816200ec0778b5b175e04940818a51000a019c1ae8c9a81df0a1402d40ed801a001206cc50f1d8102c602d88c501610326219913d25ad02c601d8a51000a019c0588bbb00b614a45d78521084e357492b851b163502c601d805b01622ee42f68675220d02c601d800500b61ab452880670a5208f401d8b1714a2087c002859f008e33bc11990c9177a2e9426a945a8077016c01d80b116861ab40028b390a42032458381250a522ff415d8eed04362d12064c03b019202c45a18a2f061a016c33a80d91f6a2d1206cc2eb0c1a011c1c29544819300ec08740b18076016c06480470d5a30fc59780b1021d032601d898080cb0cbc79e403b80ca016c01d805b0a520194110859f04fa0eac119828d05f256347c5876b076e051467140658192019457580050812286a032c0c9000a03640328409008e2a0cab1860f0252515c53540d980b61ab402390c901b20014076838f16ea2ddc5c440ed800a03b45ba8b8916fa13543348eba81db016c9108155048103666138b87016e3042064c05b008e1ab48d2859f00ca2abc1828aaf071e016c3568529072a2b82058c58b28ae0012032c3ab00ca02c414682f900b6001450d80670a520ea469240b180b602c44918046816330440328aeb00b629fc0238c27061a0b3430782eb29ce0e34002948d0a42019c14a8286814f1ab428c406580b600ee35680470cb6019400280a70bda00ec54086132a8652f40aa403b85d2196c023816f0432019c13587230e521c9c3f6876f18ee443401d40a780b60eac1a9406585d209f41d582f9000a09f402d8c110a4229fc119821922b9016e032805b008e46443fe8803100e1d3439387730162032470f803d041e03645de810f15060bac05340d98162032402d804700ca0e2c02091910ff642ac40186c10ffa453c191865f2a9253644b88c4501b211cc186934100062a0206cc2b9037e23e41cc83db02010326032805b01922ee4613847314fd032602d865f0192464440186c10ffa453c06c80ed09ca2cba076c0c9021d036602d865f019202c48c887fd229e1f1402389c7021d032602d80c9059e309a064c06500b601048c887ff008e02c41c5865f0192552423982ef14fe02c4023805b2a920b6c32f91910ff642ac4b8838d10061b0462284d129b22d7c0df84ad04fa1ff48a79499042e1394ac78935112d03265dc8bbd0c1e0c341cb40b180ca003c05880c880771d3439b828f0f120c8401d86b88193016c06c80c92a91036602d80650082464440387730ffa1cdc0238bbd15de53948508385061a4c1a064c065051902c602d80b1008d019602d80650192036450d949b145d036602d8065008e036454140c980b6019423c865f008e001406480d9021e087c9d692ff2656042413a83ff0806213c60040d9a3221ff43e29371025208fa064d1910ffa1f142cf8b3326e2305415140b1841e0a02032c06500b621bc023406580ca016c8c887fd0e9a02c402383890d62079c9e28f990c062a0c577803d29520af45c440b18c0a4f14023406580b6011c1c486b103ce3e64613405d85b60e342688b5e80b70174601805b1852001420184d51d9e30ba031c6b103ce385482f81b723e5016e03180470c0a4f145df8c2f0c1e01945c5866b03ea016a032c06500c6011c3028963255e3a7c17a89eb0372088a032c063008e30bc3078bbf16920e2c4b1820f045a2aac5428b8b05d60c34aa282530499018e5788047185e183c031806505f62efc17494d10cd2305a032c063185e2e2c3358971103e1d340328af080c7011c1c68261071a51f40238385061a0ddc2e28af1177e0ba4617860f00c6)) (q (ReplayFast.packedGroup 6 0x1ee404594f68107016c0018127007a464440186c10ffe195c0c181650105060e1c2923d247d020e01d9203142e29340418a6e824f016c062c67b024d022e19081090305002632b808b23221ffc00484ed03e9002649891910ffa1d343e281df0212002427f83ff2762061c2d140098cf6072c00481950016077c1b38115022e03141c5808b0b3e13f44ce85ef000a100c81741f5a40600ea0efc5230012065400591910ffa1f14045859f0a0a14041ff93b10b46043c31d912d0aa200ec0b281a083af429400241cb80121c3a0cac08b23221ff43e2820f022616a20c3c64305ed022e062808b00e20024005820f2932002418b800a81234bb401d408b8082464404880c507060c343ff808a82470cfc091417394ae4cda048c00923221ff4087820b14e1022e32f819480134bac49880c50706075c8c887fd0f8a181ca4c820f03ea072c49482b10e66024413b81df001252c4062860707060ac4048873304ee46443fe87c503be00240458c5b1a4613fc49492af000a05cc0b384db0ad6061c24f803b21c2154c078855b13ed077e62d83830c0e0ac4048873304ee348c13a808b12524abc1ff840d0b4651ec0b9858702ce187c05e8a090aa624fc01d41cb83ea075c4989499041e328c0628c5b2322201c3b987fd0f8a0b6c0fc81df07fe103420a85a328f6161c0e5861f1519072e186838318b64bfc879948d03960e34a9883af1d962f120efc607061a0e0c62d82130122022c14990f3039607eca98849f0a0a077c62c4213894a129c4aa901a83f3181c9578383121e09dc4e981b712aa51720dbc40d036d07d649891910ffa453c2c580c503ae526410787c527620ffc1d98607255e0c341c18c5b03ea07e4252809103f609dc69193a483f70c34a0681cb1c8507e63038451091e4bc494e41f5818a0e0c303849f094e1144048808b253a077c1368c5921e6072c0f9d5310a09002684d800883bf181c7b78d0908ba0a6a0ecc60707fe124c8b485a683af46443fe810f018a200c3608660831f061c47040c5844e11e48c887fb21561ff48a783230756195c062818f0b16197c30795e32b1e25c4b188559037e07e4228874909c214d40c2418f818a1b3451041858a9200ea062c0c523221ff4ac68980818b089c23c91910ff642ac40186c128be1564062954f0c5613441138c5308f246443fe958d12fa28cc905855300ae00ea0bfd2bb0075044e201800481d713dc7658362809f013c92740719f460a141c480710226021c002922326ea079c358836302fe4ab407583cf04260b8c15285f7003a1d1c645804314e613f4736417f95b201c2089c0b505424eda038c38924464dd40f386b10b2606942d0812b05f60a142fb83631ccd010e60e8043178630cc038803b209e138c7e690c3181205fc0898a0682ff19a42a9952a80872d3c0218a07031e075c01d404380860eac007404382de063c01d83ab008505d689087f280e3063c5e18b4f03b20e0486886b103be281c0ba815102fe4afc0c28c09267a01c497641858aaa4b3ca8f8189030a2e3c03f81d507364bfc0f98af682ff077c60e8669140e3f342ac817f181215548fa860f186505fe0c78bc303be0e0486881f50ada05d467b85f700e2322a0bac1df031e2f0c1c090d103ea307428e8b4f03b2281c27691bb0a9e2e3c7a4951f024a1554ab78c0902fe05d424a8d8883eb13b4470875d10d600dc248854e83e70a549fc41d983b2077e0f9818f178501c65a7800502122a2c03381f50c3608cc1908ce50ea60d8c1b386c30756077c3e581fb007613b473c86e1183a33ac2908cef029e052c27e81d502361444987856900e107ee295830d07023a2a0fac607297e2f0c5a7818f0076075c021418789da13f40c340438cb6281c1c181f503f613e427e804301264944a2e93a707f907ee0028bc303f630242a887890fca10bc54542178052432a0fdd2fb0af243220facc1d09c614ac0fa804398121544295865b101a1eb402141f5940e0e0c60e8bc312da181c04989d3000a064c82785210776579c5c781b105fd044e619860f297e079c0fa81650226125493d41f58756077c5c7800500763074827812509c61484ab841f39866183c1d581df28322e3c1c6866b12e2208c360903d06c602d20efc2fb1785068627683010341077632d880c83af154c32d8c330f12207c5648c1c831f2a2c1d5800f03ae0e341c7818f171d075e0eb9186831f0c3454582eb031e281c1c1837704da30cc3079545049a19dc0ee876b18c107768a7958b0b0e4cda0c7cc1d186619a4933860f031e2e3a0ecc111140d075e6198769215625c43348c1c83430f0c0d041bb871a21049fd41b7882a2b520dac39b1c36522a0c5c383281a3eca0c1ce870c0a0d349eb40a198b60c34050417da05a409c29b8f2682b32ca4002414987de50fa08cc013023e390c2c240f781ee2ec458a814917460464527821f04161c8c0ac8e2104660be413589731f060014a88868d089611247c38f8908623e120acc0a70231052607b8bb1000a100c26a8ecf176903de0a48ba3162a196c5da8119000a13543568529057603dc8bb8f5d0aaa00ec34e89ce829304645da860f0c06104c3de836b1c7e0014527811900ce55a4818877503e5049e00182fc82332edc08c81271761046602081190cf6000c17e8ba30082464408c800301ee) (q (ReplayFast.packedGroup 6 0x60402c81b5032a062c0ed8d0f0ed61db43a687c7021e196c0bd81110e9e4fd4000831d034200ec035864309da4c34a4f824c8087086402f40018002010a03cc00100f1035e00080d682030004080413b800204ea040c0010101098e0008262833b00040ce427180025252126c00104990476000811c82a700040a942698002276a133c0012829099600088a084c300047fd4257800226b2129c00128e1093e0008ec884870004972423f80024e1a11ec0010fe108ee0008942846b000442642318002254a116c001170908ae0008b40844f00045bd422380022b7a10dc001166d08060008bfa83eb000460741f380022eb20f6c0011321077e00089ee83ab00044d241cb800228320dfc001163906ee0008b0e836b00045e441a180022e4a0cac00112f1062e0008c22830f000443e418380022b120c0c00115f905e60008ab482db00044eb4163800229ca0abc00115d1053e0008a7c829b000455241278002288a085c001137103160008a368147000452c408f80022922045c00113f1018e00089c880b3000403180592446303a02cc001011e28342aa810f0002022c02c8042811f01c4031408b9f46018a041c4470009018e000838115fa043c32d805f0432018c79f8c0f07ae28340f382fb1726025c4c9855100fa12e401d40638002043c57e805f0432010c1738265041609b439187e525fe09ac3198b93000a111c11d405f80022a4202ec00100a252f4021405ba296030202cd599152101560008f38808f00040bc4041a3aa1a9c311403d89da4cdc3898aa3262e058c0d0401d914a00ea005c4ed007500261868654800f0b9c1758ac08007342c6cf40018cbe0024003800b000200f48cd40018002000c045804080170024000800b0002000c020833b27a600740038003046207f417c8d7d1db63a6201cc60f08aa42cc32085fa80074bac00380092322200c36087fd0e9a1cdc000801d008e000c1738f13043218cca04828f0642134403e818104b627b2001c0010012001c9758003134615542ea8adc800700740008009000e011c01c81d52322201436187fb2156200c36087fd0e9a552439894d9188a156426892e10a3a000c0a689a0808f043c3988f131542000e001805a807b0a2c4cc40398d62001c0048001070218c479f803d1f2e52fc2da805b237606d40b64007800218149db8001003a00240038005007a083c0208c5b23221ff43a6865f00aa043c1908109233653f49768b7300c50026000801d001200e4002807100820154291804680ab464440186c108e61cc446980a11751011e020803d041e464440186c1021e011c5d5940f01422f12023d191100e1dcc40187270cbe0baca1b8945200900e60048001007a083c8c887fb2156200c360865f003a001401c804708e655244b888d308ee2ae2023c0052322200c360801d15ba10bc56182fb00b500e6002919110061c9cade4009824e0002003c05b1f46022a000c01d001200e40008007140a3c4c4cf4007800e00ec2a992ea800f00040238005003a00240038a9f1e26043a003c0672322201436188030f9a1ff43a6852300120444190814f04320adc0ed8af502162afc02b8af2800300240008039140a46443ff801d0cf6195c00285f72a16301c3038067129234ea000c38323221fec85588030d82197c13e8039003a19eca6c9549188a183c4b8847305da0b8425681bf00be00041cc832302ae1ac41e44001a322200c39387fd00121d7c3b287610e2a1e8405184d900b2015400080071092446402e405fa3221fec85594d90cbe25c40df88030d823114256800911a6011c19183990ec2028c47e9223127101761158266807300e417d8046807319ec007801d007200240878473163100e600e805f00ba01048c887fd0e9a00e404188f102c226a496140398cf6017c30393d7008242f497d85790af60d9c047920f0071020e303838b021255b4190820f031624a413b8475226101768c887fb2156200c36080090cbe020c02e8bc080bf00748c887ff0012195c02f8083007611cc9018c068107197c02082eb11aa1afa02fd19110061b040048bc103da2e9a005c67b1b7a002a00ec05b0106007402f808b8c0619ec2098005000638fc2fa83672825017e04591910ffa195c02f8edd1455017e02f800b041e46443fe874d2945022e041805f00b646443fe874d12fa022c005820f0636190c0018987000a24144c6408b80be25f4041805b0cf6180c20980051ef2000c4c3851f041e17d41008e68803b016c1c092ff23760e6c041805f0cf63cfc00e82910d621a841ea83d90b6a01cc0f181f28107017c02d91910ff642ac3fe914f0012195c4c5808325fe2a2413694d927ea17fc2ac92ab0075020e004805f1316016c8c887fb21561ff48a7867b061a003c32f92eb0aa600ec54481bb12e1017e02d91910ff642ac3ff80090cf6195c02f8083001e022c53692030076197c2e185e11511022e8c887fb2156200c36080090cbe2a2402ec971188a0174aa440838012017c1c486b103ce3e64544405f80b6017c1c486b103ce1074041803b218a3cfc00e820f0b6a11ea041c1e70d620e248c887ff0cae480c7cc80c514e1017e02d80830716181470f803d045e0c34957808b02ca017c1be8573237e0692045c0831c3e0e2c302803d045e08b41078aa723221ff43a687ff0cae) (ReplayFast.packedGroup 6 0xd6828904309ee13f40c28e650a6e04d479680351de10686824904d02d634ea0cfd0411a66051409e8f4d23863ba2087c00d00e60534a5f8603021d0656006822b0cd2260489c410f8002043c4c090868327002c0c24005887200120c7c43f0009062e21e800483031104002417b888600120bac4490009019e033800482e710ec002416b889600120b4c5210009059e213800482cb14ac232403b8a9600ea0afc54d0075052e2a7803a825305a401d412388be00ea090c5630075041e2b2803a820705ac01d40fd82ca00ea079c4f30075027e1c0809e81cb154431240d987820712068c41101a1010e1c28042819f396400240a3925a0012042c555020d01ce4c08073010a00040018fcd0146033c10d40a3930201cc042800100063f343f7860720ea114487391771a26235a039c00d000a000c042800100e604a410d4085810a028c05081ba81470e0c30280a2816f11542ad853a8147000c86881bf047a499a042c24d0706181400193b7018a184c0df823d010a551418681ba8013165433b800880e713542018ecf000501b62a8863880b3562c983897080af0c3c051400d801a015c2aa821b049e13b4036805902220c3498680010cee00242c395b702c5017e10f816280b3003402b855502c6003402b85550436089c1828201049e3d241b1937f0e9e0444092874b03e637d43ab83810fe6040c1c686b31d7e097c64d4057801a077c02c806300ae1f9400288d30005015e08581ed00ae05b43a6820b295200047d181d480b307b4085800d011619a412784ed00da19dc1868009261a161c00088390006098c07287c280af022c05b8002801b001403680590aa600ec2768e7900ae000420992e318de163c039806f0dc2003202bc0030b1601642a9803b000a015c11589810cd2017c0a680d907fe101420092ed11c2042428e80e50f861bb43f185a50c223114316821509ae111c16f82730295039685587bf033d03662c585a325fa1f0c22890ab25be4afa02fc6070a32240474180d9071a105468440578006162c02c855300764db402b8c6b00be0e0c28c8e8301b20ffc20a85a31c66222202fc0590222000c2c595b708ae049a02bc0590aa600ec036805f00ae087202fc4ed00da353c9b6805f0cee39e41869583000a181c1c1851901b21054104802f0ad615cc86a816701ca342c2b740d9831e4bb202cc10b000a016400080030b16022c11a846b04c6036420080f30f8620e40f640f38cd242ac3df8ac90d4a58c42ae845881b319a42c585a31d9e3f544e687c309ae0afc8558ac90d4a092c2ab406d81e60164002824d000203f4001812107ea08fc1b5806d084e055c11580d90442156495592c4824300ec2a982711c22022a07ec0f30c0e38fc0028519049a016430980010bde18d406c838d01fa00ec2a9827081fb00141c184ed1d06279c1b58d09091a10543be40f3849a093c333861301e6001426a940f220a1f942ac914f257e11449d0800281e70934127861306d6001412b83f50bea4242078c635000901b62f7909080bf13cc885405980b2017a035c0050826180c2df878300e6504a02fc4130c060b2c2fa878300e601b202cc0590cee163c002836d00be163c2ca91551f223484313405f841e35f401d8553011607b413881d50cd20b9c033826b0e4242ac13186a480b311a4209858f192e0014159836321f613e403785d100190146079800480870c54484403d811e04840514003831600f402884ed0086000c30292af06da01642b58c6f006e07ba02cc003008601440878605255e001495f90e1007a072c02c81b50eba076c3a7857903420284126823f06d638a201ec0510f26000c0218e1f03ea016400284d5031619a40da94d7049a017c788803c80a300ec0c5800500a218dc126405180760164021818b0ab6000c0da805f12ea00f605081a0800701ac0fa80050002010c028818b007a00ec2ad80d9049a138c049838b0c0e01640da81950a42579c0d086770a3207e4186835b25e606dc0c9820303fa000a01ec04300a2062c03581f501260e2c0028607000201640ca84ed0d4239fc7ed93a707fe148480b824d007a06841b280fd024a3bb427e8d04807b19dc71c803c80a301440d0800100b206d41c7810f2442017a028c059000206d4087805100be082c175876b0fca454c316405180a200ec087830d0396001400080d9049a19dc99b8587022256dc02f4051821e072c000855300a101ae000805908d6043c03581cb00a2154401d84ed1d4e057c0958165257a363447080f10ada00141b28403251503c6000846b021e01ac0e580510aa200ec0b28d8d24f6130c186932502e619dc09140e7a57a00ea035c55500a3566402f404380d6072c02881f5030201640da82e9021e196c02190b880d701440fa818100b206d4174806b075e1dbc3608005085e017a035c05103ea01640da838f03420c341c69325007615441c2837902a2043c257818b0f6a1eea028c059036a065403581cb01ce274c078838d071e06841c2805100ba1c440d880010d36104c72940f181ce060402c81b52aee134407880010826442447090f902b103c602c81b503020ba41d7876b2b1a043a073c10f030201640da82e90316039c0d0838f060a05d2073c18b00d6072c002805101ce0174000803b0ad615d4209855b221243e4078406b800a)))) (q (q (ReplayFast.packedGroup 6 0x180206ac0d5018201c4082810102230e141be837b03a64c0a082c0710036032c8d285730c0a0e1413b802f020a069414b81b8820b0304080c15d24f9032e8d285730c0a0e1486a8e1f018200d4038822f011a55f415882af1f020dcc02683671bee50749f882290f22032a06ac0c1017649f2060c0710036000c1c280fd01aa24942ac8107024215ccabe81a5010e030413a804306fa0dec0bb86530c9a0a7c16a814b08a209bc9b2824c81ff07cc175816281df18141c282b1011a0aa413b90c713d606e456a40eb836a40fa06ac0fd070a026c00e803b00f6193c1fc860502ee3e44a9e85bc818b0e1407e865306fa0de416885c50242188c7d3409b81fa057a04bd0c901260e2c30380fd034e4b0c2b990d7007613eca2e40959f4602160429223049a0004013809504a6223a04ac001049a031438b814c810b00040428095049a009c18f8072812b01c40c3800d04fa196412683ab020902161268613004e00041268589023a4b5404287c50fca223c0a680752ab90216000812708ae031201fc03f010a009c8dd80fd001a07b40ea880f021500fe042803f001a07b40ea810b012e018a01fc38103ce03f401f81a4810b000c013809523764bfc0a8826d0136021406a816f001a03ac0a6813b13020624aa786c10e0503ae10c8047164103560b7800d018a099ca52408581aa086c062814d05ce021206ac16f001a3ae204dd2ff04da0e040138f3f000204742c59215008e115c4c040958702026c79f83630129026e0b780d5027603540dd80d502de03ac1b1817f2616026a075d4af02de0d8c04dc22b024a026c6c940d5804e03540b7800d2a3d035632d808f044e05e410c83d6813b547c0bc807f044d020610d8227039a080202ac071001a1564013865b00aa56448fa407999363bb40bd8ee6807f0e240f386b106c600fa03ac04b043500d62628164804f020401a828500ea04240138079020205a40068669021e3f8c08d8cf702fe12bc27181330f52145a040c6b100ea00d42c18109004e01e4142810129c202740eb808109a200340848fe319ee03bc0bf83ff026606c462582f0806b0a14084802700f2078c01a850701de15dc06a809d0096528206ac109006a141432785070aee035479f919723d2096a06ac2850212009c03c92230102003400082d7021d025608e85f704663e6a01ac07503c60a14084802700f204040b480950a0215dc01a813302fe061467b94a1009602749718493092200047488002813b03ac10d4035850a3bbc69c9047025e04ac0c08311006a40e42e885f4812b002c27b8133209501d6084802700ea078c2b685010c96193c0088e6080eb1ac40848285012a009c03c81010cd201d42ac809d01aa01cc0eb80eb8222077a06ac00d01aa196c088826323e9035610d813b0096372a04ec109050a009c03c80750d6202540f7809d0a0a4b8c2fb8034813b151427b81af0a8612846e481de812b15a42b881ee80eb042401380751fc615b47304075804e042403c80750d62472c014801509e248142b6803f070e025404e80db25c6065201fc3dd0d42036c150803e80f3079c1c481a319ee3f8a013c109004e078c0e280790ada13341f440798d62042401383c7038a0354305828503ce01e206ac00b01aa141203cc1010cd20034099807923e903560c284c7267a536a013c6b1004e160c084828503de0d8c06a80ff09ee10c464585f70bea03ac97186771e6a45fc2f58337261903fe3588583050a0424282864b0ca6002c8cf80ff05f604ce2ad810081ff097407f8ca90266336a07fc109031604fc35d407980f2019c61e40d5804e0a141b180ff22ea0d141a0810919ee05fc3588583050a07bc28e80d501de02a405e94e1273a476c956800d020250b40ee810e81ab05fc27b80330caa03ac0638067027e053c2ad8f74818f35ec6b58cc4804f1ac4084828503de0eac2b480c7239633dca5781d10052008c015834501de494c09a813f01aa009c6b040d58bee4fac2fa4027827e0d040848d71198a0cf468380d5095605c40d68027247504d66e380eb1eda3d9c0c08cdc81d716ac2fb40c78d6204240f78569018e141432586531de607a407586bb0106001466940eb827e04cc64f80051941031e08492550d6207bc2b481e91916031c14286b1105a4312063c2850212322c35881ef0202012c06381f5026a334c0b3824d0bee13dc2ca92e3083208ec07541f59922060475640c7850a04240808c8b0d6207bc09f8133018e3284627816700ea012412681f50b2a03aa0fac2850bed03ae7d580ea83df16142c08c8d032d071614281e7020205a40e241cb8c1e000a0e2c3c7039626040e241cb850a079c35881cb0005075e1428003016e012c0058fa30a0a00041ff8ece8397044432d860f02120404334800d095e47d43cc85590ab6002c282818507fe114499e81df009612020e2c1e7050a01cc087821b0276026c0258de70aee378a0cac28501020f4c1c680011f9a04040068ff10016575c0ca41b5a08e14dc79441b182c6049c062924103d904e6005850081a7034c3648f15027235e20d0c28506a500d601a8d3b034241340bd84312075068669d81b1058500d682481a12076063c82680350ad249540eb40359a7600d40d890e11ea640ec2bb8181209106868709255034234ec01ac0351ea606c627e813f1cc9) (q (ReplayFast.packedGroup 6 0x1e40a88161005e01b413681470be901b6001806d04d101e601e801d00b600d41079333007216f4037844d0372106471983852a320de440889c509fa1e0433b834b067e09341b5826100f204f4061406f810e4f1403781bb130206fc05f866b2c0501be00e803d006a083c02d8039278a16e4043821901ae17d201cc651028100d69e28043010e0e1403780350aa207cc10d8a0b044e0c3401c88270402028e564800280df00f4209806f018a032c1b380a2819700f402d80fb1912104c2de838521ae25540fd888503fe21a2062c38506ca3c0405190d71c2501be01e805b01f6322420985bd0ca60c349718c6f06ca01bc0514035808600d432d80c1843608ac04cc0b7000500e617487730e7e026201ac087070a1a6439f803502123ae40df8e8f21420e34a6180be806b4f5c021880d0f7e1eb401e801d00b60e14060951902a2000c01c80348183005420c8caf0a0e16f42bc93f680f701ec0a540bf83760e3c0df409b815207840ae93a8812f025c2c0403d807a023400e8608813357b4850403da78a00f204bc2e324f9024e005817f029613fc09094da811b1a6c00e805c810f007404081830486021c1c683af0ede1b04023862c810f007404082f90486060c043817906be0e3c7fa4087810e19dc1c2808106ce30aa043c01d070a02040c18243024e09349ab866f071a05e4186837906ee05740b09359102d0206040905f0a3a0074358805d0446000c17d8179007e0b640ab40818006007417d817909a202041c682068103134400e86b100ba088c00193c503ce0e141ec82db01c64ea4023815101fa18bc3f287af229e00e2021c0fd0086016e9e2801a808700741c280430c9e194432493528087010c1c286a1003a016c04d814b0ae6194c0d2837906fa43f430080db053e00742e2838d0ab24f1400e80c5047e090c1328d2b1f1d016e02193c5070a1a8400e805b0076581c2b981a52afa01941be81111c6602ac091809880cb0e1465a9111024636dc703405b808600741c2865301e60df487e946108c609e45b391111b0a00040d293db0b79010e09080e6807b0074007402b8366225a00ec003003a01c401e8373071a03f40ae802b0002010cb0d939f18d6016c22a860f12e24544b18405b844e07cc307806502c5010e021801d01fa01c4015800100b602dc06f81f280b7007407e804309c600f41d2802b0002162c0388373071a05740a8801b0cb20e143ca805b0c0e024c9cf84a305b6084cada81d880b701c4307866901fe5342021c02b000200f41c6801d01fa039406f8200807b007407e815d02a201c400d803d09c6000c02d830d291a09b4021806d0401016e038801d01fa00f427180030c1e00ac00080f709d213ac322863d045a0e3c03280f11c4e09240398191044a2aaa01ec071003a03f40a8801b005600041c2805b06ee1c443298303061a31ac04080030cb2162c37987b1104242cc01e4081812614640db93a680b701c400e80fd02ba054400d802b000209b4001858b0086562c3ee87d30f6a208c8598ac90401010e13b82750c0e024c28c8e43036e129a01ec60f03e63cf4113401d80e200ac0008659070a007401e837b27ca0de413683030006162cac587d90fa6208c63586f309c603dca9d822c807b00f402185190ae64b0a021c03d00b601c400d80430ca643cc13b8d22808700f402d802b00e2006c04b804280b7074c038801b070a023491e957d2a7a03040f2856d0ae2259498c84c902b1010e038803d0006074c2ac838d003a00ac000838524fa02fc7f58111133a09b411f95a0807b0e3400e8071003600ac0008385008627640438097000600f4089808101e22674126403d808601c400d838513b200ac043809700b60e3400e803d01960c3419a8feb0102059422a819f09fa05f2065c00121e62594136899d047e3f52060c30d06de586c153403d808601c400d838513b200ac043807300b60e3400e8001034e54bc2808579255e0a9414e82a106fa496c186833505aa02046e685510079025e08a8216810f0e143038093258607e486b81a721fe0454898405b871a0e1405480bd03c20e9c0e78f4125860074038802b0002137c1b2857f010213f4089928a8087194c038801b070a43cc13b852f011a348a00ec17f00e2006c1c2801d034a016c0f2804280b70e141bd837904ea194c6c2812100750076038801b070a0234043801d0242025c083805a812f01c400d808d003a021c021401d803a00ec0798176808701c404b81210c020e3400180fd070a0df4329864d0ca20c340a5803b08a2130c0888ccf27860b542f5824c806b183c8c682008057030403880031c3e0e14015860f00e6181401a855108aa196c90187f7101a444c3da87bf0bf64304320864304da42cc18d8151041e0dec8d88fb2806b07cc07f92670142089a015c02b018201cc0018e1f049a08fc1b58043006a18142fa8cb88087172c2a88968806b08040b3855b211d00ae06080711c3e00d401580bf0992032c021801b0c0a0e147d980d11f21032e01584cd099202f405680bf234a15cc2b58559018201c40018e1f04da032c0a8816101aa0bfc3078e09040203fc77180a102610356001824d047e164470485fd22a2054a065c07100360e140d28297052603ba015d1a50ae601c400d838501960354014802b02c2010c73181a5010e) (ReplayFast.packedGroup 6 0x1d6342800080e719d400040718ce60002037c01505fd01b600a81ea80d717b40004067802a0be2032c01514a9018e346800080c31a4c000405f802a0d7202ec0011d12113c02e8e7502f6321202ec0011d12017402086890d1a49542be405d80023a242278e7102ea321202dc01500c1016634f84a680af002c037813880ab1274632404180020104294805a808300040208f4f1a6a470c72f81430a524112020cd35028a04fc97790451cbe13f407a80ed2396438467b80eb02fd00fe00a810d000100be29480008057000429486ad0ab2156c2be901b0325009e00a8ea1038e49f200ec18f096d0016002802720dd001600e8d55000a3582013d085031635c200ec0830302419200ac2850001003e00780151a8205d482c401582e6062c6a1400fa0ae34fc0bd9054801b0004347867300a1000e1c180010d5a0a14294800309fe056400590b71c5e0022001c0010d5a24940018001220e1ab41428529216e047c09c80091d421d8cad193c924f9002600086ad2912538404b400380021ab4294864b216e21aa000c003000200aa001c001001200540f98183001e104c0df865b01ee007400687b90fde203488987d30d8242ac051800b01220c6400181092b16183ca5d8320803b00040048015008207ca00ac003001200040c1801502da03dc23580b7005d005600081bf0aaa4be439d8056801300540258055001a007400780270016005403a865b0fde1b041118241044e002401f4015803a003c02a800d004e002c00a82230436196c0ee82411b423a3c855822700121a8c0a9401580ba0074007802700160154006801500fe016409d405d80aa00340ea810b0cb6072c6d04015801e009c0058055001a00540a680598cb609040bc80090dce093200ac2e9003a009c005805510a6003400080151886310479a91ce80ab009c00e802f80160004017838501ce03f404d89d9012604842b6814b27521cac03280ab0221011e03b807a804f007401380470aa20804001860f04b1011e00e80c1003a009c32d87ef0d82072ca99402782ae053411184e30cb6156c02a401d8002003c30184130082003400e814d25f21b0412182f90c661344067401d804e1b04007801d041e163c01fc24d24be000a013c76f008200343f7865b0216076c687401d85d2003c39d86c1051e428c03e84d104b5003e000800e802b076cace400187020074358802700e242dc7d180150bee000404894b106c602c2000c00b069232f409b8000804f00fc00ec059003a01cc038865b00060034334855b2a55007602c801d029a196c334855b0102003402391f4803b1ac400e82fb00ba019a00ec01d0392018c087800d004e017a031c00d00c6009c10d81df044e021c04e899280cf1ac40f3836325a202d4862878723ee4a0c93e858280c7026402c405f901e021a02cc059003a0724115822d060a08ac3588027223a00342a8805d04010166115865b004e0e1c0388003001a022c9fa92f9223a207c3e9807880ab430c00140539a6e40ac0c59036803b025404285f500a63c3c1b5823f1f5a0074586913d0b75007612685f5003a42440b3822b0432055a029c24d0bea021489d843300a6007402c816700aa08aa02cc0671ac1015689d8433010a17d4029801d004e083c02a805e803b09342fa8613033a007402c405f849a055c111861302ce012c02cd0910ef6421202ac2e706421d44393806704d5014e07d806a801f00ac0074041811a00ba00ec04b02c50056462827d010201041c18f950002007433b839b25fe46ec97380150fd60334036805510860ac200ac39b003a19dc97383832376231413e808100823e5400080a125fe014ca8180152446085a029c3830382014c02ac2951a15014e35883d88083084497f401d918a0252000c02b00820e7c1c1812906f6000c05e91df04da02a404f86510c9a194c8dd801d001a052c01d845100a635940004053a83a2cfc92a8da6808300ac1c1804105e60e7413a92ff00b20aa2020c02b1f46018c00180010b16488c039804125fe0e6c136812d0242002c0c28451253a1f643e093b10b4a044c02f404180c6010401586b1276e01640058053029606141b98121054e361c1b1889080a700ac9db80270d620eac00e845100aa43cc153810318763e4c2c183bf06ae014a02ac02b1f46000c000802700e609b41b9929d00761f646cc805480a7014c726404180563e8c04286b1276e39ac14a812125fe4d1406c8583008212f425d85f71eae0612031c02b1f46021491186530c9a194418680631cd60b24090818523c2130c2f54063861a1934329802b1f4602149db922327b201641b8803502964784137405986c652aa01ac035029500ae04780010006018c186860f0b16196400e800d070609f403987ef101a1e243dc907526b61f4c855876b222609b402c948d0c7e19a41c6831b01ee08c43559565076207c425982ef0055023e039801d0cb600341c1800300c61e24406830d0142207c3df93410499018e039801d001a196c3dc9113101a1efc3c4881f00c60e0c001807926f9018e0068063048205b2043d51f011d01e632183030c7e0162037d43f09fd01b60e0950280b73bac822813d1a69010e0b58d30807b54a422b88568073103471c8712806b549c01d402f803a016c021803d006a083c0dc9333007216f42dc841900de))) (q (ReplayFast.packedGroup 6 0xc3400c801d0a0e06a41f785af093a3f5a003c07700064f5c00c8001000e56c42834007870a00ec000802124c20e3403b93d7048a007c0098019022e005401584ff004a13449f386df000d000e01d830d003a006c3e580030002030c03680910386492a001c01b003201dc0fb80030076006403b809d0132025c01b800b005a052a001c72f00361f2c009803b061a007400c8077017606ac1d3835904aa08dc05b802700de1fd427d8d23000a00940078031008a538467a82b9000611ac06080d302d237ec63386170d79006e00c801b0046070467b819680470064283801b0a0213c403b80d1002600ec05e8199074e0c3400c801d00ee0d64102809d0652538200dc0190a0213c4095802e8027006401180a5015e006c0958013005f01b40cb40298032007403b80ab015202b4051927d001613fc00a8029023203749eb80fd0e5500262788077097e49f40e991cb001202bc21289d304a207f4935807e805b002c00c870d09fe011c03983ed091638e405c8056805700040648015000900a603b802f0b0900960128028804f0d0c0144021818a00a200fc5f90051007603a80288033018c0144015809a006400a8413003e066c20884fb000200d401080510ae200cc00e4021805201e4a31401f8052000404d876300a201d408f4019831a3f3a00ac001002a006427d800101c2122c2b88021003e052a00cc4fb0002512c435818d029600642b8801f8be200761ba80c702f600b200cc001002b17c40284001805201c4067806300d60054000801d0692013c00f8109023e05241068aa3001a017c1818337010a33f400c804b016a4474515401f8052033c0358001003a32f41a480630a02010c902401d8052033c031801509fe05642778029002a033c03c806324a615f2000c029002a033c03c80631e6600ec0008049228e007400f818d022a045c01380e902b1009e01480790d42018c7998071092213ec6a7814b007243ac057927d0129007e01480cf00f200743508063002a01c404a802701b200dc00584910295007601480cf00c601e400080492386005401d806b228e08cc033869f033601644da80910f9613ec13d834300320a0c50e8e9114410056014805f0052033c03180151e6643342b88079003a141c8e1801f21924ce401280c102d200ac3809089031641c200fc029019e018c00e8507238613fc32980151e664334070857100e2030c02d8359004a000c2ec80c102d200ac3808e310316422200ec029019e0054070807900e2126424b84150082007435091c30686066c061929f0589005601480cf00c603842b88079265a1d8c1b494e10166017c04c936f262e02141a18691003e141c00a93548093141c2808415003e015497440438092007a020c01f012500561c5806b0126141c277801511b2007a01fc3270c52034a01dc05f00510016014815900c60012016d07f211a14dc7974029805e00b40148571013e52bc1e640298052019c029803b007e01040b38007800e287c1748064808300a4060403f80863ffa01dc029005a019c029851b007603047fc403b805a014c28d9039206e01dc030864b013e142c2ad8ee7261600ea016c053007d00a6029807d005a01042f8807700c2192c0148c6f016100a6029802d0082146c014807700fa17c48d28e0d0b6656c41c182b080a701c403b8060805300a4029404382f6346201fc02d008100f603b8580805b00f4016913d008640da01ec03d00d205ac697403da056020c69b402d831e060469b4029805234c40ba9024805305cc0bd8d2e804b01ec04080870195005e0168025002e00a4719805d015200f406693230d36023a01ec05d015201dc04b803c8053022401f85f1011a005c01280291d4a02b4054808b001649f4051c0770771023e04b80fc811301740548029025603e2043c18b017d00fe01f8251002e00b40128e39015200a4043812b1c15021e01f8251005a02b40128029002e166c04380ad22f502060b981751a3d01ee68e900702f6402a01fc03f005201c402e80a9026201ec02f806080f701e41e6403f815a00b401f90ed0b39017607080ad015202540f2805c803b13ec00f4019803200747bd405da4fa00f63e581388033294c25b817b1a010036017804100ba0034053805f00ee02dc051807b012a07dc04780d907fe013427d8d4f01ae0c341f785dd06b2052432a801924c2226c2c380811caa216c01e8876810313ec2ac8091004e000413d814b050611440448a20801b010403b80c9001a023c0ac80a30be20134ad885ab0102066c16240a780ee010403880b700f602540fb808f00be036427d925501ae0c342ee8359029249842868001014d03660ac84ff0992194cac140d78b6608e206ac6030be1029e06083ad1f1100060538000802b091c0004007802a001a068c01502b5033e0d08000819b0b3400040cb850e0002062c1bd0001030e00a82aa8183005471040bf85ba000205bc2bb000102d60aa800081630054238401f8002005400f40a3802a3b6a050c0151939027e6e28000813b0054969409b802a3a82010c0150041026600a9124812b2c6c0004093968e0002048c01524c9023ea4480008037005400d408d802a133a045d3bb0001021e7258000810b404c000408192de000203fd3b5000101f687b800080f71a3c00040798d12000203bc6ad0001) (q (ReplayFast.packedGroup 2 0x193c0088196800f00ec1868019003a03242e89583000213c405e812b032e0064064803b061a1744278801d2b0602f409580a10002467c6c88109007e0032001c03b003201dc00193d7000e003c08a8117002a001427f800b001200f200ac01300760c3400e84fb0b5e1c4c06a8148801f0e1403b93d70076) (ReplayFast.packedGroup 1 0xcf003201dc01d8013000e000c00b800900020384002802b240a106403f4009800e000c0148019000e000c054801d0a02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38812 : (runProg 6 (evenMask 217) (s38812,get4 s38812 0) p38812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h54 h56 h63 h64 h68 h76 h84 h90 h93 h100 h106 h107 h110 h112 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s38812 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R (R Z7695 u28 28) u52 52),(R u1 Z3 1)⟩,⟨(R u65 Z845 65),Z5034,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1715,(R Z5728 u117 117),Z1715,Z1715⟩,⟨(R (R Z2744 u54 54) u61 61),Z7049,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z268,(R Z4183 u84 84),Z7823,Z268⟩,⟨Z1079,(R Z5167 u84 84),Z1079,Z1079⟩,⟨(R Z1945 u54 54),(R Z6741 u68 68),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7160,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4451,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5315 u90 90) u100 100),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6813 u68 68),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3454,(R Z7270 u52 52),Z3454,Z3454⟩⟩,⟨⟨Z670,(R Z4908 u84 84),Z670,Z670⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5476 u107 107),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u112 (R Z2503 u110 110) 112),Z6886,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3649,Z7508,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3883,(R Z7732 u52 52),(R u65 Z27 65)⟩,⟨Z882,(R (R Z5069 u84 84) u117 117),Z882,Z882⟩,⟨Z1768,(R Z5809 u107 107),Z1768,Z1768⟩,⟨(R (R Z2874 u117 117) u120 120),Z7068,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4235,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1118,(R Z5203 u90 90),Z1118,Z1118⟩,⟨(R Z1972 u110 110),(R Z6757 u68 68),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7188,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4493 u100 100),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5354 u90 90) u100 100) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u12 Z2251 12),(R Z6833 u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3508,Z7337,Z3508,Z3508⟩⟩,⟨⟨(R Z700 u110 110),Z4932,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1584,(R Z5596 u100 100),Z1584,Z1584⟩,⟨Z2570,Z6923,Z2570,Z2570⟩,⟨Z3696,Z7542,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4075 u100 100),(R Z7755 u28 28),(R u1 Z43 1)⟩,⟨Z924,(R Z5094 u84 84),Z924,Z924⟩,⟨Z1825,Z6057,Z1825,Z1825⟩,⟨(R u57 Z2945 57),Z7091,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4295 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),Z5242,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2013 71),(R Z6775 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3335,Z7208,Z3335,Z3335⟩⟩,⟨⟨(R u12 Z559 12),Z4547,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1375,(R (R Z5388 u90 90) u107 107),Z1375,Z1375⟩,⟨(R Z2321 u61 61),(R Z6849 u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3545,(R Z7421 u52 52),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z733 71),(R Z4957 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1640,(R Z5639 u117 117),Z1640,Z1640⟩,⟨Z2613,Z6986,Z2613,Z2613⟩,⟨Z3763,(R Z7591 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4141 u84 84) u100 100),Z7799,(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,(R (R Z5132 u84 84) u100 100),Z976,Z976⟩,⟨Z1919,(R Z6724 u68 68),Z1919,Z1919⟩,⟨(R u57 Z3020 57),(R Z7133 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4351,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u56 Z1189 56),(R Z5277 u107 107),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2083,(R Z6794 u68 68),Z2083,Z2083⟩,⟨Z3385,Z7244,Z3385,Z3385⟩⟩,⟨⟨(R u93 Z631 93),Z4643,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5439 u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2423 u48 48),(R (R Z6867 u52 52) u68 68),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3610,Z7469,Z3610,Z3610⟩⟩,⟨⟨(R u112 Z788 112),(R Z4997 u100 100),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R u1 Z1663 1),(R Z5681 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,Z7027,Z2660,Z2660⟩,⟨Z3823,Z7639,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,Z7707,(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R Z5047 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1735,Z5741,Z1735,Z1735⟩,⟨(R (R Z2821 u117 117) u120 120),Z7054,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z288,(R Z4192 u90 90),Z7827,Z288⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5179 u84 84) u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1950 u54 54),(R Z6745 u68 68),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z3115,(R Z7165 u52 52),Z3115,Z3115⟩⟩,⟨⟨Z440,(R Z4469 u100 100),Z440,Z440⟩,⟨(R u57 Z1245 57),(R Z5321 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2194,(R Z6818 u68 68),Z2194,Z2194⟩,⟨Z3469,(R Z7276 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R Z677 u30 30),(R Z4913 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u126 Z1542 126),(R Z5484 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2509 57),Z6901,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3661,Z7517,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3903 u84 84),(R Z7743 u28 28),(R u65 Z31 65)⟩,⟨Z887,(R (R (R Z5076 u84 84) u90 90) u100 100),Z887,Z887⟩,⟨Z1779,Z5826,Z1779,Z1779⟩,⟨(R u56 Z2888 56),Z7073,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z320 71),Z4247,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1124,(R Z5210 u100 100),Z1124,Z1124⟩,⟨(R u7 Z1981 7),(R Z6761 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7193,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4498 u100 100) u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1358,(R (R (R Z5359 u90 90) u100 100) u117 117),Z1358,Z1358⟩,⟨(R u112 (R u106 Z2280 106) 112),(R (R Z6837 u52 52) u68 68),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3515,(R Z7357 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R Z704 u110 110),(R Z4939 u90 90),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1604 u127 127),Z5603,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6937,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3722,Z7557,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4097,(R (R Z7761 u28 28) u52 52),(R u65 Z68 65)⟩,⟨Z940,(R Z5100 u84 84),Z940,Z940⟩,⟨Z1833,Z6529,Z1833,Z1833⟩,⟨(R u121 Z2955 121),Z7102,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4300 u90 90) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R (R Z5249 u100 100) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),(R Z6780 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3351,(R Z7213 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4598 u107 107),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1384,(R Z5395 u90 90),Z1384,Z1384⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6855 u68 68),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3559,(R Z7445 u28 28),Z3559,Z3559⟩⟩,⟨⟨(R u71 Z742 71),Z4964,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1646,(R Z5648 u117 117),Z1646,Z1646⟩,⟨Z2633,(R Z6995 u28 28),Z2633,Z2633⟩,⟨Z3780,(R (R Z7595 u28 28) u52 52),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z164,(R Z4145 u84 84),Z7804,Z164⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5139 u84 84) u107 107),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1923 u117 117),(R Z6728 u68 68),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7138,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4422 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u56 Z1197 56),(R Z5283 u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u57 Z2100 57),(R Z6798 u68 68),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3415,(R Z7251 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u93 Z641 93),Z4686,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1475 93),(R Z5446 u100 100),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u112 Z2485 112),(R Z6871 u68 68),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3614,Z7473,Z3614,Z3614⟩⟩,⟨⟨(R u112 Z804 112),Z5006,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u1 Z1675 1),(R (R Z5694 u100 100) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2664,Z7037,Z2664,Z2664⟩,⟨Z3829,(R (R Z7650 u28 28) u52 52),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,Z7714,(R u65 Z19 65)⟩,⟨Z866,(R Z5058 u84 84),Z866,Z866⟩,⟨(R u106 Z1746 106),(R Z5790 u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u56 Z2828 56),(R Z7058 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z292,(R Z4206 u100 100),(R Z7832 u52 52),Z292⟩,⟨Z1103,(R (R Z5188 u84 84) u117 117),Z1103,Z1103⟩,⟨Z1956,(R Z6749 u68 68),Z1956,Z1956⟩,⟨(R Z3119 u122 122),(R Z7170 u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4479 u100 100) u107 107),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u121 Z1277 121),(R (R Z5340 u90 90) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,(R Z6824 u68 68),Z2207,Z2207⟩,⟨Z3475,Z7287,Z3475,Z3475⟩⟩,⟨⟨Z681,(R Z4919 u84 84),Z681,Z681⟩,⟨(R u63 Z1562 63),Z5501,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u57 Z2518 57),Z6906,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3670,(R Z7523 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z35,(R Z4049 u84 84),(R Z7747 u28 28),Z35⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5082 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5855,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z7078,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4266 u90 90) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1128,Z5216,Z1128,Z1128⟩,⟨(R u7 Z1990 7),(R Z6765 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u112 Z3306 112) 126),Z7198,(R u126 (R u112 Z3306 112) 126),(R u126 (R u112 Z3306 112) 126)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4518 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1364 u28 28),(R Z5367 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2299,(R (R Z6841 u28 28) u68 68),Z2299,Z2299⟩,⟨Z3522,(R Z7393 u52 52),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z713 7),(R Z4944 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5619 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2599,Z6943,Z2599,Z2599⟩,⟨Z3737,(R Z7578 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4115,(R (R Z7766 u28 28) u52 52),(R Z87 u68 68)⟩,⟨Z958,(R Z5119 u84 84),Z958,Z958⟩,⟨Z1871,(R Z6715 u68 68),Z1871,Z1871⟩,⟨(R u121 Z2962 121),(R Z7118 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4317,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),(R (R Z5254 u100 100) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,(R Z6785 u68 68),Z2030,Z2030⟩,⟨Z3372,Z7220,Z3372,Z3372⟩⟩,⟨⟨Z599,(R (R Z4607 u107 107) u117 117),Z599,Z599⟩,⟨Z1389,(R (R Z5408 u90 90) u117 117),Z1389,Z1389⟩,⟨(R u62 Z2356 62),(R Z6859 u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3568,(R Z7449 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z749 71),Z4983,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1652,(R Z5658 u100 100),Z1652,Z1652⟩,⟨Z2642,Z7003,Z2642,Z2642⟩,⟨Z3787,Z7609,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4156 u84 84) u107 107),Z7812,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R (R Z5144 u84 84) u117 117),Z1046,Z1046⟩,⟨Z1928,(R Z6733 u68 68),Z1928,Z1928⟩,⟨(R u57 Z3034 57),Z7147,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4426,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1203,Z5290,Z1203,Z1203⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6803 u68 68),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3434,(R (R Z7255 u28 28) u52 52),Z3434,Z3434⟩⟩,⟨⟨Z653,Z4703,Z653,Z653⟩,⟨(R u93 Z1485 93),(R Z5452 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u112 Z2489 112),(R (R Z6876 u52 52) u68 68),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3618,(R Z7484 u52 52),Z3618,Z3618⟩⟩,⟨⟨(R u1 Z817 1),(R Z5021 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),(R (R Z5703 u100 100) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7041,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3835,Z7669,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,Z7723,(R u65 Z23 65)⟩,⟨Z875,(R (R Z5064 u84 84) u107 107),Z875,Z875⟩,⟨(R u106 Z1758 106),(R Z5802 u107 107),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7063,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z296,Z4211,(R Z7844 u52 52),Z296⟩,⟨Z1109,(R Z5197 u90 90),Z1109,Z1109⟩,⟨Z1963,(R Z6753 u68 68),Z1963,Z1963⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),Z7180,(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4489 u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5346 u90 90),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2213,(R (R Z6829 u28 28) u68 68),Z2213,Z2213⟩,⟨Z3498,Z7298,Z3498,Z3498⟩⟩,⟨⟨Z689,Z4926,Z689,Z689⟩,⟨(R Z1574 u29 29),(R Z5590 u100 100),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2542 121),Z6912,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3677,(R Z7528 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4059 u90 90),(R Z7751 u28 28),(R u1 Z39 1)⟩,⟨(R Z915 u90 90),(R Z5089 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1819,(R Z6001 u68 68),Z1819,Z1819⟩,⟨(R u57 Z2936 57),Z7084,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4271 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),Z5236,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),(R Z6771 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3323,Z7202,Z3323,Z3323⟩⟩,⟨⟨(R u12 Z551 12),Z4529,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1370,(R (R Z5382 u90 90) u107 107),Z1370,Z1370⟩,⟨(R Z2316 u61 61),(R (R Z6845 u28 28) u68 68),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3530,(R Z7409 u52 52),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z720 7),(R Z4950 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1633,Z5626,Z1633,Z1633⟩,⟨(R Z2608 u122 122),(R Z6961 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3749,Z7587,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4127 u84 84) u90 90),Z7778,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z968 u84 84),(R Z5125 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1893,(R Z6719 u68 68),Z1893,Z1893⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7128 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4323 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),Z5262,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2052 u48 48),(R Z6789 u68 68),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3378,Z7234,Z3378,Z3378⟩⟩,⟨⟨(R Z625 u29 29),Z4627,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1393,Z5432,Z1393,Z1393⟩,⟨Z2401,(R Z6863 u68 68),Z2401,Z2401⟩,⟨Z3575,Z7463,Z3575,Z3575⟩⟩,⟨⟨(R u12 Z764 12),(R Z4991 u100 100),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1656,(R (R Z5674 u100 100) u107 107),Z1656,Z1656⟩,⟨Z2646,Z7018,Z2646,Z2646⟩,⟨Z3805,Z7623,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4171 u84 84),Z7818,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1060 93),(R (R Z5160 u84 84) u107 107),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1935,(R Z6737 u68 68),Z1935,Z1935⟩,⟨(R (R Z3069 u107 107) u127 127),Z7155,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4437,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5303 u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u106 Z2166 106),(R (R Z6808 u28 28) u68 68),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3446,Z7265,Z3446,Z3446⟩⟩,⟨⟨Z661,(R Z4716 u117 117),Z661,Z661⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5460 u117 117),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u112 Z2499 112),(R Z6880 u68 68),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3641,Z7494,Z3641,Z3641⟩⟩,⟨⟨(R u1 Z828 1),(R Z5027 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1703 65),(R (R Z5721 u107 107) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2735,Z7045,Z2735,Z2735⟩,⟨Z3854,(R Z7690 u28 28),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3862,(R Z7696 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),Z5042,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1724,Z5730,Z1724,Z1724⟩,⟨(R u126 Z2815 126),Z7050,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z269,(R Z4184 u84 84),Z7824,Z269⟩,⟨Z1082,(R (R Z5168 u84 84) u117 117),Z1082,Z1082⟩,⟨(R Z1947 u54 54),(R Z6742 u68 68),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7161 u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4455 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,(R Z5316 u90 90),Z1235,Z1235⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6814 u68 68),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3455,Z7273,Z3455,Z3455⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4909 u84 84) u100 100),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5477 u107 107) u117 117),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u112 (R Z2504 u110 110) 112),Z6892,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3651,(R Z7512 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3884,(R (R Z7739 u28 28) u52 52),(R u65 Z28 65)⟩,⟨Z883,(R Z5071 u84 84),Z883,Z883⟩,⟨Z1770,(R (R Z5812 u107 107) u117 117),Z1770,Z1770⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7069,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4239 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1119,(R (R Z5204 u90 90) u117 117),Z1119,Z1119⟩,⟨(R Z1974 u110 110),(R Z6758 u68 68),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u63 Z3231 63),Z7189,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4494 u100 100),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1341,(R (R Z5355 u90 90) u100 100),Z1341,Z1341⟩,⟨(R u12 Z2252 12),(R Z6834 u68 68),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3509,Z7339,Z3509,Z3509⟩⟩,⟨⟨(R Z701 u110 110),(R Z4933 u117 117),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1585,(R Z5599 u107 107),Z1585,Z1585⟩,⟨(R (R Z2581 u52 52) u54 54),Z6926,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3716,Z7547,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4077,(R (R Z7757 u28 28) u52 52),(R u1 Z45 1)⟩,⟨Z926,(R Z5096 u84 84),Z926,Z926⟩,⟨Z1827,Z6081,Z1827,Z1827⟩,⟨(R u57 Z2946 57),Z7096,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z334,(R (R Z4297 u90 90) u117 117),Z334,Z334⟩,⟨(R u7 Z1148 7),(R Z5243 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),(R Z6776 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3337,Z7210,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z561 12),Z4548,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1376,(R Z5391 u90 90),Z1376,Z1376⟩,⟨Z2332,(R Z6852 u68 68),Z2332,Z2332⟩,⟨Z3546,Z7436,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z736 71),Z4958,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1641,Z5641,Z1641,Z1641⟩,⟨Z2626,Z6988,Z2626,Z2626⟩,⟨Z3775,(R Z7592 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4142 u84 84) u100 100),Z7800,(R u12 Z156 12)⟩,⟨Z982,(R (R Z5133 u84 84) u100 100),Z982,Z982⟩,⟨(R Z1920 u117 117),(R Z6725 u68 68),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3021 57),(R Z7134 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4362,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u56 Z1191 56),(R Z5279 u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u57 Z2095 57),(R Z6795 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3386,Z7247,Z3386,Z3386⟩⟩,⟨⟨Z632,Z4644,Z632,Z632⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5441,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u112 Z2429 112),(R Z6868 u68 68),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3611,Z7470,Z3611,Z3611⟩⟩,⟨⟨(R u112 Z794 112),(R (R Z4998 u100 100) u117 117),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u1 Z1666 1),(R Z5682 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2661,Z7030,Z2661,Z2661⟩,⟨Z3826,(R Z7645 u28 28),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,Z7708,(R u1 Z16 1)⟩,⟨(R u65 Z856 65),Z5049,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1737 u42 42),(R Z5743 u117 117),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2825,Z7055,Z2825,Z2825⟩⟩,⟨⟨Z289,Z4196,(R Z7828 u52 52),Z289⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5181 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1951,(R (R Z6746 u52 52) u68 68),Z1951,Z1951⟩,⟨Z3116,Z7167,Z3116,Z3116⟩⟩,⟨⟨(R u12 Z443 12),(R Z4472 u100 100),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R Z1256 u29 29),(R Z5322 u90 90),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨Z2196,(R (R Z6819 u28 28) u68 68),Z2196,Z2196⟩,⟨Z3470,Z7279,Z3470,Z3470⟩⟩,⟨⟨(R Z678 u30 30),(R Z4915 u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u126 Z1546 126),Z5486,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2512 57),Z6902,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3663,Z7518,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3923,(R Z7744 u28 28),(R u65 Z32 65)⟩,⟨Z889,(R (R Z5077 u84 84) u90 90),Z889,Z889⟩,⟨Z1787,(R Z5828 u117 117),Z1787,Z1787⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7074,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4255 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1125,Z5211,Z1125,Z1125⟩,⟨(R u7 Z1984 7),(R (R Z6762 u52 52) u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7194,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4499 u100 100) u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1360,(R (R Z5361 u90 90) u100 100),Z1360,Z1360⟩,⟨Z2295,(R Z6838 u68 68),Z2295,Z2295⟩,⟨Z3517,(R Z7358 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z705,(R (R Z4940 u90 90) u100 100),Z705,Z705⟩,⟨Z1606,(R Z5604 u117 117),Z1606,Z1606⟩,⟨Z2589,Z6939,Z2589,Z2589⟩,⟨Z3725,Z7561,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4107 u117 117),(R Z7763 u28 28),(R u65 Z69 65)⟩,⟨Z941,(R (R Z5115 u84 84) u100 100),Z941,Z941⟩,⟨Z1836,(R Z6557 u28 28),Z1836,Z1836⟩,⟨(R u121 Z2956 121),Z7103,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4305 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),(R Z5250 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),(R Z6782 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3352,Z7216,Z3352,Z3352⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4599 u107 107),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1385,(R Z5403 u90 90),Z1385,Z1385⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6856 u68 68),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3563,(R Z7446 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z745 71),(R Z4979 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1649,(R (R Z5654 u100 100) u107 107),Z1649,Z1649⟩,⟨(R Z2634 u52 52),(R Z6996 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3783,(R Z7596 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z194,(R Z4147 u84 84),Z7808,Z194⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5140 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1924,(R (R Z6729 u52 52) u68 68),Z1924,Z1924⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7141,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4423 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u56 Z1200 56),Z5286,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u57 Z2102 57),(R Z6799 u68 68),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3425,(R Z7252 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u93 Z644 93),Z4687,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1476 93),(R Z5448 u100 100),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u112 Z2486 112),(R (R Z6872 u52 52) u68 68),(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3615,Z7479,Z3615,Z3615⟩⟩,⟨⟨(R Z805 u76 76),Z5007,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1689 65),(R Z5696 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,Z7038,Z2665,Z2665⟩,⟨Z3830,Z7660,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,Z7715,(R u65 Z20 65)⟩,⟨Z869,(R Z5060 u84 84),Z869,Z869⟩,⟨(R u106 Z1755 106),(R Z5791 u107 107),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7059,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z293,(R Z4208 u100 100),Z7834,Z293⟩,⟨Z1105,(R Z5193 u90 90),Z1105,Z1105⟩,⟨Z1957,(R Z6750 u68 68),Z1957,Z1957⟩,⟨(R Z3120 u122 122),Z7173,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z465 u42 42),(R (R Z4480 u100 100) u107 107),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5341 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2209,(R Z6825 u68 68),Z2209,Z2209⟩,⟨Z3489,(R Z7288 u52 52),Z3489,Z3489⟩⟩,⟨⟨Z683,(R Z4921 u90 90),Z683,Z683⟩,⟨(R u63 Z1563 63),(R Z5504 u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u57 Z2524 57),(R Z6907 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3671,(R Z7525 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4051 u84 84),(R Z7748 u28 28),(R u1 Z36 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5083 u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5858 u117 117),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z7079,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4267 u90 90) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,(R Z5218 u117 117),Z1129,Z1129⟩,⟨(R u7 Z1992 7),(R Z6767 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3318,Z7199,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z547 12),(R Z4519 u107 107),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1365 u28 28),(R Z5368 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2300,(R (R Z6842 u28 28) u68 68),Z2300,Z2300⟩,⟨Z3524,(R Z7401 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z714 7),(R Z4946 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5620 u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2602,(R Z6949 u28 28),Z2602,Z2602⟩,⟨Z3738,Z7581,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z88,(R Z4122 u84 84),(R (R Z7768 u28 28) u52 52),Z88⟩,⟨(R Z964 u84 84),(R Z5121 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1876,(R Z6716 u68 68),Z1876,Z1876⟩,⟨(R u121 Z2963 121),Z7121,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4319,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R Z5256 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2036 56),(R Z6786 u68 68),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3373,Z7222,Z3373,Z3373⟩⟩,⟨⟨(R Z620 u29 29),(R Z4613 u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1390,(R Z5410 u90 90),Z1390,Z1390⟩,⟨(R u62 Z2358 62),(R Z6860 u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3569,(R (R Z7451 u28 28) u52 52),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z751 71),Z4985,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1653,(R (R Z5659 u100 100) u117 117),Z1653,Z1653⟩,⟨Z2643,Z7009,Z2643,Z2643⟩,⟨Z3789,Z7613,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4159 u84 84),(R Z7813 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1049 u29 29),(R Z5146 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1929,(R Z6734 u68 68),Z1929,Z1929⟩,⟨(R u121 Z3046 121),Z7152,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4427,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1210,Z5298,Z1210,Z1210⟩,⟨(R u121 Z2126 121),(R (R Z6804 u52 52) u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3437,Z7258,Z3437,Z3437⟩⟩,⟨⟨Z654,Z4704,Z654,Z654⟩,⟨(R u93 Z1487 93),(R Z5455 u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u112 Z2490 112),(R Z6877 u68 68),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3619,Z7485,Z3619,Z3619⟩⟩,⟨⟨(R u1 Z823 1),(R Z5023 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),(R Z5717 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2716 u84 84) u100 100),Z7042,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3837,(R Z7671 u52 52),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,Z7727,(R u65 Z24 65)⟩,⟨Z877,(R Z5065 u84 84),Z877,Z877⟩,⟨(R Z1761 u100 100),(R (R Z5803 u107 107) u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u63 Z2836 63),Z7064,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z297,(R Z4218 u107 107),(R Z7846 u52 52),Z297⟩,⟨Z1110,(R (R Z5199 u90 90) u107 107),Z1110,Z1110⟩,⟨Z1966,(R (R Z6754 u28 28) u68 68),Z1966,Z1966⟩,⟨(R u126 Z3201 126),Z7181,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z493,(R Z4490 u100 100),Z493,Z493⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5348 u90 90) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2214,(R Z6830 u68 68),Z2214,Z2214⟩,⟨Z3500,(R Z7310 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z690,(R Z4928 u107 107),Z690,Z690⟩,⟨(R u93 Z1580 93),(R Z5592 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u121 Z2547 121),Z6913,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3689,(R (R Z7529 u28 28) u52 52),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4071,(R (R Z7752 u28 28) u52 52),(R u1 Z40 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5090 u84 84) u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1820,(R Z6013 u68 68),Z1820,Z1820⟩,⟨(R u57 Z2939 57),(R Z7085 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4278 u90 90) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R Z5238 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),(R Z6772 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3326,Z7203,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z553 12),Z4535,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1372,(R (R Z5384 u90 90) u107 107),Z1372,Z1372⟩,⟨(R Z2318 u61 61),(R (R (R Z6846 u28 28) u52 52) u68 68),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3531,(R Z7413 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z722 7),Z4953,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1634,Z5627,Z1634,Z1634⟩,⟨(R Z2610 u122 122),Z6976,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3754,(R Z7588 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4128 u84 84) u90 90),(R Z7780 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,(R (R Z5127 u84 84) u100 100),Z969,Z969⟩,⟨Z1894,(R Z6720 u68 68),Z1894,Z1894⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7129 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4324 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,Z5263,Z1182,Z1182⟩,⟨(R u112 Z2058 112),(R Z6790 u68 68),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3380,Z7240,Z3380,Z3380⟩⟩,⟨⟨Z626,Z4631,Z626,Z626⟩,⟨Z1427,Z5435,Z1427,Z1427⟩,⟨(R u63 Z2413 63),(R Z6864 u68 68),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3579,Z7464,Z3579,Z3579⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z4993 u100 100) u107 107),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1657,(R (R Z5675 u100 100) u107 107),Z1657,Z1657⟩,⟨Z2647,Z7022,Z2647,Z2647⟩,⟨Z3806,Z7627,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4175 u84 84) u117 117),Z7819,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1072 u117 117),(R (R (R Z5161 u84 84) u107 107) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1937,(R (R Z6738 u28 28) u68 68),Z1937,Z1937⟩,⟨Z3071,(R Z7156 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z422 65),Z4440,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5305,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u106 Z2171 106),(R Z6809 u68 68),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3449,Z7267,Z3449,Z3449⟩⟩,⟨⟨Z663,(R Z4904 u84 84),Z663,Z663⟩,⟨(R (R u93 Z1497 93) u125 125),Z5462,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u112 Z2500 112),(R (R Z6881 u52 52) u68 68),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3642,Z7497,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z830 1),Z5030,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1704 65),(R Z5723 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7046,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3858,(R Z7691 u28 28),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3863,Z7698,(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z5043 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1728,Z5738,Z1728,Z1728⟩,⟨(R u126 Z2816 126),(R Z7051 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z270,(R Z4189 u90 90),(R Z7825 u52 52),Z270⟩,⟨Z1088,(R Z5170 u84 84),Z1088,Z1088⟩,⟨(R Z1948 u54 54),(R Z6743 u68 68),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z3106,Z7163,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z431 65),Z4462,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),(R (R Z5318 u90 90) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6815 u68 68),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3456,Z7274,Z3456,Z3456⟩⟩,⟨⟨(R Z675 u30 30),(R Z4910 u84 84),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5479 u107 107),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u112 (R Z2506 u110 110) 112),Z6894,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3656,Z7514,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3885,(R Z7741 u28 28),(R u65 Z29 65)⟩,⟨Z884,(R (R Z5073 u84 84) u90 90),Z884,Z884⟩,⟨Z1771,Z5823,Z1771,Z1771⟩,⟨(R (R Z2876 u120 120) u127 127),Z7071,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4240 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1121,(R Z5206 u90 90),Z1121,Z1121⟩,⟨(R Z1975 u110 110),(R Z6759 u68 68),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7191,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4495 u100 100),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1353,(R (R Z5357 u90 90) u100 100),Z1353,Z1353⟩,⟨(R u12 Z2262 12),(R Z6835 u68 68),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3510,(R Z7343 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R Z702 u110 110),Z4935,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u93 Z1590 93),Z5600,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6931,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3718,Z7548,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4079,(R Z7759 u28 28),(R u65 Z66 65)⟩,⟨Z932,(R Z5097 u84 84),Z932,Z932⟩,⟨Z1829,Z6149,Z1829,Z1829⟩,⟨(R u57 Z2947 57),(R Z7097 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4298 u90 90) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),Z5245,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),(R (R Z6777 u52 52) u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3339,Z7211,Z3339,Z3339⟩⟩,⟨⟨(R u12 Z564 12),(R Z4590 u107 107),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1377,(R Z5392 u90 90),Z1377,Z1377⟩,⟨Z2334,(R Z6853 u68 68),Z2334,Z2334⟩,⟨Z3547,Z7440,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z739 71),Z4960,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1643,(R Z5643 u117 117),Z1643,Z1643⟩,⟨Z2629,(R Z6993 u28 28),Z2629,Z2629⟩,⟨Z3776,(R Z7593 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4143 u84 84) u100 100),(R Z7801 u52 52),(R u12 Z159 12)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5134 u84 84) u100 100) u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1921 u117 117),(R Z6726 u68 68),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z3022 57),(R (R Z7135 u28 28) u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z386 u68 68),Z4363,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1193,(R Z5280 u107 107),Z1193,Z1193⟩,⟨(R u57 Z2097 57),(R (R Z6796 u28 28) u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3388,(R Z7249 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u93 Z635 93),Z4675,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5443 u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u112 Z2431 112),(R Z6869 u68 68),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3612,Z7471,Z3612,Z3612⟩⟩,⟨⟨(R u112 Z799 112),(R Z5000 u100 100),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u1 Z1672 1),(R (R Z5683 u100 100) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2662,Z7031,Z2662,Z2662⟩,⟨Z3827,(R Z7646 u28 28),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3873,Z7709,(R u1 Z17 1)⟩,⟨Z859,(R Z5052 u117 117),Z859,Z859⟩,⟨(R u106 Z1743 106),Z5745,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u56 Z2826 56),Z7056,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z290,Z4203,(R Z7830 u52 52),Z290⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5183 u84 84) u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1953,(R Z6747 u68 68),Z1953,Z1953⟩,⟨Z3117,(R Z7168 u52 52),Z3117,Z3117⟩⟩,⟨⟨Z446,(R (R Z4477 u100 100) u107 107),Z446,Z446⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5323 u90 90) u117 117),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2198,(R Z6821 u68 68),Z2198,Z2198⟩,⟨Z3471,Z7283,Z3471,Z3471⟩⟩,⟨⟨Z679,(R Z4916 u84 84),Z679,Z679⟩,⟨Z1553,(R Z5495 u117 117),Z1553,Z1553⟩,⟨(R u57 Z2515 57),Z6903,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3665,(R Z7520 u52 52),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3939 u107 107),(R Z7745 u28 28),(R u65 Z33 65)⟩,⟨Z897,(R (R (R Z5079 u84 84) u90 90) u107 107),Z897,Z897⟩,⟨Z1788,Z5830,Z1788,Z1788⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7075,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4263 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1126,(R Z5213 u107 107),Z1126,Z1126⟩,⟨(R u7 Z1986 7),(R Z6763 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u112 Z3302 112) 126),Z7195,(R u126 (R u112 Z3302 112) 126),(R u126 (R u112 Z3302 112) 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4506 u100 100),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1361,(R (R Z5364 u90 90) u107 107),Z1361,Z1361⟩,⟨Z2296,(R (R Z6839 u28 28) u68 68),Z2296,Z2296⟩,⟨Z3519,(R (R Z7360 u28 28) u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z707 7),(R Z4941 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,Z5606,Z1614,Z1614⟩,⟨Z2592,Z6940,Z2592,Z2592⟩,⟨Z3733,(R Z7566 u52 52),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4113,(R (R Z7764 u28 28) u52 52),(R u65 Z70 65)⟩,⟨Z943,(R Z5116 u84 84),Z943,Z943⟩,⟨(R Z1839 u52 52),(R Z6713 u68 68),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2957 121),(R Z7108 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4306 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),(R Z5252 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),(R (R Z6783 u28 28) u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3353,(R Z7217 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4603 u107 107),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1386,(R (R Z5404 u90 90) u117 117),Z1386,Z1386⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6857 u68 68),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3564,(R Z7447 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z746 71),Z4980,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1650,(R Z5655 u100 100),Z1650,Z1650⟩,⟨(R Z2635 u52 52),(R Z6997 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3784,Z7605,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4148 u84 84),Z7809,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z5142 u84 84),Z1023,Z1023⟩,⟨Z1925,(R Z6731 u68 68),Z1925,Z1925⟩,⟨(R u57 Z3032 57),(R Z7143 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4424 u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u56 Z1201 56),Z5287,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6801 u68 68),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3432,(R Z7253 u28 28),Z3432,Z3432⟩⟩,⟨⟨Z647,Z4688,Z647,Z647⟩,⟨(R u93 Z1481 93),(R Z5449 u100 100),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u112 Z2487 112),(R Z6874 u68 68),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3616,(R Z7481 u52 52),Z3616,Z3616⟩⟩,⟨⟨Z811,(R Z5008 u117 117),Z811,Z811⟩,⟨(R u65 Z1692 65),(R (R Z5698 u100 100) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2694,Z7039,Z2694,Z2694⟩,⟨Z3832,Z7663,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R Z7716 u52 52),(R u65 Z21 65)⟩,⟨Z871,(R (R Z5061 u84 84) u100 100),Z871,Z871⟩,⟨(R u106 Z1756 106),(R (R Z5792 u107 107) u117 117),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u56 Z2832 56),Z7061,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z294,Z4209,(R Z7838 u52 52),Z294⟩,⟨Z1106,(R Z5195 u90 90),Z1106,Z1106⟩,⟨Z1960,(R Z6751 u68 68),Z1960,Z1960⟩,⟨(R Z3121 u122 122),Z7176,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4482 u100 100),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5343 u90 90) u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2210,(R Z6826 u68 68),Z2210,Z2210⟩,⟨Z3491,Z7289,Z3491,Z3491⟩⟩,⟨⟨Z684,Z4924,Z684,Z684⟩,⟨(R u63 Z1571 63),(R Z5587 u100 100),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u121 Z2535 121),Z6909,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3674,(R Z7526 u28 28),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4052 u84 84),(R Z7749 u28 28),(R u1 Z37 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5084 u84 84) u90 90) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5864 u117 117),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u57 Z2933 57),(R Z7080 u52 52),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4268 u90 90) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),Z5220,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),(R Z6768 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3319,(R Z7200 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u12 Z548 12),Z4521,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1368,(R (R Z5369 u90 90) u117 117),Z1368,Z1368⟩,⟨Z2306,(R (R Z6843 u28 28) u68 68),Z2306,Z2306⟩,⟨Z3527,Z7407,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z716 7),(R Z4947 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5621 u107 107) u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2605,Z6953,Z2605,Z2605⟩,⟨Z3739,Z7584,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4123 u84 84),Z7769,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z966 u84 84),(R Z5122 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1879,(R Z6717 u68 68),Z1879,Z1879⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7123,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4321 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),(R Z5259 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2042 56),(R Z6787 u68 68),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3375,Z7223,Z3375,Z3375⟩⟩,⟨⟨Z621,(R Z4614 u107 107),Z621,Z621⟩,⟨Z1391,(R (R Z5413 u90 90) u117 117),Z1391,Z1391⟩,⟨(R u62 Z2368 62),(R (R Z6861 u52 52) u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3570,(R Z7459 u52 52),Z3570,Z3570⟩⟩,⟨⟨Z758,Z4986,Z758,Z758⟩,⟨Z1654,(R Z5661 u100 100),Z1654,Z1654⟩,⟨Z2644,Z7012,Z2644,Z2644⟩,⟨Z3801,Z7614,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4167 u84 84),Z7814,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1051 93),(R (R Z5157 u84 84) u107 107),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1931,(R Z6735 u68 68),Z1931,Z1931⟩,⟨(R u121 Z3048 121),Z7153,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4434 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1222,(R Z5299 u117 117),Z1222,Z1222⟩,⟨(R u121 Z2128 121),(R Z6806 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3443,Z7261,Z3443,Z3443⟩⟩,⟨⟨Z656,(R Z4714 u117 117),Z656,Z656⟩,⟨(R u93 Z1490 93),Z5456,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u112 Z2497 112),(R Z6878 u68 68),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3620,(R Z7486 u52 52),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z825 1),(R Z5024 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1700 65),(R Z5719 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z7043 u28 28),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3839,(R Z7688 u28 28),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,Z7729,(R u65 Z25 65)⟩,⟨Z878,(R Z5067 u84 84),Z878,Z878⟩,⟨Z1765,(R Z5805 u107 107),Z1765,Z1765⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7065,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z298,Z4223,(R Z7848 u52 52),Z298⟩,⟨Z1112,(R Z5200 u90 90),Z1112,Z1112⟩,⟨Z1969,(R Z6755 u68 68),Z1969,Z1969⟩,⟨(R u126 Z3203 126),Z7184,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4491 u100 100),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5350 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2242,(R Z6831 u68 68),Z2242,Z2242⟩,⟨Z3501,Z7316,Z3501,Z3501⟩⟩,⟨⟨Z692,Z4929,Z692,Z692⟩,⟨(R u93 Z1581 93),(R Z5593 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u121 Z2548 121),Z6920,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3690,(R Z7530 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4073 u100 100),(R Z7753 u28 28),(R u1 Z41 1)⟩,⟨Z917,(R Z5091 u84 84),Z917,Z917⟩,⟨Z1822,(R Z6017 u68 68),Z1822,Z1822⟩,⟨(R u57 Z2940 57),Z7088,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4283 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),Z5239,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),(R Z6773 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3328,Z7204,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z555 12),(R Z4539 u117 117),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1373,(R (R Z5385 u90 90) u107 107),Z1373,Z1373⟩,⟨(R Z2319 u61 61),(R (R Z6847 u28 28) u68 68),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3533,Z7416,Z3533,Z3533⟩⟩,⟨⟨(R u7 Z723 7),(R Z4954 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1637,(R Z5628 u117 117),Z1637,Z1637⟩,⟨(R Z2611 u122 122),Z6978,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3756,(R Z7589 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4138 u84 84),(R Z7789 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨Z971,(R (R (R Z5129 u84 84) u100 100) u107 107),Z971,Z971⟩,⟨Z1899,(R (R Z6721 u28 28) u68 68),Z1899,Z1899⟩,⟨Z3018,(R Z7130 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z364 71),Z4326,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1183,(R Z5264 u117 117),Z1183,Z1183⟩,⟨(R u112 Z2071 112),(R (R Z6791 u52 52) u68 68),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3382,Z7241,Z3382,Z3382⟩⟩,⟨⟨(R u93 Z628 93),(R Z4635 u117 117),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5437,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u63 Z2418 63),(R Z6865 u68 68),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3606,Z7465,Z3606,Z3606⟩⟩,⟨⟨(R u12 Z775 12),(R Z4994 u100 100),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1658,(R (R (R Z5676 u100 100) u107 107) u117 117),Z1658,Z1658⟩,⟨Z2648,Z7024,Z2648,Z2648⟩,⟨Z3808,(R Z7628 u52 52),Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z247,(R Z4181 u84 84),Z7820,Z247⟩,⟨Z1076,(R (R Z5163 u84 84) u107 107),Z1076,Z1076⟩,⟨Z1939,(R Z6739 u68 68),Z1939,Z1939⟩,⟨(R (R Z3092 u52 52) u64 64),Z7158,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4445,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1232 u120 120),(R Z5308 u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u106 Z2177 106),(R Z6810 u68 68),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3451,Z7268,Z3451,Z3451⟩⟩,⟨⟨Z665,(R (R Z4905 u84 84) u90 90),Z665,Z665⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5473 u107 107),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u112 (R Z2501 u110 110) 112),(R (R Z6883 u52 52) u68 68),(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨Z3644,(R Z7499 u52 52),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z840 65),Z5031,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,Z5726,Z1706,Z1706⟩,⟨(R (R Z2741 u54 54) u61 61),Z7047,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3859,(R Z7692 u28 28),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3864,Z7705,(R u1 Z10 1)⟩,⟨(R u65 Z851 65),Z5045,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1734 u42 42),(R Z5739 u117 117),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u126 Z2818 126),Z7052,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z287,(R Z4191 u90 90),Z7826,Z287⟩,⟨(R Z1097 u30 30),(R Z5178 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1949 u54 54),(R Z6744 u68 68),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨Z3114,Z7164,Z3114,Z3114⟩⟩,⟨⟨Z436,Z4463,Z436,Z436⟩,⟨(R u57 Z1244 57),(R Z5319 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R Z6816 u52 52) u68 68),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3458,Z7275,Z3458,Z3458⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4912 u84 84) u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u126 Z1541 126),Z5482,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2507,Z6896,Z2507,Z2507⟩,⟨Z3658,Z7515,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3886,(R Z7742 u28 28),(R u65 Z30 65)⟩,⟨Z885,(R (R Z5075 u84 84) u90 90),Z885,Z885⟩,⟨Z1773,(R Z5824 u117 117),Z1773,Z1773⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7072 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4246,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1123,Z5209,Z1123,Z1123⟩,⟨(R Z1976 u110 110),(R Z6760 u68 68),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7192 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z519,(R (R Z4497 u100 100) u117 117),Z519,Z519⟩,⟨Z1355,(R (R Z5358 u90 90) u100 100),Z1355,Z1355⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z6836 u68 68),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3512,(R Z7354 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R Z703 u110 110),(R Z4937 u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u93 Z1591 93),Z5602,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2585 u54 54),(R Z6936 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3719,(R Z7550 u52 52),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4086 u107 107),(R Z7760 u28 28),(R u65 Z67 65)⟩,⟨Z938,(R (R Z5098 u84 84) u117 117),Z938,Z938⟩,⟨Z1831,(R Z6493 u28 28),Z1831,Z1831⟩,⟨(R (R u57 Z2948 57) u61 61),Z7100,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4299 u90 90) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R Z5247 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),(R Z6779 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3341,Z7212,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z568 12),(R Z4591 u107 107),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1379,(R (R Z5393 u90 90) u117 117),Z1379,Z1379⟩,⟨Z2336,(R (R Z6854 u52 52) u68 68),Z2336,Z2336⟩,⟨Z3548,(R Z7442 u52 52),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z740 71),(R Z4962 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1644,Z5645,Z1644,Z1644⟩,⟨Z2632,(R Z6994 u28 28),Z2632,Z2632⟩,⟨Z3778,(R Z7594 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4144 u84 84) u100 100),Z7802,(R u12 Z161 12)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5136 u84 84) u100 100),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1922 u117 117),(R Z6727 u68 68),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7136 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z387,(R Z4421 u100 100),Z387,Z387⟩,⟨(R u56 Z1195 56),(R (R Z5281 u107 107) u117 117),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u57 Z2099 57),(R Z6797 u68 68),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3390,(R Z7250 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u93 Z637 93),(R Z4679 u117 117),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5445 u100 100) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6870 u68 68),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3613,(R Z7472 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R u112 Z800 112),(R Z5003 u107 107),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u1 Z1674 1),(R Z5685 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2663,Z7033,Z2663,Z2663⟩,⟨Z3828,(R Z7648 u28 28),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,Z7713,(R u1 Z18 1)⟩,⟨Z864,(R (R Z5057 u84 84) u90 90),Z864,Z864⟩,⟨Z1744,(R Z5748 u117 117),Z1744,Z1744⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7057,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z291,(R Z4205 u100 100),Z7831,Z291⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5185 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1954,(R Z6748 u68 68),Z1954,Z1954⟩,⟨(R Z3118 u122 122),Z7169,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u12 Z451 12),(R (R Z4478 u100 100) u107 107),(R u12 Z451 12),(R u12 Z451 12)⟩,⟨(R u121 Z1276 121),(R Z5325 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2204,(R Z6822 u68 68),Z2204,Z2204⟩,⟨Z3472,(R Z7285 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z680,(R (R Z4917 u84 84) u117 117),Z680,Z680⟩,⟨(R u63 Z1560 63),Z5497,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2516 57),Z6905,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3666,Z7521,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3967,(R (R Z7746 u28 28) u52 52),(R u65 Z34 65)⟩,⟨Z909,(R (R Z5080 u84 84) u90 90),Z909,Z909⟩,⟨Z1791,(R Z5833 u117 117),Z1791,Z1791⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z7077,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4265 u90 90) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1127,Z5214,Z1127,Z1127⟩,⟨(R u7 Z1987 7),(R Z6764 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3303 126),Z7197,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4508 u100 100),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1363 u28 28),(R Z5365 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2297,(R (R Z6840 u28 28) u68 68),Z2297,Z2297⟩,⟨Z3521,(R Z7381 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4943 u90 90) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5617 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2598,Z6942,Z2598,Z2598⟩,⟨Z3735,(R Z7568 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4114,(R Z7765 u28 28),(R u65 Z71 65)⟩,⟨Z956,(R (R Z5118 u84 84) u107 107),Z956,Z956⟩,⟨(R Z1844 u52 52),(R Z6714 u68 68),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2961 121),Z7114,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4307 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R Z5253 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2024,(R Z6784 u68 68),Z2024,Z2024⟩,⟨Z3359,Z7219,Z3359,Z3359⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4604 u107 107),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1388,(R Z5406 u90 90),Z1388,Z1388⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6858 u68 68),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3566,(R Z7448 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z748 71),(R Z4982 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1651,(R Z5657 u100 100),Z1651,Z1651⟩,⟨(R Z2638 u52 52),(R (R Z6999 u28 28) u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3786,Z7608,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4154 u84 84) u107 107),(R Z7810 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1044 u29 29),(R Z5143 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1926,(R Z6732 u68 68),Z1926,Z1926⟩,⟨(R u57 Z3033 57),Z7145,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4425,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u56 Z1202 56),(R Z5288 u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6802 u68 68),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3433,(R Z7254 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z652,(R Z4695 u117 117),Z652,Z652⟩,⟨(R u93 Z1484 93),(R (R Z5450 u100 100) u117 117),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u112 Z2488 112),(R Z6875 u68 68),(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3617,Z7483,Z3617,Z3617⟩⟩,⟨⟨(R u1 Z814 1),Z5010,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R Z5700 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2713 u100 100) u120 120),Z7040,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3833,Z7668,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,Z7717,(R u65 Z22 65)⟩,⟨Z873,(R Z5062 u84 84),Z873,Z873⟩,⟨Z1757,(R Z5794 u107 107),Z1757,Z1757⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7062,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨Z295,Z4210,Z7843,Z295⟩,⟨Z1108,(R (R Z5196 u90 90) u100 100),Z1108,Z1108⟩,⟨Z1962,(R Z6752 u68 68),Z1962,Z1962⟩,⟨(R Z3123 u122 122),(R Z7178 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4483 u100 100),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1296,(R Z5344 u90 90),Z1296,Z1296⟩,⟨Z2212,(R (R Z6827 u52 52) u68 68),Z2212,Z2212⟩,⟨Z3495,(R Z7297 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z686,(R Z4925 u100 100),Z686,Z686⟩,⟨(R u63 Z1572 63),(R (R Z5589 u100 100) u107 107),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u121 Z2541 121),Z6910,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3675,(R Z7527 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4055,(R Z7750 u28 28),(R u1 Z38 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5086 u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1817 u107 107),(R Z5957 u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2935 57),Z7082,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4270 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R Z5235 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),(R (R Z6769 u28 28) u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3321,Z7201,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z550 12),Z4523,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1369,(R Z5371 u90 90),Z1369,Z1369⟩,⟨Z2310,(R (R Z6844 u28 28) u68 68),Z2310,Z2310⟩,⟨Z3528,Z7408,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4948 u90 90) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5623 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2607 u122 122),Z6955,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3742,(R Z7586 u52 52),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4124 u84 84),Z7772,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z967 u84 84),(R (R Z5123 u84 84) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1888,(R Z6718 u68 68),Z1888,Z1888⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7124,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4322 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),Z5260,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2049 56),(R Z6788 u68 68),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3376,Z7227,Z3376,Z3376⟩⟩,⟨⟨(R Z623 u29 29),(R Z4615 u107 107),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1392,(R Z5431 u100 100),Z1392,Z1392⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z6862 u68 68),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3572,Z7461,Z3572,Z3572⟩⟩,⟨⟨(R u12 Z759 12),Z4989,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1655,(R (R Z5672 u100 100) u107 107),Z1655,Z1655⟩,⟨Z2645,Z7017,Z2645,Z2645⟩,⟨Z3803,(R Z7616 u52 52),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4168 u84 84),(R Z7817 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1054 93),(R (R Z5159 u84 84) u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1933,(R Z6736 u68 68),Z1933,Z1933⟩,⟨(R u121 Z3059 121),Z7154,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4435 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1229 u84 84),Z5301,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u106 Z2164 106),(R Z6807 u68 68),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3445,Z7262,Z3445,Z3445⟩⟩,⟨⟨Z657,(R Z4715 u117 117),Z657,Z657⟩,⟨(R (R u93 Z1495 93) u125 125),Z5458,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u112 Z2498 112),(R (R Z6879 u52 52) u68 68),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3635,(R Z7491 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5025 u107 107) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1701 65),(R Z5720 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z7044,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3841,(R Z7689 u28 28),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,Z7731,(R u65 Z26 65)⟩,⟨Z879,(R Z5068 u84 84),Z879,Z879⟩,⟨Z1767,(R (R Z5807 u107 107) u117 117),Z1767,Z1767⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7066 u52 52),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4231,(R Z7849 u52 52),(R u7 Z304 7)⟩,⟨Z1115,(R Z5202 u90 90),Z1115,Z1115⟩,⟨(R Z1971 u110 110),(R Z6756 u68 68),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z3208 126),Z7185,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4492 u100 100),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R Z1312 u28 28),(R (R Z5352 u90 90) u100 100),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2250,(R Z6832 u68 68),Z2250,Z2250⟩,⟨Z3505,(R Z7322 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z695,Z4931,Z695,Z695⟩,⟨(R u93 Z1582 93),(R (R Z5594 u100 100) u117 117),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2560,(R Z6922 u28 28),Z2560,Z2560⟩,⟨Z3691,Z7539,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4074 u100 100),(R Z7754 u28 28),(R u1 Z42 1)⟩,⟨Z921,(R (R Z5093 u84 84) u107 107),Z921,Z921⟩,⟨Z1823,(R (R Z6021 u52 52) u68 68),Z1823,Z1823⟩,⟨(R u57 Z2941 57),Z7090,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4291 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z5241,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2012 71),(R Z6774 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3333,(R Z7205 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u12 Z557 12),Z4546,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1374,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1374,Z1374⟩,⟨(R Z2320 u61 61),(R Z6848 u68 68),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3534,Z7419,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z725 7),Z4955,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1638,Z5630,Z1638,Z1638⟩,⟨(R Z2612 u122 122),(R Z6982 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3757,(R Z7590 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4139 u84 84),Z7798,(R u71 (R u65 Z126 65) 71)⟩,⟨Z973,(R (R Z5130 u84 84) u100 100),Z973,Z973⟩,⟨Z1902,(R Z6723 u68 68),Z1902,Z1902⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7132 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4334 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u56 Z1186 56),Z5266,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6792 u68 68),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3384,Z7243,Z3384,Z3384⟩⟩,⟨⟨Z629,Z4642,Z629,Z629⟩,⟨(R (R Z1442 u84 84) u90 90),Z5438,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u63 Z2420 63),(R Z6866 u68 68),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3609,(R Z7466 u52 52),Z3609,Z3609⟩⟩,⟨⟨(R Z782 u48 48),(R Z4996 u100 100),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1659,(R (R Z5678 u100 100) u107 107),Z1659,Z1659⟩,⟨Z2649,Z7026,Z2649,Z2649⟩,⟨Z3809,(R Z7633 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z267,(R Z4182 u84 84),(R Z7821 u52 52),Z267⟩,⟨Z1077,(R Z5166 u84 84),Z1077,Z1077⟩,⟨Z1942,(R Z6740 u68 68),Z1942,Z1942⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7159,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4447,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5314 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6811 u68 68),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3452,Z7269,Z3452,Z3452⟩⟩,⟨⟨Z667,(R Z4906 u84 84),Z667,Z667⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5475 u107 107),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u112 (R Z2502 u110 110) 112),Z6884,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3645,(R Z7502 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z843 65),(R Z5032 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,Z5727,Z1712,Z1712⟩,⟨(R (R Z2743 u54 54) u61 61),Z7048,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3860,(R Z7693 u28 28),Z3860,Z3860⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38812 ok38812)
