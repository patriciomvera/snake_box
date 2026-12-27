import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s44089 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008889888475185176) (lf 57349) (lf 57349)) (node (lf 12953313437) (lf 8043735265026314502172) (lf 12953313437) (lf 12953313437)) (node (lf 532528) (lf 8486529214475047567450) (lf 532528) (lf 532528)) (node (lf 15504007363) (lf 138004682096744) (lf 15504007363) (lf 15504007363))) (node (node (lf 614411) (lf 981890277923356683) (lf 614411) (lf 614411)) (node (lf 125906229436549) (lf 981879283881033772) (lf 125906229436549) (lf 125906229436549)) (node (lf 99739700883462732043010058) (lf 1103475376589717516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192058063) (lf 101164465651724) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10403094675) (lf 126450951569419) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 9150620987438333214772) (lf 3288719403) (lf 3288719403)) (node (lf 1728659) (lf 1103492969715548186) (lf 1728659) (lf 1728659)) (node (lf 2105595) (lf 765702103586127908) (lf 2105595) (lf 2105595))) (node (node (lf 101715094446217) (lf 8486421091800106762264) (lf 101715094446217) (lf 101715094446217)) (node (lf 3557179412) (lf 1008911876761583680) (lf 3557179412) (lf 3557179412)) (node (lf 51683154018330) (lf 134701986218032) (lf 51683154018330) (lf 51683154018330)) (node (lf 3277083) (lf 111063023091786) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597573) (lf 981870486713761803) (lf 1597573) (lf 1597573)) (node (lf 1008911880251736208) (lf 1026906484061798428) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 15235326147) (lf 9150621011627589025888) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820014244) (lf 972878683709308936) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 112711552966797) (lf 1117004865827602443) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416491657) (lf 7084387492795500675124) (lf 12416491657) (lf 12416491657)) (node (lf 43985633099844) (lf 1103472078591655956) (lf 43985633099844) (lf 43985633099844)) (node (lf 132507192107185) (lf 828752501322055700) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 29138736029701) (lf 7822122132363240767512) (lf 29138736029701) (lf 29138736029701)) (node (lf 16040452267) (lf 8265096210403906191418) (lf 16040452267) (lf 16040452267)) (node (lf 9003002017000365523092) (lf 1130514568150859812) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249018081) (lf 828755801064947750) (lf 17249018081) (lf 17249018081))) (node (node (lf 102815008792731) (lf 8486511163792654336024) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526453) (lf 8486457149184428113996) (lf 12953526453) (lf 12953526453)) (node (lf 14832853205) (lf 16845832272) (lf 14832853205) (lf 14832853205)) (node (lf 3178801) (lf 1071967769371164742) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483200005) (lf 94565113888779) (lf 2483200005) (lf 2483200005)) (node (lf 12013838499) (lf 810742498040643628) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289283) (lf 1103463281693196296) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720846502) (lf 8781316788803793485836) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1187975) (lf 1117009263874179083) (lf 1187975) (lf 1187975)) (node (lf 102816082665643) (lf 7822338320538517733428) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465223) (lf 1103503964429336596) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 855785094202769428) (lf 2007219) (lf 2007219))) (node (node (lf 99516339626117) (lf 8855211858086892765208) (lf 99516339626117) (lf 99516339626117)) (node (lf 106114751783085) (lf 1026922976736215098) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769369) (lf 137999849930790) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178761) (lf 7969786166841337839658) (lf 3178761) (lf 3178761))) (node (node (lf 1946370068) (lf 7822194192156302082076) (lf 1946370068) (lf 1946370068)) (node (lf 32438948806682) (lf 9150611993433217990732) (lf 32438948806682) (lf 32438948806682)) (node (lf 12913153249393756454942) (lf 138001863196740) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162443))) (node (node (node (lf 319495) (lf 1080962874132037643) (lf 319495) (lf 319495)) (node (lf 10773348927598900822020) (lf 8265060173910305767468) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1468229558381068294) (lf 1103492968507588616) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 16175177933) (lf 828755799320117260) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957257) (lf 1035951066443415563) (lf 5435957257) (lf 5435957257)) (node (lf 26391299260428) (lf 8412697181293080428596) (lf 26391299260428) (lf 26391299260428)) (node (lf 12396644407632502292496) (lf 1130514567211335702) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712130791) (lf 6494019610548032061466) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253401) (lf 837753100688637976) (lf 1253401) (lf 1253401)) (node (lf 1466419) (lf 9150503900445091135552) (lf 1466419) (lf 1466419)) (node (lf 15101272277) (lf 1130514568553513002) (lf 15101272277) (lf 15101272277)) (node (lf 3293455) (lf 855785096081817648) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 8412553052910864777244) (lf 4228112411) (lf 4228112411)) (node (lf 4362592287) (lf 9150593983432754987092) (lf 4362592287) (lf 4362592287)) (node (lf 15101321433) (lf 1130525565817438282) (lf 15101321433) (lf 15101321433)) (lf 3309923)))) (node (node (node (node (lf 548869) (lf 1035911484024225803) (lf 548869) (lf 548869)) (node (lf 10537345169) (lf 954848890023739420) (lf 10537345169) (lf 10537345169)) (node (lf 17248559295) (lf 1035947768177016922) (lf 17248559295) (lf 17248559295)) (node (lf 57731139264549) (lf 6272523563778688778248) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 42334217805837) (lf 1035933474257109003) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745419427) (lf 8486511174787770613804) (lf 11745419427) (lf 11745419427)) (node (lf 120410416455883) (lf 134702523580428) (lf 120410416455883) (lf 120410416455883)) (node (lf 1080995317645164718) (lf 7453340366678639755276) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12013723795) (lf 1117019159478976523) (lf 12013723795) (lf 12013723795)) (node (lf 3154468903) (lf 7822284280641524072506) (lf 3154468903) (lf 3154468903)) (node (lf 48933972369429) (lf 134700510019610) (lf 48933972369429) (lf 48933972369429)) (node (lf 2105581) (lf 855785095276511268) (lf 2105581) (lf 2105581))) (node (node (lf 14564139161) (lf 8265096191712208519192) (lf 14564139161) (lf 14564139161)) (node (lf 99517816152213) (lf 1026926275271098432) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510733439179) (lf 1130525564072607792) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195173) (lf 130854232637520) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 1035913683047514123) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 8855473069064303984668) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 1035953265735155812) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 6124985642184786214924) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 918828892453732493) (lf 1008922871206674439) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 96768164659336) (lf 837768493851426868) (lf 96768164659336) (lf 96768164659336)) (node (lf 112713566560397) (lf 1103478675661520916) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507124990128) (lf 738671708118220820) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 83418980732527781374738436) (lf 702645111867277336) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8781505959783715651750) (lf 8855392020763685584954) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14967005335) (lf 1103503965503078436) (lf 14967005335) (lf 14967005335)) (node (lf 17248821441) (lf 101166210400294) (lf 17248821441) (lf 17248821441))) (node (node (lf 120409073885339) (lf 8486529178191163850776) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622837) (lf 8265123241897275113548) (lf 16711622837) (lf 16711622837)) (node (lf 15101305037) (lf 134706147819630) (lf 15101305037) (lf 15101305037)) (node (lf 3326257) (lf 1071975465952673872) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10000343173) (lf 1116987273641295883) (lf 10000343173) (lf 10000343173)) (node (lf 15235080355) (lf 837764095804915756) (lf 15235080355) (lf 15235080355)) (node (lf 15369609413) (lf 1103472077786349576) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642341) (lf 693631313126834188) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1302663) (lf 1035947767908483083) (lf 1302663) (lf 1302663)) (node (lf 95669055742114) (lf 8486421107193269551156) (lf 95669055742114) (lf 95669055742114)) (node (lf 6375989323) (lf 1103512760522489876) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 972878684514615316) (lf 2023603) (lf 2023603))) (node (node (lf 6641530511650192507012) (lf 7822230218754297856024) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607919) (lf 8855473085556978401338) (lf 132504104607919) (lf 132504104607919)) (node (lf 1549304248956297240) (lf 1103500667102363686) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3293449) (lf 972878685991010346) (lf 3293449) (lf 3293449))) (node (node (lf 10537361557) (lf 9150359765465805717532) (lf 10537361557) (lf 10537361557)) (node (lf 102816351084699) (lf 1117004865827848268) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321423) (lf 1130534361507938372) (lf 15101321423) (lf 15101321423)) (lf 3211601))) (node (node (node (lf 1368199) (lf 981886979388424203) (lf 1368199) (lf 1368199)) (node (lf 99517413499043) (lf 8855355984270085161004) (lf 99517413499043) (lf 99517413499043)) (node (lf 1769668) (lf 1103500665089097736) (lf 1769668) (lf 1769668)) (node (lf 15906480301) (lf 7453250294686092181516) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456909) (lf 1080987063388209163) (lf 11879456909) (lf 11879456909)) (node (lf 95119232770189) (lf 9150566944242804670516) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716473473078755344) (lf 134700241584150) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 8121024600) (lf 7453250302382673575962) (lf 8121024600) (lf 8121024600))) (node (node (lf 48929945329673) (lf 7822284261949826400280) (lf 48929945329673) (lf 48929945329673)) (node (lf 3557187603) (lf 8486457142587358347328) (lf 3557187603) (lf 3557187603)) (node (lf 14564368537) (lf 134701583761450) (lf 14564368537) (lf 14564368537)) (node (lf 3227925) (lf 1071957878195994672) (lf 3227925) (lf 3227925))) (node (node (lf 6375858207) (lf 7822284264148849655836) (lf 6375858207) (lf 6375858207)) (node (lf 516127) (lf 9150611997831264501844) (lf 516127) (lf 516127)) (node (lf 1153045214564942040) (lf 134704670638160) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3309929)))) (node (node (node (node (lf 548875) (lf 1116976279532273688) (lf 548875) (lf 548875)) (node (lf 15100780689) (lf 981870487788011548) (lf 15100780689) (lf 15100780689)) (node (lf 1597507) (lf 1117012562409242714) (lf 1597507) (lf 1597507)) (node (lf 55531914428452) (lf 828743704423596040) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 95117487743109) (lf 954875280248963148) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879637157) (lf 1026915280154820652) (lf 11879637157) (lf 11879637157)) (node (lf 113263389532354) (lf 1130514566540247052) (lf 113263389532354) (lf 113263389532354)) (node (lf 1974385) (lf 8191264172823892541452) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 136348502524010) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468967) (lf 8486367067296275890234) (lf 7449468967) (lf 7449468967)) (node (lf 48384216547348) (lf 1130496975964553252) (lf 48384216547348) (lf 48384216547348)) (node (lf 1941725) (lf 7231979450987862016036) (lf 1941725) (lf 1941725))) (node (node (lf 50029725442067) (lf 8855392002071987912728) (lf 50029725442067) (lf 50029725442067)) (node (lf 9002839869819446395028) (lf 8855473088855513284672) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610245001371) (lf 1130534360165761072) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227943) (lf 8781532989073698357310) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 1116978478555529244) (lf 1089541) (lf 1089541)) (node (lf 2886000675) (lf 9150666010240467468316) (lf 2886000675) (lf 2886000675)) (node (lf 55531042021381) (lf 1117018059967381604) (lf 55531042021381) (lf 55531042021381)) (node (lf 495453140528414758) (lf 7010429357724455305228) (lf 495453140528414758) (lf 495453140528414758))) (node (node (lf 253969) (lf 1026937269984591883) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 7822284277342989189172) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 1130507970007253012) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 828755799856988180) (lf 811091) (lf 811091))) (node (node (lf 99516339626131) (lf 7084324427007554584600) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446957) (lf 981886980462428218) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568621060246) (lf 1130534359360454692) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3195139) (lf 999900283486847014) (lf 3195139) (lf 3195139))) (node (node (lf 120409073868947) (lf 8855473066865280729112) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622809) (lf 8412724216084984234060) (lf 16711622809) (lf 16711622809)) (node (lf 14832738461) (lf 1130514569895690302) (lf 14832738461) (lf 14832738461)) (lf 3227973))) (node (node (node (lf 11074117765) (lf 1008905281637974068) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 8043645201829859950636) (lf 1351717) (lf 1351717)) (node (lf 15369543813) (lf 1103478674856214536) (lf 15369543813) (lf 15369543813)) (node (lf 61030076801099) (lf 6272631652368769122316) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695903) (lf 1080983764853276683) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 8043735278220454035508) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 1130494776001740822) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 8781623037976501747732) (lf 1859795) (lf 1859795))) (node (node (lf 7822230220957683957892) (lf 8486313005409049673752) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751766673) (lf 9150666026733141884986) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711885013) (lf 1103512761730449446) (lf 16711885013) (lf 16711885013)) (node (lf 3244301) (lf 855777392386883626) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230805) (lf 8043591149838238384156) (lf 121506572230805) (lf 121506572230805)) (node (lf 1126002723126591642) (lf 8486484175180238897236) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1008928926708908190) (lf 134704670638150) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3178841))) (node (node (node (lf 1188959098322862084) (lf 102263641948218) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11611185285) (lf 8412670155297269645356) (lf 11611185285) (lf 11611185285)) (node (lf 1769608) (lf 1130534357481406472) (lf 1769608) (lf 1769608)) (node (lf 7584211051) (lf 765688909446594572) (lf 7584211051) (lf 7584211051))) (node (node (lf 1204243) (lf 1035953265466703883) (lf 1204243) (lf 1204243)) (node (lf 130304007577741) (lf 8855446060660679245876) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586627) (lf 1130494776270176282) (lf 6107586627) (lf 6107586627)) (node (lf 141303956054201) (lf 765696606027989018) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 101715094462613) (lf 8486367048604578218008) (lf 101715094462613) (lf 101715094462613)) (node (lf 12148170915) (lf 8265123235300205346880) (lf 12148170915) (lf 12148170915)) (node (lf 16711884953) (lf 138001058758704) (lf 16711884953) (lf 16711884953)) (node (lf 3162391) (lf 96764003221552) (lf 3162391) (lf 3162391))) (node (node (lf 1826975) (lf 8486367050803601473564) (lf 1826975) (lf 1826975)) (node (lf 105565935583390) (lf 1080980466318524500) (lf 105565935583390) (lf 105565935583390)) (node (lf 6778806307) (lf 134706147213392) (lf 6778806307) (lf 6778806307)) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864776894657298443) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15101075601) (lf 1008892085552283676) (lf 15101075601) (lf 15101075601)) (node (lf 5033746499) (lf 8855464099248444571744) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820260036) (lf 828753600028393480) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 112711552868493) (lf 1026932871938015243) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879637129) (lf 9150620983040286703660) (lf 11879637129) (lf 11879637129)) (node (lf 1679437) (lf 134699570495500) (lf 1679437) (lf 1679437)) (node (lf 62129454063665) (lf 1071933684510949388) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 29139004465171) (lf 6346382606463792283672) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819243183) (lf 8043699252721969889338) (lf 12819243183) (lf 12819243183)) (node (lf 119311307415701) (lf 138001058660388) (lf 119311307415701) (lf 119311307415701)) (node (lf 901182) (lf 882795691616272420) (lf 901182) (lf 901182))) (node (node (lf 85231410240267290920763402) (lf 981868288764755992) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228177943) (lf 9150666030031676768320) (lf 4228177943) (lf 4228177943)) (node (lf 9224371956933029609626) (lf 16443179078) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162411) (lf 8781650082664010203198) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630585349) (lf 954857688062918700) (lf 4630585349) (lf 4630585349)) (node (lf 6644129827) (lf 8043591158634331406380) (lf 6644129827) (lf 6644129827)) (node (lf 11953940565911115702276) (lf 9150666050922397696102) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1108016365720846502) (lf 666609716033650700) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 385055) (lf 116555346771979) (lf 385055) (lf 385055)) (node (lf 90067113590792198824411146) (lf 8486367063997741006900) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854107422429315212) (lf 1130514567077117972) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023669) (lf 828759098391920660) (lf 2023669) (lf 2023669))) (node (node (lf 99516339658901) (lf 8264916047727113371672) (lf 99516339658901) (lf 99516339658901)) (node (lf 11216124826914795126800) (lf 8486511182484352008250) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1777753) (lf 134702523793446) (lf 1777753) (lf 1777753)) (node (lf 3293443) (lf 855775195645329446) (lf 3293443) (lf 3293443))) (node (node (lf 981886983818403986) (lf 9150666008041444212760) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 34638576050203) (lf 9150593979034708475980) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338127) (lf 134702925938750) (lf 6510338127) (lf 6510338127)) (lf 3227975))) (node (node (node (lf 13221798021) (lf 1035926877187244043) (lf 13221798021) (lf 13221798021)) (node (lf 55528894341157) (lf 8855301941074556616748) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182341) (lf 1130507969201946632) (lf 125908377182341) (lf 125908377182341)) (node (lf 60480320978986) (lf 8191093036038052151308) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1140957193) (lf 1026943867054456839) (lf 1140957193) (lf 1140957193)) (node (lf 26941055082509) (lf 954862084163272756) (lf 26941055082509) (lf 26941055082509)) (node (lf 130856783569098) (lf 134702523662358) (lf 130856783569098) (lf 130856783569098)) (node (lf 2040053) (lf 101165136740374) (lf 2040053) (lf 2040053))) (node (node (lf 10268893331) (lf 7084387477402337886232) (lf 10268893331) (lf 10268893331)) (node (lf 16174817457) (lf 8412634137495366893632) (lf 16174817457) (lf 16174817457)) (node (lf 15101272217) (lf 138001058709546) (lf 15101272217) (lf 15101272217)) (node (lf 3162383) (lf 8781559999676346351658) (lf 3162383) (lf 3162383))) (node (node (lf 14832345229) (lf 810733701947621404) (lf 14832345229) (lf 14832345229)) (node (lf 4362592315) (lf 8412724220483030745172) (lf 4362592315) (lf 4362592315)) (node (lf 6510329944) (lf 134706147213382) (lf 6510329944) (lf 6510329944)) (lf 3211615))) (node (node (node (lf 1253513) (lf 1116994971229945914) (lf 1253513) (lf 1253513)) (node (lf 15369281669) (lf 9150539918246993887276) (lf 15369281669) (lf 15369281669)) (node (lf 58829040083011) (lf 1130488178260787212) (lf 58829040083011) (lf 58829040083011)) (node (lf 7449960551) (lf 7969786150348663422988) (lf 7449960551) (lf 7449960551))) (node (node (lf 1812127763) (lf 1080989262411497483) (lf 1812127763) (lf 1812127763)) (node (lf 1062946280693907596) (lf 8855464075059188760628) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916739) (lf 138001058578458) (lf 14295916739) (lf 14295916739)) (node (lf 1121531563521802424) (lf 7010510435711887654948) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 119309428007063) (lf 7822338305145354944536) (lf 119309428007063) (lf 119309428007063)) (node (lf 837768498751226002) (lf 8855419045659984740416) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52232909840411) (lf 134701986136112) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 972881985465417790) (lf 3326231) (lf 3326231))) (node (node (lf 12819095703) (lf 8412634117704157593628) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 8486511200076538052698) (lf 1581121) (lf 1581121)) (node (lf 106993846205060452603936802) (lf 134705073422430) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 774702707851493400))))) (node (node (node (node (node (lf 90117) (lf 1026904286984699928) (lf 90117) (lf 90117)) (node (lf 15100797085) (lf 8265096193911231774748) (lf 15100797085) (lf 15100797085)) (node (lf 106115691389105) (lf 1026940568922259546) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 5460866824533992112136) (lf 15504007331) (lf 15504007331))) (node (node (lf 1155085) (lf 1008911878707740736) (lf 1155085) (lf 1155085)) (node (lf 8412526040113556504708) (lf 8855419034664868462636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291179273090748661770) (lf 1130496974353940492) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192058031) (lf 101164465848332) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013707411) (lf 1080990363466727526) (lf 12013707411) (lf 12013707411)) (node (lf 3288719399) (lf 1080962874132480052) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 1130514567479771162) (lf 14698569923) (lf 14698569923)) (node (lf 2056429) (lf 7010555471708161441828) (lf 2056429) (lf 2056429))) (node (node (lf 119309428007061) (lf 8855355973274968883224) (lf 119309428007061) (lf 119309428007061)) (node (lf 29140413874196) (lf 8855446067257749012544) (lf 29140413874196) (lf 29140413874196)) (node (lf 50033282596890) (lf 138000521101360) (lf 50033282596890) (lf 50033282596890)) (node (lf 3293467) (lf 972888582535184458) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1204359) (lf 1008892087498440732) (lf 1204359) (lf 1204359)) (node (lf 1008911880251703440) (lf 8855464061865049227292) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 14161633475) (lf 1080987063388291168) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 5534689831825006821388) (lf 1892455) (lf 1892455))) (node (node (lf 774704907479523460) (lf 981901273039798279) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416589961) (lf 7822257255745224917044) (lf 12416589961) (lf 12416589961)) (node (lf 43985633099788) (lf 1103473178103300116) (lf 43985633099788) (lf 43985633099788)) (node (lf 141303419363505) (lf 7231862348601457147924) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 46732801155093) (lf 8264843990133075312664) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226791) (lf 8412670162993851039802) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834291348) (lf 134701180911652) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17249018049) (lf 828759099599880230) (lf 17249018049) (lf 17249018049))) (node (node (lf 120407194837147) (lf 1008889886529028120) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115288703129) (lf 954875278302806092) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832853197) (lf 134704671424600) (lf 14832853197) (lf 14832853197)) (node (lf 3211569) (lf 130849266532422) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630683653) (lf 1080958476085461003) (lf 4630683653) (lf 4630683653)) (node (lf 15235063971) (lf 9150395803058917769260) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311491) (lf 1130484879457419272) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243941) (lf 6125012663782550487052) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1302673) (lf 1008926172358901850) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 8043699249423435006004) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376005711) (lf 1130525562193559572) (lf 6376005711) (lf 6376005711)) (node (lf 2056439) (lf 101165002440724) (lf 2056439) (lf 2056439))) (node (node (lf 117108525670533) (lf 9150359763266782461976) (lf 117108525670533) (lf 117108525670533)) (node (lf 132503030849709) (lf 8855464078357723643962) (lf 132503030849709) (lf 132503030849709)) (node (lf 1549304248956297300) (lf 1130514568285077542) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3211529) (lf 792726999885283370) (lf 3211529) (lf 3211529))) (node (node (lf 1946370060) (lf 8264916049926136627228) (lf 1946370060) (lf 1946370060)) (node (lf 105015911276715) (lf 8855473095452583051340) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101321435) (lf 138001863278660) (lf 15101321435) (lf 15101321435)) (lf 3195211))) (node (node (node (lf 581639) (lf 1116991672695062580) (lf 581639) (lf 581639)) (node (lf 11611185315) (lf 8412634126500250615852) (lf 11611185315) (lf 11611185315)) (node (lf 1468229558850871302) (lf 1130514566271811592) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16175177901) (lf 7010528436916257636364) (lf 16175177901) (lf 16175177901))) (node (node (lf 5436219409) (lf 123152416636935) (lf 5436219409) (lf 5436219409)) (node (lf 97318390292645) (lf 8486484157588052852788) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396716465226540220432) (lf 137998776270870) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2040055) (lf 828755800259641370) (lf 2040055) (lf 2040055))) (node (node (lf 13745439023113) (lf 8855274908481676066840) (lf 13745439023113) (lf 13745439023113)) (node (lf 434227) (lf 8043735284817523802176) (lf 434227) (lf 434227)) (node (lf 136904298930389) (lf 134701583564842) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326223) (lf 101166881570864) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 837755299711893532) (lf 6375596059) (lf 6375596059)) (node (lf 516155) (lf 8486529211176512684116) (lf 516155) (lf 516155)) (node (lf 17248821471) (lf 134703731245130) (lf 17248821471) (lf 17248821471)) (lf 3178857)))) (node (node (node (node (lf 155655) (lf 83571944275992) (lf 155655) (lf 155655)) (node (lf 12953297049) (lf 8855392004271011168284) (lf 12953297049) (lf 12953297049)) (node (lf 12953526449) (lf 8855473103149164445786) (lf 12953526449) (lf 12953526449)) (node (lf 57731139018789) (lf 6493884492663606050824) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 80999653353768227677749252) (lf 105560230330379) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15503515811) (lf 1008900881645305900) (lf 15503515811) (lf 15503515811)) (node (lf 120410282221763) (lf 138001058463756) (lf 120410282221763) (lf 120410282221763)) (node (lf 131957436039342) (lf 7453367388276404027404) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 14161207443) (lf 131950455947370) (lf 14161207443) (lf 14161207443)) (node (lf 4228243499) (lf 8043645209526441345082) (lf 4228243499) (lf 4228243499)) (node (lf 46734814781461) (lf 137999044902938) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105565) (lf 972878685588357156) (lf 2105565) (lf 2105565))) (node (node (lf 119309428007049) (lf 8412670144302153367576) (lf 119309428007049) (lf 119309428007049)) (node (lf 101716973625493) (lf 8855464081656258527296) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510733373595) (lf 134701986414640) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227941) (lf 1071975470918910040) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 85770967531548) (lf 1597587) (lf 1597587)) (node (lf 2885984291) (lf 9150620974244193681436) (lf 2885984291) (lf 2885984291)) (node (lf 46734412128323) (lf 8855473108646722584676) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029808365607) (lf 6272559594774731063308) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 918828892453707908) (lf 1008922873824018516) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101166211170440) (lf 8855274923874838855732) (lf 101166211170440) (lf 101166211170440)) (node (lf 121509793849485) (lf 134702523645972) (lf 121509793849485) (lf 121509793849485)) (node (lf 1153054011731837104) (lf 8191093040436098662420) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 86321931657363) (lf 8855139800492854706200) (lf 86321931657363) (lf 86321931657363)) (node (lf 1450033) (lf 9150539925943575281722) (lf 1450033) (lf 1450033)) (node (lf 16577716375) (lf 1130525563267301412) (lf 16577716375) (lf 16577716375)) (node (lf 1157561459784024256) (lf 909828290939273254) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 102815008776339) (lf 1026904285038542872) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953526425) (lf 8412697194487219961932) (lf 12953526425) (lf 12953526425)) (node (lf 15101304989) (lf 138004682702958) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 130849266532432) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 864790088797028363) (lf 11074084997) (lf 11074084997)) (node (lf 12013887651) (lf 9150422824656682041388) (lf 12013887651) (lf 12013887651)) (node (lf 13758931077) (lf 1130493675550572552) (lf 13758931077) (lf 13758931077)) (node (lf 1621357445551800420) (lf 7453178237092054122508) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1433735) (lf 119855827992666) (lf 1433735) (lf 1433735)) (node (lf 102266259734699) (lf 918833287144243252) (lf 102266259734699) (lf 102266259734699)) (node (lf 7449731147) (lf 1130534358286712852) (lf 7449731147) (lf 7449731147)) (node (lf 2056419) (lf 101165002719252) (lf 2056419) (lf 2056419))) (node (node (lf 7822122132367603810436) (lf 8043591147639215128600) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953460909) (lf 9150620990736868098106) (lf 12953460909) (lf 12953460909)) (node (lf 12691900407449987481624) (lf 1130525563401519142) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3326217) (lf 101166479114282) (lf 3326217) (lf 3326217))) (node (node (lf 10537361549) (lf 7084360458003596869660) (lf 10537361549) (lf 10537361549)) (node (lf 1126004372998078634) (lf 9150666036628746534988) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101321375) (lf 138002265882694) (lf 15101321375) (lf 15101321375)) (lf 3244369))) (node (node (node (lf 1122313) (lf 1026922976333217803) (lf 1122313) (lf 1122313)) (node (lf 125905692565667) (lf 9150503889449974857772) (lf 125905692565667) (lf 125905692565667)) (node (lf 14497120392) (lf 1130525561388253192) (lf 14497120392) (lf 14497120392)) (node (lf 1080994217999302828) (lf 765688907835981836) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1187977) (lf 1117015861950873696) (lf 1187977) (lf 1187977)) (node (lf 130303739125925) (lf 8412724202890844700724) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728595) (lf 137998776467478) (lf 1728595) (lf 1728595)) (node (lf 991336) (lf 765696604417376282) (lf 991336) (lf 991336))) (node (node (lf 48380189507592) (lf 8043645190834743672856) (lf 48380189507592) (lf 48380189507592)) (node (lf 483379) (lf 954868681233039424) (lf 483379) (lf 483379)) (node (lf 136903762026649) (lf 138000118644778) (lf 136903762026649) (lf 136903762026649)) (node (lf 3277077) (lf 7453340386469849055280) (lf 3277077) (lf 3277077))) (node (node (lf 1302683) (lf 8043645193033766928412) (lf 1302683) (lf 1302683)) (node (lf 106115691405487) (lf 1035944469642133588) (lf 106115691405487) (lf 106115691405487)) (node (lf 1859683) (lf 138003608223824) (lf 1859683) (lf 1859683)) (lf 3342697)))) (node (node (node (node (lf 286739) (lf 774704900767711243) (lf 286739) (lf 286739)) (node (lf 15101075613) (lf 9150566931048665137180) (lf 15101075613) (lf 15101075613)) (node (lf 4765294659) (lf 9150666044325327929434) (lf 4765294659) (lf 4765294659)) (node (lf 57181383196708) (lf 828744803935240200) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 112709673787525) (lf 981896874993221643) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416508069) (lf 9150611975841031946284) (lf 12416508069) (lf 12416508069)) (node (lf 119860593524939) (lf 134699570298892) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129856913489) (lf 909804097522712588) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1220629) (lf 136347495776267) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 864793390150582330) (lf 7449600047) (lf 7449600047)) (node (lf 46734747664404) (lf 1103478676735262756) (lf 46734747664404) (lf 46734747664404)) (node (lf 1153058959936815324) (lf 855774093852000292) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 50031738724379) (lf 9150539907251877609496) (lf 50031738724379) (lf 50031738724379)) (node (lf 1098977826827436180) (lf 9150620994035402981440) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 120410684874907) (lf 134702926594110) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260711) (lf 909831583300108350) (lf 3260711) (lf 3260711)))) (node (node (node (lf 872488965) (lf 1116978477548142603) (lf 872488965) (lf 872488965)) (node (lf 3422871587) (lf 7084360466799689891884) (lf 3422871587) (lf 3422871587)) (node (lf 11953868503918561476612) (lf 9150666049822886068324) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 131407143526567) (lf 7231790286609372577804) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647185) (lf 1035944471588290644) (lf 647185) (lf 647185)) (node (lf 58827026571307) (lf 8043645206227906461748) (lf 58827026571307) (lf 58827026571307)) (node (lf 1062970472097464516) (lf 1103489670777962516) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 811059) (lf 7231889370199221420052) (lf 811059) (lf 811059))) (node (node (lf 117108525670547) (lf 7527046284777389129752) (lf 117108525670547) (lf 117108525670547)) (node (lf 62125695672337) (lf 8855419042361449857082) (lf 62125695672337) (lf 62125695672337)) (node (lf 135254427451542) (lf 1130496976098770982) (lf 135254427451542) (lf 135254427451542)) (node (lf 3227907) (lf 101166210678822) (lf 3227907) (lf 3227907))) (node (node (lf 837756402579759250) (lf 9150620972045170425880) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1116998273120764056) (lf 8486511192379956658252) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1826911) (lf 138001460625470) (lf 1826911) (lf 1826911)) (lf 3342661))) (node (node (node (lf 13221601413) (lf 1026919680147488820) (lf 13221601413) (lf 13221601413)) (node (lf 29140078338083) (lf 8265006130714777223212) (lf 29140078338083) (lf 29140078338083)) (node (lf 125908377247941) (lf 1130500272620437512) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076604459) (lf 7010501415318493364236) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695919) (lf 1117012562409111559) (lf 1695919) (lf 1695919)) (node (lf 26941055131685) (lf 8265096207105371308084) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 1130496975025029142) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 828753600967917590) (lf 1859763) (lf 1859763))) (node (node (lf 7822230220957885309060) (lf 810731502924365848) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132504104607917) (lf 7822338327135587500096) (lf 132504104607917) (lf 132504104607917)) (node (lf 14564368537) (lf 1130534359494672422) (lf 14564368537) (lf 14564368537)) (node (lf 3260685) (lf 7453340383171314171946) (lf 3260685) (lf 3260685))) (node (node (lf 121506572230797) (lf 8264952078723155656732) (lf 121506572230797) (lf 121506572230797)) (node (lf 9224227823600260169882) (lf 981901274113589332) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843297) (lf 138003608223814) (lf 1843297) (lf 1843297)) (lf 3227993))) (node (node (node (lf 1188963496839159814) (lf 102261695397899) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15369347237) (lf 8486457131592242069548) (lf 15369347237) (lf 15369347237)) (node (lf 14497120392) (lf 1103463281961631756) (lf 14497120392) (lf 14497120392)) (node (lf 7584211047) (lf 8781415867995595816972) (lf 7584211047) (lf 7584211047))) (node (node (lf 1543675923) (lf 125353386131556) (lf 1543675923) (lf 1543675923)) (node (lf 130303739076749) (lf 9150593965840568942644) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107586579) (lf 1130496975293464602) (lf 6107586579) (lf 6107586579)) (node (lf 1153058410315284696) (lf 8781415875692177211418) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10268893321) (lf 864774698452910104) (lf 10268893321) (lf 10268893321)) (node (lf 12148170899) (lf 8412697187890150195264) (lf 12148170899) (lf 12148170899)) (node (lf 1794139) (lf 1103486374122078256) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 972874283515314224) (lf 3211543) (lf 3211543))) (node (node (lf 10671579287) (lf 864776897476165660) (lf 10671579287) (lf 10671579287)) (node (lf 864796144299262110) (lf 1117009263874359380) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7181492323) (lf 138004682096720) (lf 7181492323) (lf 7181492323)) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 918820090991050763) (lf 1106053) (lf 1106053)) (node (lf 864778000343957648) (lf 8855446047466539712540) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 5570617411) (lf 9150612004428334268512) (lf 5570617411) (lf 5570617411)) (node (lf 1099008066820260004) (lf 855785093397463048) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 95118293049477) (lf 112157300195339) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416508041) (lf 1080958476085968940) (lf 12416508041) (lf 12416508041)) (node (lf 44535388921925) (lf 1130534357749841932) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129789796432) (lf 828744804740546580) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 46732801122323) (lf 6641530511643681980440) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468655) (lf 8486421110491804434490) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834406084) (lf 1130507971080994852) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 770110) (lf 882795692287361060) (lf 770110) (lf 770110))) (node (node (lf 85232590831888008332066826) (lf 8855419023669752184856) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4161159206) (lf 8043735291414593568844) (lf 4161159206) (lf 4161159206)) (node (lf 9224362949183415074970) (lf 16845832262) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195179) (lf 1071961172301643838) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409392645) (lf 954857684640038923) (lf 1409392645) (lf 1409392645)) (node (lf 3615787041520735256611) (lf 8264952087519248678956) (lf 3615787041520735256611) (lf 3615787041520735256611)) (node (lf 13758931139) (lf 1117024657037197418) (lf 13758931139) (lf 13758931139)) (node (lf 130857387704486) (lf 7969660049559096819724) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 647199) (lf 1080980466318344203) (lf 647199) (lf 647199)) (node (lf 90068884478223274941366282) (lf 864790091615698996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062970472097415308) (lf 134700107169812) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056437) (lf 7231916391796985692180) (lf 2056437) (lf 2056437))) (node (node (lf 117108525703317) (lf 8412490000317058220056) (lf 117108525703317) (lf 117108525703317)) (node (lf 11216124835161333678096) (lf 1008908578226700346) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526963769429) (lf 138001058676774) (lf 66526963769429) (lf 66526963769429)) (node (lf 3318163) (lf 909818389160575014) (lf 3318163) (lf 3318163))) (node (node (lf 981886983952621714) (lf 6641602571436743295004) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34088820293674) (lf 8486529206778466173004) (lf 34088820293674) (lf 34088820293674)) (node (lf 6510338079) (lf 138001460822078) (lf 6510338079) (lf 6510338079)) (lf 3260743))) (node (node (node (lf 1105927) (lf 98965107064884) (lf 1105927) (lf 1105927)) (node (lf 55528894275589) (lf 9150449846254446313516) (lf 55528894275589) (lf 55528894275589)) (node (lf 8412670172895966150788) (lf 1103489669972656136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 60480320782378) (lf 738667311682322444) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 3288473613) (lf 1026943869403299936) (lf 3288473613) (lf 3288473613)) (node (lf 26391299309604) (lf 8855392017465150701620) (lf 26391299309604) (lf 26391299309604)) (node (lf 62128917192781) (lf 138001058545686) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007269) (lf 972878684648833046) (lf 2007269) (lf 2007269))) (node (node (lf 10671562903) (lf 7822257240352062128152) (lf 10671562903) (lf 10671562903)) (node (lf 16174686353) (lf 8486421113790339317824) (lf 16174686353) (lf 16174686353)) (node (lf 2040025) (lf 1130507971483648042) (lf 2040025) (lf 2040025)) (node (lf 3211535) (lf 999892582073499690) (lf 3211535) (lf 3211535))) (node (node (lf 990878240020267148) (lf 8855247889082935050268) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592303) (lf 8486511196778003169364) (lf 4362592303) (lf 4362592303)) (node (lf 6510329936) (lf 138004682096710) (lf 6510329936) (lf 6510329936)) (lf 3244383))) (node (node (node (lf 106507) (lf 1116994970222805003) (lf 106507) (lf 106507)) (node (lf 99517413499013) (lf 8265123224305089069100) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979623499) (lf 1103472078054785036) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960527) (lf 792710507210866700) (lf 7449960527) (lf 7449960527))) (node (node (lf 3422773267) (lf 1117018060974129252) (lf 3422773267) (lf 3422773267)) (node (lf 1062944631225090188) (lf 9150611980239078457396) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916691) (lf 1130507970409906202) (lf 14295916691) (lf 14295916691)) (node (lf 1153058410180837560) (lf 7231889378995314442276) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10268876937) (lf 8043699234030272217112) (lf 10268876937) (lf 10268876937)) (node (lf 1482805) (lf 9150566950839874437184) (lf 1482805) (lf 1482805)) (node (lf 50033349713947) (lf 138000521019440) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162395) (lf 104465953521726) (lf 3162395) (lf 3162395))) (node (node (lf 14966579351) (lf 8486421093999130017820) (lf 14966579351) (lf 14966579351)) (node (lf 4362584112) (lf 1008926170412744794) (lf 4362584112) (lf 4362584112)) (node (lf 15504023779) (lf 138003608305758) (lf 15504023779) (lf 15504023779)) (lf 810731504870522904))))) (node (node (node (node (node (lf 155653) (lf 1026904284635267083) (lf 155653) (lf 155653)) (node (lf 12953313433) (lf 8412670146501176623132) (lf 12953313433) (lf 12953313433)) (node (lf 12953575609) (lf 8855464095949909688410) (lf 12953575609) (lf 12953575609)) (node (lf 1035953273856082082) (lf 6051162634893771505672) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 42334217707533) (lf 1008911876090232843) (lf 42334217707533) (lf 42334217707533)) (node (lf 1368103) (lf 9150566939844758159404) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 1103478675124649996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957436235982) (lf 7231979437793722482700) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 14161191059) (lf 1080990361923141643) (lf 14161191059) (lf 14161191059)) (node (lf 4228259887) (lf 1116991671688314932) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 137999044706330) (lf 14698569875) (lf 14698569875)) (node (lf 2056413) (lf 7969786163542802956324) (lf 2056413) (lf 2056413))) (node (node (lf 12416393353) (lf 9150503878454858579992) (lf 12416393353) (lf 12416393353)) (node (lf 3557064724) (lf 9150593972437638709312) (lf 3557064724) (lf 3557064724)) (node (lf 122610379350219) (lf 1103500667773452336) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326235) (lf 1071967774337515594) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335431) (lf 1026906486007955484) (lf 1335431) (lf 1335431)) (node (lf 1008911880117485712) (lf 9150611967044938924060) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 15235375299) (lf 1117015860944126048) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 5682263784414951669772) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 918820095555379332) (lf 981901276059746388) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 828759099600830600) (lf 8264979113515059462196) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 42336164282380) (lf 1130494775867523092) (lf 42336164282380) (lf 42336164282380)) (node (lf 140753663541484) (lf 738671707447132180) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 29139004465157) (lf 8412417942723020161048) (lf 29139004465157) (lf 29139004465157)) (node (lf 16040452263) (lf 8486457139288823463994) (lf 16040452263) (lf 16040452263)) (node (lf 16577716441) (lf 137999715794980) (lf 16577716441) (lf 16577716441)) (node (lf 17248952545) (lf 855785095410728998) (lf 17248952545) (lf 17248952545))) (node (node (lf 102814874558611) (lf 8855446045267516456984) (lf 102814874558611) (lf 102814874558611)) (node (lf 136902151184565) (lf 8855392030659290234956) (lf 136902151184565) (lf 136902151184565)) (node (lf 14832853149) (lf 138003608961118) (lf 14832853149) (lf 14832853149)) (node (lf 3244337) (lf 1071967769371410506) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630814725) (lf 1116987273641295879) (lf 4630814725) (lf 4630814725)) (node (lf 11476983971) (lf 7527109346167288709164) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 1130485978969063432) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755045) (lf 6272586616372495335436) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433745) (lf 1008926169741606923) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 8265060178308352278580) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449747535) (lf 134700107366420) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 909828289731313684) (lf 2023651) (lf 2023651))) (node (node (lf 117110136348821) (lf 7084360455804573614104) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953460911) (lf 9150611983537613340730) (lf 12953460911) (lf 12953460911)) (node (lf 1549291054346960920) (lf 134701315129382) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3227913) (lf 855785095679164458) (lf 3227913) (lf 3227913))) (node (node (lf 15944663597068) (lf 8412490002516081475612) (lf 15944663597068) (lf 15944663597068)) (node (lf 105015911276699) (lf 9150621000632472748108) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025195727) (lf 1130525565414785092) (lf 123710025195727) (lf 123710025195727)) (lf 3342667))) (node (node (node (lf 1122439) (lf 1116991671687872523) (lf 1122439) (lf 1122439)) (node (lf 12148056227) (lf 8486421102795223040044) (lf 12148056227) (lf 12148056227)) (node (lf 12027736546106338197510) (lf 134699301863432) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676941) (lf 7231889365801174908940) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731940489) (lf 123154362876000) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292621) (lf 981883681927544884) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461298487312) (lf 1103500666028621846) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023655) (lf 7010528444612839030810) (lf 2023655) (lf 2023655))) (node (node (lf 48929945346069) (lf 9150422813661565763608) (lf 48929945346069) (lf 48929945346069)) (node (lf 3959857203) (lf 8265096213702441074752) (lf 3959857203) (lf 3959857203)) (node (lf 123709622493337) (lf 138000118448170) (lf 123709622493337) (lf 123709622493337)) (node (lf 3178773) (lf 972878686393663536) (lf 3178773) (lf 3178773))) (node (node (lf 4228112407) (lf 8855274910680699322396) (lf 4228112407) (lf 4228112407)) (node (lf 4228341791) (lf 1026937270387376212) (lf 4228341791) (lf 4228341791)) (node (lf 15101305049) (lf 138002266128458) (lf 15101305049) (lf 15101305049)) (lf 3211625)))) (node (node (node (node (lf 155659) (lf 1080947482513244184) (lf 155659) (lf 155659)) (node (lf 15100780697) (lf 9150539909450900865052) (lf 15100780697) (lf 15100780697)) (node (lf 17248559281) (lf 9150621008329054142554) (lf 17248559281) (lf 17248559281)) (node (lf 57181383442500) (lf 828739306377019400) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 81000833945388945089052676) (lf 1080969471201902603) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15503581351) (lf 8855446056262632734764) (lf 15503581351) (lf 15503581351)) (node (lf 120410416439491) (lf 1130507969470382092) (lf 120410416439491) (lf 120410416439491)) (node (lf 1080995317645164718) (lf 909804095509413900) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12013756563) (lf 131948912394251) (lf 12013756563) (lf 12013756563)) (node (lf 7449468971) (lf 8265006138411358617658) (lf 7449468971) (lf 7449468971)) (node (lf 48933972254741) (lf 1130534358689366042) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007277) (lf 101166076461092) (lf 2007277) (lf 2007277))) (node (node (lf 7969822186296669536392) (lf 8486457120597125791768) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1098979476296319140) (lf 9150611986836148224064) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610245066955) (lf 138000521297968) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162407) (lf 130854232637544) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 85769020735499) (lf 1597603) (lf 1597603)) (node (lf 3422855203) (lf 1080949679992946716) (lf 3422855203) (lf 3422855203)) (node (lf 55531042086981) (lf 9150621013826612281444) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 6493920523659648335884) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 139275) (lf 1008922871206674443) (lf 139275) (lf 139275)) (node (lf 101166882275464) (lf 9150422829054728552500) (lf 101166882275464) (lf 101166882275464)) (node (lf 130305886871693) (lf 138001058529300) (lf 130305886871693) (lf 130305886871693)) (node (lf 140753663541424) (lf 828753600833699860) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 99516071190675) (lf 9150287705672744402968) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416622125) (lf 8412697184591615311930) (lf 35737416622125) (lf 35737416622125)) (node (lf 135254830153938) (lf 134701181108260) (lf 135254830153938) (lf 135254830153938)) (node (lf 3162371) (lf 101166210482214) (lf 3162371) (lf 3162371))) (node (node (lf 120407194820755) (lf 8855464059666025971736) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711688377) (lf 8486484170782192386124) (lf 16711688377) (lf 16711688377)) (node (lf 14832804045) (lf 1130511271360757822) (lf 14832804045) (lf 14832804045)) (node (lf 3178821) (lf 1071975465952804952) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221568645) (lf 918833285130780679) (lf 13221568645) (lf 13221568645)) (node (lf 15235113123) (lf 7527136367765052981292) (lf 15235113123) (lf 15235113123)) (node (lf 15369674949) (lf 1130494775062216712) (lf 15369674949) (lf 15369674949)) (node (lf 1621361843598311524) (lf 8191048000041778364428) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1695879) (lf 119853881704459) (lf 1695879) (lf 1695879)) (node (lf 102266125508770) (lf 8855355988668131672116) (lf 102266125508770) (lf 102266125508770)) (node (lf 6375989319) (lf 1130488178931875862) (lf 6375989319) (lf 6375989319)) (node (lf 2056403) (lf 1071957876316946452) (lf 2056403) (lf 2056403))) (node (node (lf 7822230220957885309074) (lf 8264952076524132401176) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11879686289) (lf 1080966172667363386) (lf 11879686289) (lf 11879686289)) (node (lf 15101272277) (lf 134701315325990) (lf 15101272277) (lf 15101272277)) (node (lf 3178765) (lf 1071957877793341482) (lf 3178765) (lf 3178765))) (node (node (lf 14832345243) (lf 7527082315773431414812) (lf 14832345243) (lf 14832345243)) (node (lf 1126004372998078618) (lf 8265123246295321624660) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14967070927) (lf 16442327110) (lf 14967070927) (lf 14967070927)) (lf 3293521))) (node (node (node (lf 9739988966106397196292) (lf 1035930175722176523) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229436579) (lf 8043735273822407524396) (lf 125906229436579) (lf 125906229436579)) (node (lf 1605768) (lf 134699302060040) (lf 1605768) (lf 1605768)) (node (lf 1957999) (lf 7969759128750899150860) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 1117015860944044043) (lf 11879456905) (lf 11879456905)) (node (lf 130303739125901) (lf 8486511179185817124916) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107603027) (lf 1130534358420930582) (lf 6107603027) (lf 6107603027)) (node (lf 991320) (lf 7969759136447480545306) (lf 991320) (lf 991320))) (node (node (lf 10268893333) (lf 8265006119719660945432) (lf 10268893333) (lf 10268893333)) (node (lf 3959840803) (lf 8855392024062220468288) (lf 3959840803) (lf 3959840803)) (node (lf 16711950553) (lf 1130534359763107882) (lf 16711950553) (lf 16711950553)) (node (lf 3293461) (lf 8781560002974881234992) (lf 3293461) (lf 3293461))) (node (node (lf 1302679) (lf 8265006121918684200988) (lf 1302679) (lf 1302679)) (node (lf 106115691405471) (lf 8855473099850629562452) (lf 106115691405471) (lf 106115691405471)) (node (lf 6913040483) (lf 16442523728) (lf 6913040483) (lf 6913040483)) (lf 3285391)))) (node (node (node (node (lf 548883) (lf 810733703893778460) (lf 548883) (lf 548883)) (node (lf 12953264273) (lf 8412724189696705167388) (lf 12953264273) (lf 12953264273)) (node (lf 5033730115) (lf 8486529217773582450784) (lf 5033730115) (lf 5033730115)) (node (lf 125909316706469) (lf 6272586614173472079880) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 95118293082253) (lf 1008918475777507404) (lf 95118293082253) (lf 95118293082253)) (node (lf 11208532105) (lf 1035922479409578028) (lf 11208532105) (lf 11208532105)) (node (lf 119860459299010) (lf 137998105182220) (lf 119860459299010) (lf 119860459299010)) (node (lf 62129856913457) (lf 8781559983183671934988) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 29138736029715) (lf 1117024658043895920) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702699) (lf 8855301948771138011194) (lf 11879702699) (lf 11879702699)) (node (lf 48384216432660) (lf 1130500274499485732) (lf 48384216432660) (lf 48384216432660)) (node (lf 7449862207) (lf 855774096133701668) (lf 7449862207) (lf 7449862207))) (node (node (lf 50031738740763) (lf 8265123213309972791320) (lf 50031738740763) (lf 50031738740763)) (node (lf 1098979476296204436) (lf 1080969471202246720) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9224371956933029675210) (lf 138001461477438) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309863) (lf 999903577189695550) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 837764092583575563) (lf 1409359877) (lf 1409359877)) (node (lf 6644097059) (lf 7527082324569524437036) (lf 6644097059) (lf 6644097059)) (node (lf 11953940561512599404548) (lf 1080990361923174502) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 135805726941351) (lf 666609715362562060) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385035) (lf 1035944469373550603) (lf 385035) (lf 385035)) (node (lf 58827831877675) (lf 8265006135112823734324) (lf 58827831877675) (lf 58827831877675)) (node (lf 990904631520952460) (lf 134700107087892) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 679987) (lf 7453250299084138692628) (lf 679987) (lf 679987))) (node (node (lf 117110136283283) (lf 7822194189957278826520) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446929) (lf 9150566947541339553850) (lf 62126769446929) (lf 62126769446929)) (node (lf 135254830153878) (lf 1103478676869480486) (lf 135254830153878) (lf 135254830153878)) (node (lf 3252619) (lf 1071957877524906022) (lf 3252619) (lf 3252619))) (node (node (lf 981871590655615122) (lf 1080947480969691160) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1531963) (lf 1008918473831350348) (lf 1531963) (lf 1531963)) (node (lf 53332690034767) (lf 1103500668712976446) (lf 53332690034767) (lf 53332690034767)) (lf 3162439))) (node (node (node (lf 11074183301) (lf 1026919677798285323) (lf 11074183301) (lf 11074183301)) (node (lf 55528894275619) (lf 8412580083304722071596) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111747289221) (lf 134702523547656) (lf 117111747289221) (lf 117111747289221)) (node (lf 58830516477995) (lf 7453223273088327909388) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 927837191354318982) (lf 1117012563415990362) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 26941055131661) (lf 8412670159695316156468) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 1103478675795738646) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 747680008495218710) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 8855247886883911794712) (lf 1237015) (lf 1237015)) (node (lf 132503030833297) (lf 8043699256020504772672) (lf 132503030833297) (lf 132503030833297)) (node (lf 1843417) (lf 1103478677137915946) (lf 1843417) (lf 1843417)) (node (lf 3293453) (lf 8781505956480817807402) (lf 3293453) (lf 3293453))) (node (node (lf 10537312397) (lf 8412526031313100505116) (lf 10537312397) (lf 10537312397)) (node (lf 1564735) (lf 8855419056655101018196) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 16442523718) (lf 53332690018385) (lf 53332690018385)) (lf 3277145))) (node (node (node (lf 1122437) (lf 1080966172666970119) (lf 1122437) (lf 1122437)) (node (lf 12148056197) (lf 954857686116761644) (lf 12148056197) (lf 12148056197)) (node (lf 1663051) (lf 1130484879725854732) (lf 1663051) (lf 1663051)) (node (lf 62129856897071) (lf 7010555458514021908492) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1812111379) (lf 125351439925259) (lf 1812111379) (lf 1812111379)) (node (lf 792728653582860428) (lf 8486529193584326639668) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1745107) (lf 1103478676064174106) (lf 1745107) (lf 1745107)) (node (lf 1153058410315284664) (lf 7453340374375221149722) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12416393367) (lf 8855301930079440338968) (lf 12416393367) (lf 12416393367)) (node (lf 12550824099) (lf 8486484164185122619456) (lf 12550824099) (lf 12550824099)) (node (lf 52232909905995) (lf 1130507971886301232) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227927) (lf 8781623053369664536624) (lf 3227927) (lf 3227927))) (node (node (lf 12819095707) (lf 9150449837458353291292) (lf 12819095707) (lf 12819095707)) (node (lf 105565935485086) (lf 9150666041026793046100) (lf 105565935485086) (lf 105565935485086)) (node (lf 7181459523) (lf 134704670769240) (lf 7181459523) (lf 7181459523)) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 954848891969896476) (lf 1204357) (lf 1204357)) (node (lf 1008893188419813520) (lf 9150593952646429409308) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 13624713411) (lf 1035951066711900256) (lf 13624713411) (lf 13624713411)) (node (lf 1099004218327990436) (lf 101164197134344) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 112710479093893) (lf 1080976068271767563) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416589989) (lf 1116987273641803820) (lf 12416589989) (lf 12416589989)) (node (lf 44535388921869) (lf 1103464382010146836) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129789796400) (lf 6272631656766815633428) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 29139004497941) (lf 7084252369413516525592) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 918836585679126586) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834406036) (lf 134701180829732) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7382745150) (lf 8781532974780047196196) (lf 7382745150) (lf 7382745150))) (node (node (lf 85232590957989897477251082) (lf 9150566928849641881624) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4161159190) (lf 8265096220299510841420) (lf 4161159190) (lf 4161159190)) (node (lf 9224371956382669815962) (lf 138002266783818) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244331) (lf 1071964470836527172) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483134469) (lf 981879282806915083) (lf 2483134469) (lf 2483134469)) (node (lf 11208532131) (lf 8412526040109193527340) (lf 11208532131) (lf 11208532131)) (node (lf 14295802051) (lf 1103458883646619656) (lf 14295802051) (lf 14295802051)) (node (lf 135255434215590) (lf 8191020978444014092300) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 647215) (lf 1117009263874179079) (lf 647215) (lf 647215)) (node (lf 90068884532267570048622602) (lf 8855301945472603127860) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695823) (lf 137998642053140) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 7453277320681902964756) (lf 2007267) (lf 2007267))) (node (node (lf 117108257235077) (lf 8486276976612030644248) (lf 117108257235077) (lf 117108257235077)) (node (lf 11216124835161333661712) (lf 8855446063959214129210) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 53332287332377) (lf 1130507971215212582) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326211) (lf 909818391173873702) (lf 3326211) (lf 3326211))) (node (node (lf 1286173) (lf 7084324429206577840156) (lf 1286173) (lf 1286173)) (node (lf 34088820293658) (lf 1026932872340865100) (lf 34088820293658) (lf 34088820293658)) (node (lf 6376087631) (lf 1103512763341062206) (lf 6376087631) (lf 6376087631)) (lf 3293511))) (node (node (node (lf 73735) (lf 98963160465419) (lf 73735) (lf 73735)) (node (lf 10773132750418740527108) (lf 7822338316140471222316) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1468216364241534982) (lf 134699301781512) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 58830449360938) (lf 828753600296828940) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 5435957261) (lf 1026943867054456843) (lf 5435957261) (lf 5435957261)) (node (lf 26391299309580) (lf 9150539922645040398388) (lf 26391299309580) (lf 26391299309580)) (node (lf 62127843418129) (lf 1130507970141470742) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007253) (lf 101165136936982) (lf 2007253) (lf 2007253))) (node (node (lf 10671546515) (lf 8264979098121896673304) (lf 10671546515) (lf 10671546515)) (node (lf 132504104607889) (lf 918839884214009920) (lf 132504104607889) (lf 132504104607889)) (node (lf 1777817) (lf 1130511270018580522) (lf 1777817) (lf 1777817)) (node (lf 3244303) (lf 93465468338218) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 9150395794262824747036) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 1008922871877861460) (lf 4362592287) (lf 4362592287)) (node (lf 6510280784) (lf 134703731048522) (lf 6510280784) (lf 6510280784)) (lf 3318163))) (node (node (node (lf 221195) (lf 954868683179196480) (lf 221195) (lf 221195)) (node (lf 125906229502117) (lf 8412697176895033917484) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979639883) (lf 1130493675819008012) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960495) (lf 855785093665898508) (lf 7449960495) (lf 7449960495))) (node (node (lf 5570256915) (lf 1117018059967332363) (lf 5570256915) (lf 5570256915)) (node (lf 1062946280693858444) (lf 1035926877456089140) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1794259) (lf 1130511268944838682) (lf 1794259) (lf 1794259)) (node (lf 2056411) (lf 7453250307880231714852) (lf 2056411) (lf 2056411))) (node (node (lf 12416393365) (lf 8265060162915189489688) (lf 12416393365) (lf 12416393365)) (node (lf 29140480991253) (lf 8412724209487914467392) (lf 29140480991253) (lf 29140480991253)) (node (lf 51683154083914) (lf 1103492971191943216) (lf 51683154083914) (lf 51683154083914)) (node (lf 3195163) (lf 1071961177267748926) (lf 3195163) (lf 3195163))) (node (node (lf 14966841503) (lf 918820093004709916) (lf 14966841503) (lf 14966841503)) (node (lf 532542) (lf 8855446081551400173658) (lf 532542) (lf 532542)) (node (lf 15369789635) (lf 1130534363252768862) (lf 15369789635) (lf 15369789635)) (lf 864774700399067160))))) (node (node (node (node (node (lf 286725) (lf 1035911486239457304) (lf 286725) (lf 286725)) (node (lf 15101075615) (lf 8486457122796149047324) (lf 15101075615) (lf 15101075615)) (node (lf 12953575601) (lf 9150612001129799385178) (lf 12953575601) (lf 12953575601)) (node (lf 1876069) (lf 6124949611188743929864) (lf 1876069) (lf 1876069))) (node (node (lf 42333143932933) (lf 1026926274868150283) (lf 42333143932933) (lf 42333143932933)) (node (lf 10847144907794593103878) (lf 8412724198492798189612) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113813212455107) (lf 1130500272888872972) (lf 113813212455107) (lf 113813212455107)) (node (lf 131957436235950) (lf 855760899712466956) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10403111059) (lf 1117019160485757030) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 9150666023434607001652) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 1130525562596212762) (lf 1744981) (lf 1744981)) (node (lf 2105589) (lf 792723701350400036) (lf 2105589) (lf 2105589))) (node (node (lf 14563877001) (lf 8043735262827291246616) (lf 14563877001) (lf 14563877001)) (node (lf 101716973740197) (lf 8486529200181396406336) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610379350171) (lf 1103503966308384816) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178789) (lf 12348883024) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597575) (lf 1026906483658555403) (lf 1597575) (lf 1597575)) (node (lf 1335331) (lf 1035913683316555804) (lf 1335331) (lf 1335331)) (node (lf 1017928978064244931) (lf 9150666047623862812768) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 61029942616103) (lf 6051198665889813790732) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 918828891648401540) (lf 981901273039798283) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101166882275492) (lf 8412553066105004310580) (lf 101166882275492) (lf 101166882275492)) (node (lf 43985633050636) (lf 1130496974890811412) (lf 43985633050636) (lf 43985633050636)) (node (lf 1153054011731837104) (lf 7453223277486374420500) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 46732801187861) (lf 8486204919017992585240) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040583343) (lf 954865382698156090) (lf 16040583343) (lf 16040583343)) (node (lf 14967054487) (lf 1103500666968145956) (lf 14967054487) (lf 14967054487)) (node (lf 17248952513) (lf 882806693175001126) (lf 17248952513) (lf 17248952513))) (node (node (lf 120407060603027) (lf 9150593950447406153752) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416622745) (lf 9150539935839179931724) (lf 12416622745) (lf 12416622745)) (node (lf 15101305045) (lf 16443179112) (lf 15101305045) (lf 15101305045)) (node (lf 3309873) (lf 118754235842640) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9463472261) (lf 1116987274648551468) (lf 9463472261) (lf 9463472261)) (node (lf 12013854883) (lf 8043618180232095678508) (lf 12013854883) (lf 12013854883)) (node (lf 14295867589) (lf 1130488177992351752) (lf 14295867589) (lf 14295867589)) (node (lf 66528037642343) (lf 7010456379322219577356) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695889) (lf 1026940568519524363) (lf 1695889) (lf 1695889)) (node (lf 837765199746654370) (lf 8412634130898297126964) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5302214727) (lf 137998642249748) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 101165002522644) (lf 2023635) (lf 2023635))) (node (node (lf 117110136283269) (lf 7527082313574408159256) (lf 117110136283269) (lf 117110136283269)) (node (lf 16174686383) (lf 1035930175990972474) (lf 16174686383) (lf 16174686383)) (node (lf 1549304248486494232) (lf 137999850012710) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 3260681) (lf 101166478917674) (lf 3260681) (lf 3260681))) (node (node (lf 1946320908) (lf 774704904928591900) (lf 1946320908) (lf 1946320908)) (node (lf 105015911211163) (lf 1080976068272013388) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025195679) (lf 134703328591940) (lf 123710025195679) (lf 123710025195679)) (lf 3178833))) (node (node (node (lf 1237127) (lf 864793387331960843) (lf 1237127) (lf 1237127)) (node (lf 15369281699) (lf 918828889097732140) (lf 15369281699) (lf 15369281699)) (node (lf 14564237449) (lf 137997836746760) (lf 14564237449) (lf 14564237449)) (node (lf 15906676909) (lf 765688907164893196) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187981) (lf 123152416636939) (lf 1187981) (lf 1187981)) (node (lf 130304007577771) (lf 8855419039062914973748) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396716473473078771728) (lf 1130525562327777302) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2039929) (lf 765696603746287642) (lf 2039929) (lf 2039929))) (node (node (lf 48929945346057) (lf 7527136356769936703512) (lf 48929945346057) (lf 48929945346057)) (node (lf 3557187619) (lf 8412670166292385923136) (lf 3557187619) (lf 3557187619)) (node (lf 16711885013) (lf 1130525563669954602) (lf 16711885013) (lf 16711885013)) (node (lf 3195157) (lf 101166881767472) (lf 3195157) (lf 3195157))) (node (node (lf 6375596055) (lf 9150422815860589019164) (lf 6375596055) (lf 6375596055)) (node (lf 516143) (lf 8855464092651374805076) (lf 516143) (lf 516143)) (node (lf 17248821465) (lf 1130534361910591562) (lf 17248821465) (lf 17248821465)) (lf 3228009)))) (node (node (node (node (lf 286731) (lf 1116976278524854279) (lf 286731) (lf 286731)) (node (lf 12953297041) (lf 8412697168098940895260) (lf 12953297041) (lf 12953297041)) (node (lf 1153027620231119024) (lf 1080983764853407834) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 57181383442468) (lf 7453115184498247565320) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 81000834017446539126980612) (lf 1116998269764829248) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1035923583015338118) (lf 9150593961442522431532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981897982156300482) (lf 137998105100300) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 131407076245678) (lf 909804095912099852) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14161240211) (lf 136347495776263) (lf 14161240211) (lf 14161240211)) (node (lf 4228243495) (lf 8412580091001303466042) (lf 4228243495) (lf 4228243495)) (node (lf 48384216547396) (lf 1103475378200330276) (lf 48384216547396) (lf 48384216547396)) (node (lf 2007261) (lf 1071957877390688292) (lf 2007261) (lf 2007261))) (node (node (lf 1269787) (lf 954846691000483864) (lf 1269787) (lf 1269787)) (node (lf 1098979476296319124) (lf 1035933474525855808) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610245066907) (lf 1103512762401538096) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211559) (lf 882809985267433534) (lf 3211559) (lf 3211559)))) (node (node (node (lf 873787397950718084) (lf 1080949679992307723) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6644080675) (lf 1116978477548781596) (lf 6644080675) (lf 6644080675)) (node (lf 46734412128261) (lf 1080989262411546724) (lf 46734412128261) (lf 46734412128261)) (node (lf 495453140528414790) (lf 828743704692031500) (lf 495453140528414790) (lf 495453140528414790))) (node (node (lf 139271) (lf 1026937272333533268) (lf 139271) (lf 139271)) (node (lf 101166882259080) (lf 7527136372163099492404) (lf 101166882259080) (lf 101166882259080)) (node (lf 121509793800333) (lf 1103486372243030036) (lf 121509793800333) (lf 121509793800333)) (node (lf 140753663525040) (lf 6494019607249497178132) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 117108257235091) (lf 6641602569237720039448) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737416605713) (lf 8486484160886587736122) (lf 35737416605713) (lf 35737416605713)) (node (lf 122060287918230) (lf 137999715991588) (lf 122060287918230) (lf 122060287918230)) (node (lf 3187075) (lf 972878685722574886) (lf 3187075) (lf 3187075))) (node (node (lf 120409073901723) (lf 9150611964845915668504) (lf 120409073901723) (lf 120409073901723)) (node (lf 136902151184537) (lf 9150566957436944203852) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832803997) (lf 138001460543550) (lf 14832803997) (lf 14832803997)) (node (lf 3195205) (lf 1071978764487688286) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 954862086109429812) (lf 10000375941) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 7822284272944942678060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14295801989) (lf 1130496974085505032) (lf 14295801989) (lf 14295801989)) (node (lf 1621361844068098150) (lf 8781343810401557757964) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1433759) (lf 1080983766396960858) (lf 1433759) (lf 1433759)) (node (lf 102266259726498) (lf 9150503893848021368884) (lf 102266259726498) (lf 102266259726498)) (node (lf 7449731143) (lf 1130493676490096662) (lf 7449731143) (lf 7449731143)) (node (lf 2056371) (lf 7969849205141493235732) (lf 2056371) (lf 2056371))) (node (node (lf 7822230218758660702340) (lf 8412526029114077249560) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16174686381) (lf 1116994970223198266) (lf 16174686381) (lf 16174686381)) (node (lf 1777877) (lf 137999850209318) (lf 1777877) (lf 1777877)) (node (lf 3195149) (lf 7231979454286396899370) (lf 3195149) (lf 3195149))) (node (node (lf 86322065875085) (lf 7822230220953321111580) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126004372998013082) (lf 8412697198885266473044) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14967070879) (lf 16844980294) (lf 14967070879) (lf 14967070879)) (lf 3342673))) (node (node (node (lf 9739988966106397196292) (lf 102261695397895) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148121765) (lf 8265096202707324796972) (lf 12148121765) (lf 12148121765)) (node (lf 14497120392) (lf 137997836943368) (lf 14497120392) (lf 14497120392)) (node (lf 62129856929895) (lf 8191120057635816423436) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1450129) (lf 1035953267681312868) (lf 1450129) (lf 1450129)) (node (lf 97318390243469) (lf 1008905279691817012) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933395) (lf 1130493676758532122) (lf 5704933395) (lf 5704933395)) (node (lf 141303956299961) (lf 8191120065332397817882) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 84122774184073) (lf 8412580072309605793816) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550840499) (lf 9150539929242110165056) (lf 12550840499) (lf 12550840499)) (node (lf 15101272217) (lf 134702523875376) (lf 15101272217) (lf 15101272217)) (node (lf 3326229) (lf 972874282441506864) (lf 3326229) (lf 3326229))) (node (node (lf 1564831) (lf 8412580074508629049372) (lf 1564831) (lf 1564831)) (node (lf 105565935583406) (lf 9150621005030519259220) (lf 105565935583406) (lf 105565935583406)) (node (lf 7181475939) (lf 16845176912) (lf 7181475939) (lf 7181475939)) (lf 3309935)))) (node (node (node (node (lf 548899) (lf 810733698323546123) (lf 548899) (lf 548899)) (node (lf 15101075609) (lf 8486511165991677591580) (lf 15101075609) (lf 15101075609)) (node (lf 5570601027) (lf 1026943867457142880) (lf 5570601027) (lf 5570601027)) (node (lf 130307497435301) (lf 6493992579054663139336) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 112710479126669) (lf 1008918473160097803) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416589991) (lf 8855473077860397006892) (lf 12416589991) (lf 12416589991)) (node (lf 119860593516738) (lf 1130525561656688652) (lf 119860593516738) (lf 119860593516738)) (node (lf 62129856716849) (lf 76972793921548) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46730922074131) (lf 1117024657037197323) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879702695) (lf 9150449853951027707962) (lf 11879702695) (lf 11879702695)) (node (lf 117112149942421) (lf 134702523777060) (lf 117112149942421) (lf 117112149942421)) (node (lf 901214) (lf 8781505953182282924068) (lf 901214) (lf 901214))) (node (node (lf 50031738707987) (lf 8412697165899917639704) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228276263) (lf 1116998268758081600) (lf 4228276263) (lf 4228276263)) (node (lf 9224371956933029675162) (lf 134703329247300) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326247) (lf 104460584534078) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483101701) (lf 918828891043889196) (lf 2483101701) (lf 2483101701)) (node (lf 3422904355) (lf 7822230229749414133804) (lf 3422904355) (lf 3422904355)) (node (lf 11953940565910645915652) (lf 1117019159479009382) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 135255904018658) (lf 7453151215494289850380) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 647179) (lf 116557293109332) (lf 647179) (lf 647179)) (node (lf 58827831894059) (lf 8412580087702768582708) (lf 58827831894059) (lf 58827831894059)) (node (lf 1062970472097464460) (lf 137998641971220) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 6577340466) (lf 765693305882492948) (lf 6577340466) (lf 6577340466))) (node (node (lf 86321931657349) (lf 8043555118842196099096) (lf 86321931657349) (lf 86321931657349)) (node (lf 11215908654132681342992) (lf 8412724206189379584058) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 135254830104726) (lf 1130500274633703462) (lf 135254830104726) (lf 135254830104726)) (node (lf 3260675) (lf 7231979452087373643814) (lf 3260675) (lf 3260675))) (node (node (lf 981886983952629915) (lf 1116976278525526040) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 34638576115739) (lf 8855446073854818779212) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510338139) (lf 1130525565012131902) (lf 6510338139) (lf 6510338139)) (lf 3211591))) (node (node (node (lf 13221666949) (lf 1035926879402246196) (lf 13221666949) (lf 13221666949)) (node (lf 29140078338053) (lf 864785693569187884) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907840311429) (lf 138001058430984) (lf 125907840311429) (lf 125907840311429)) (node (lf 60480320979018) (lf 7969732107153134878732) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1187857) (lf 1117012562409111563) (lf 1187857) (lf 1187857)) (node (lf 24741897609229) (lf 8486457135990288580660) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 1130500273559961622) (lf 16040845519) (lf 16040845519)) (node (lf 9224480056518695862450) (lf 855785094336987158) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10256524826167014998022) (lf 9150395792063801491480) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953460881) (lf 8265060184905422045248) (lf 12953460881) (lf 12953460881)) (node (lf 16711950553) (lf 1130500274902138922) (lf 16711950553) (lf 16711950553)) (node (lf 3326221) (lf 909820588586516522) (lf 3326221) (lf 3326221))) (node (node (lf 14832345237) (lf 8486313007608072929308) (lf 14832345237) (lf 14832345237)) (node (lf 4362592315) (lf 9150566961834990714964) (lf 4362592315) (lf 4362592315)) (node (lf 53332622901328) (lf 16845176902) (lf 53332622901328) (lf 53332622901328)) (lf 3342681))) (node (node (node (lf 1187977) (lf 1080966172666970123) (lf 1187977) (lf 1187977)) (node (lf 15369412773) (lf 8855392013067104190508) (lf 15369412773) (lf 15369412773)) (node (lf 50032947060803) (lf 1130485979237498892) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584210991) (lf 7453277316283856453644) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570207763) (lf 1080989263955099748) (lf 5570207763) (lf 5570207763)) (node (lf 1062946280693907620) (lf 1026919678201331764) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698586323) (lf 1130500273828397082) (lf 14698586323) (lf 14698586323)) (node (lf 9445854497302812229816) (lf 828753601907441700) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 119307280507017) (lf 9150449835259330035736) (lf 119307280507017) (lf 119307280507017)) (node (lf 12550824083) (lf 981890278997311552) (lf 12550824083) (lf 12550824083)) (node (lf 52232909905947) (lf 1103489672657010736) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277079) (lf 909831590682116158) (lf 3277079) (lf 3277079))) (node (node (lf 14966579355) (lf 8265060165114212745244) (lf 14966579355) (lf 14966579355)) (node (lf 105015844126878) (lf 8412724223781565628506) (lf 105015844126878) (lf 105015844126878)) (node (lf 7181459491) (lf 1103512765085892696) (lf 7181459491) (lf 7181459491)) (lf 702645113813434392)))) (node (node (node (node (lf 1335429) (lf 954848888546885643) (lf 1335429) (lf 1335429)) (node (lf 1008911880251736216) (lf 8486529180390187106332) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 14161584323) (lf 8855473106447699329120) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 101164197216264) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112711552835717) (lf 1117004866834595916) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879620745) (lf 9150666019036560490540) (lf 11879620745) (lf 11879620745)) (node (lf 44535388872717) (lf 1130485979774369812) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129789599792) (lf 6493992585651732906004) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 46731190542357) (lf 7526974227183351070744) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 9150503897146556252218) (lf 12819226795) (lf 12819226795)) (node (lf 9002984002601856041108) (lf 137999715713060) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249018097) (lf 999889283538616356) (lf 17249018097) (lf 17249018097))) (node (node (lf 85232590957989897410068490) (lf 8412724187497681911832) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3355754518) (lf 8412670172889455689804) (lf 3355754518) (lf 3355754518)) (node (lf 15101305051) (lf 16443179088) (lf 15101305051) (lf 15101305051)) (node (lf 3309867) (lf 111057654333510) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 1008900883591462956) (lf 4630618117) (lf 4630618117)) (node (lf 11476967587) (lf 8486313016404165951532) (lf 11476967587) (lf 11476967587)) (node (lf 15369543875) (lf 1130480481410842632) (lf 15369543875) (lf 15369543875)) (node (lf 135255904018598) (lf 666609717644263436) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 81605370723245044590002182) (lf 1117009264881107028) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884532267569981440010) (lf 9150449850652492824628) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 1103500665894404116) (lf 5436465227) (lf 5436465227)) (node (lf 2007251) (lf 792714903646765076) (lf 2007251) (lf 2007251))) (node (node (lf 117110136316053) (lf 774702705905336344) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702701) (lf 9150593969139103825978) (lf 11879702701) (lf 11879702701)) (node (lf 66526426865689) (lf 134701315047462) (lf 66526426865689) (lf 66526426865689)) (node (lf 3350935) (lf 8781559997477323096102) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 7527046286976412385308) (lf 15944730714125) (lf 15944730714125)) (node (lf 34088820228122) (lf 8855464088253328293964) (lf 34088820228122) (lf 34088820228122)) (node (lf 6376087583) (lf 1130534361105285182) (lf 6376087583) (lf 6376087583)) (lf 3342663))) (node (node (node (lf 188423) (lf 1080962875676033076) (lf 188423) (lf 188423)) (node (lf 10773348923200854310916) (lf 8043699245025388494892) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027736546106338197510) (lf 137997836664840) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175177957) (lf 7453232280287582666764) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473609) (lf 1035951068658057312) (lf 3288473609) (lf 3288473609)) (node (lf 24741830492172) (lf 8265123228703135580212) (lf 24741830492172) (lf 24741830492172)) (node (lf 12396716473473078771788) (lf 137998776188950) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 2007221) (lf 828753601236353050) (lf 2007221) (lf 2007221))) (node (node (lf 711652314142883974) (lf 8412553050711841521688) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8855301943827497320592) (lf 8855355995265201438784) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16711884953) (lf 138000118366250) (lf 16711884953) (lf 16711884953)) (node (lf 3260687) (lf 1071950177185366058) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 8264979100320919928860) (lf 2080595991) (lf 2080595991)) (node (lf 532543) (lf 8855446078252865290324) (lf 532543) (lf 532543)) (node (lf 15101321437) (lf 138002265931850) (lf 15101321437) (lf 15101321437)) (lf 3342687))) (node (node (node (lf 352267) (lf 981890277923356679) (lf 352267) (lf 352267)) (node (lf 125905692565637) (lf 8486484153190006341676) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979607107) (lf 1130494775330652172) (lf 58829979607107) (lf 58829979607107)) (node (lf 110620845065368920025317422) (lf 909828289194442764) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10134659219) (lf 126452897759334) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 8855473082258443518004) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 137999044624410) (lf 1728707) (lf 1728707)) (node (lf 2056379) (lf 7969759141945038684196) (lf 2056379) (lf 2056379))) (node (node (lf 14563877013) (lf 8412634115505134338072) (lf 14563877013) (lf 14563877013)) (node (lf 3557179428) (lf 8486511185782886891584) (lf 3557179428) (lf 3557179428)) (node (lf 51683154083866) (lf 1130514568956166192) (lf 51683154083866) (lf 51683154083866)) (node (lf 3244315) (lf 130854232637510) (lf 3244315) (lf 3244315))) (node (node (lf 10671595673) (lf 9150503880653881835548) (lf 10671595673) (lf 10671595673)) (node (lf 4362584112) (lf 9150593986731289870426) (lf 4362584112) (lf 4362584112)) (node (lf 15369789603) (lf 134706147213416) (lf 15369789603) (lf 15369789603)) (lf 954846692946640920))))))
set_option maxRecDepth 524288 in
private def p44089 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x431c6ac90b71916427c67c9065215e0c7c6ac865321ba132c04090c7060e1c0c38086ab1b42038c34b90a2a2430b4c63e50dda162437288fc03500d9446e37e81df03ce33c46a590c9a19242126a7cd430c5a372a54bca972236353a88ec7f50e9d417682e83389a9f42c48328d410c4a353a88dca9720ca445631686271bad428e11880610dfe1bf460791150e5e1e84851833aa23333c43138d0aa22f038c6a351158eb21e6405f8195057d444e02880a2a22301fc030823121b60aec3c7910f8fea1e6a886c06121b542e618386fd0d2e440419982b5181201fc8728d471b9e341486d84cf21721e42869c6ff21a630d2806cd4318c6436c06f900ca21719c48615109817e0234883c7590fe61d32882c053014d440e02380a2a2031bfc3388b46a1ff1bfc37e8c0b1692064c51450fd8e0a437e023804903b52a5e54b90ed20c643ba86cc0330e7601c41438741002e1cbc3da845e952f07e483490d92162419486f90c6952b2a543388a96a1bf437c87dc0e301b6325287cc4cb099e372a85cc735032a43da39fc7bf017e1cfc3b1473b8f1a1e54397873b0e821ef485c50f78eba02fa87ad0b3060e1bfc37e90b519e6357c6b28c4f099e1a5c6058b49032a43ae05f87590eba1cbc39a87410f7242e685c8070a1b342c40fc906920ca431c86c90df21d543ce05f845f0eba43c63f887b8a1df0c7c6ac50ed83f241c2875c6ff20c60a9c6ac831f05d20b2a874d0db08be439e3ca87dd0f79437e87286c30d96190438187010d56437a872c06100c6350286fc07f060e1bfc37e90df098a1a5c61a8c0b16920ad419c87a10e5e1d643c680bf21b6065467850df9a8e373c86d84cf21bd4366858906521b2431a86fc7950e761ef423150d981c602bc18386ff21be43646b28d47063e438e1438227059d43868318da4a1bf02bc18390d921b643768318d3aa1b708c414350d9816602bc3ca873b0f7a118c8318d9aa1af18b486850d583aa086a869c2b51691434620c8464a19f18b422f50cd80520b3a865c31f059d432610985d0a18f1bfc1f784051ae1431634b86951bdd430e54b8679153542de03f82d501b642da860c08b066e1d3c3fa87a2a17f1fc43ba50bd972a19e45c850bb8e061c0435347a78e761e9a85cc00908bd42de183905f00be018c66f50b580fa01fc67950b381c6037c63350b1864642be37f90ad83de0fda855c1d520a942a63f98770a0ff017c83f50a780da02fc82cd0590e811e063f68780a14b1bfc12282cea1071bfc84150a387f20fba850c32307ed41de83b878ca13f072c842509d8fe61e3284dc7f50ef9426638186ff05f20bf418f9094a12f0bf484ac23f059d3f6624c86fd0952376c6e48df300c6130420990911bfa134c2e885d31fb1424e3f987b4a123130403181e3211f02fc3ae87350f721172846c77d21171fd43ad508983de1bfc843c319080e0fca842c6ff0dfa06da841c40307dd420637f81ef080a0fca83fc0f920fb02fc3ae87350eea055a83dc1f507e141e607f815e8f271ddc3f68792a0ef1fcc3a050758fea1d9a839d0571be541c637f83f6a0df1cec3ca506d8bde195a835c795017e1cec3b050698dfe1bf483050678dfe0c7c16550659b56418e37f840507dd418608381baa0bf0cdc82ec0bf20b71e8482cc7f30eb1415e07183370f421cbc3ac80bf0982376a82ac04f0145414e2668ddaa0a31bfc06480cb07ed413e37f80c3209b03141fb504b84ee40421f8c6ff0dfa06ea1f7c3f1019e0fba824c6dd088e16b428d50478dba154437b50458db2159c379504380ee11b2820c6b50afd40fe04b84baa07b0cac1fd503b8db21c7c3795039848600ba81ac6d909ea154481a503789da15fa81ac1450a3940ce36e84f50aa616bc09d851ca06301e4238502f8db21bca1aec6ff079a0f3c1ba82c886930d741a480d4a05b00a40158604a057093419082c8a0531b2c35e8fc8a04f0c7c16350258afa18343078417008a18c41149020a0470c74164502189da13cc80fc43300321eb43f9872ca03b1b6c30c87110a35406e1ef839a8483090411f83d0a0330f341e8823f202f0c7c16450138e16169c80950158e1616a4809c21f043a07bc2074fef89821a647f750118dbe0e841c6500f82da2f0e07f8148977f2efc5e186430c922f125e1cbcb0c8a2f0a5dfcbc1177e191c5dd46fb8e421bea806c3390f1a402e3f987a087a31bfc1e850098186031c2e85007818e034410e40018012001400084c108ba055c802c7bb20071fb43bb500186de0e327ffc1f10ba13ff6066802e8487090412186d69ff7134c24b4ff98dc61bca7fbc0eb03da05cc10d4ff58d4a1abc18d8ff389ae03527f8c5a9096d3fbe004800108ba3f542714fed8e461bea7f5c6e10df13fa625f84e49fcf03ac0f6817304393f960b68fe381fe052a7f0c5a90975089606080c90441087e11280c3043d3f7e2b686fa9fbb1b6437d4fdb81de0d7a7ecc45d1faf13847eac7b51fa71fcc3e3453586361a32297c5350d8e14ba7e8cc630af231aa7e7c6df04ee18822efc1f10436087439485df0e253f36140826d005d3f2e2a086ec9f9316c43894fc788f615f27e2c245058d3f0e23d865a9f831b3435f8fbf8cd216a43894fbd88f6160a7ddc10f03693ee627c84fb005d3ede2b489549f6b0dac7d9c3d707753ec6122831d051d) (q (ReplayFast.packedGroup 6 0x402e646807b1aea356c18082bb046208ac69e8d1b05263652697cd750dfa1bfc1fc81eb037606dc84f8029020206f46468cb100f6036c01d808b0e9e1fd43d1833705fe0c041678d5a94931bf436586c30e021c0c37f83df149234bc20783ad03d606ec0db909f0052084c17c82fd059e0a4c13980d3064218e42e883e30dfa1bfc5988b4f16762d045a385b70c8a37ea438cb8f19f60f7c1948b8f19f629244378cf7060a1c043818d2f081e21c467990b521020bdc67882a10462311c15d80df0f32402c19b487190de2e3c67d887106420f8c85250bb86ca0f02697c6ff1a5d42966868cf70e021c0c37f8d050d56333634b8b4c90e32e3c67d886f065242946788ccd10e14296852908199f61c0c52482f7052633e2524c6ff07c62922438c86f171e1c0485d840f075a0eac4384ccd83da0e646664871a10221bc67b8b8f19f60c1419487030dfe29244388b4f073233340af8029059e33cc17b911104e6342c3228b40a1772e3c67d86ff227242065c783e319f534be1f18b12971f21bc86390ef19ed21be194886f218e0ca443786ff07de100c67c486f90de0f8c697832b1b760fec36586bb053a1c0c30d9081052e1b0c52b8b89069e2e54321863d171d42061a583ad06b22a6c5488649153934be43783e31b2921be37f8a49069e0d2c589908921761bfc5a686bb0d961b0c3818297053a186c5a083df1b76190c31e8b46865321bc844832890df0ca489786bb0d9e1b2c38186ff10de33ec67c829d19de186c5a082591552404489c486f8dfe21bc89e86ff10e21bf459887050e060d141ac835703d62d340db909f01aa084c59d85b71b4a134c25b8da109b62c72437c32b0d761b2c38186ff053a186c5a0832d16260eb41d08359169e2aa46978b4c865b0f7c1fd4329a25e1bfc8408329065a35d4437913987be2c4a437c2d1228a355c8348cd71aea453c0f5913f07320a4c69b432da29e1bfc37e832d16260eb41d58b4f12c207ac0db82131f962cea196d14f07be0cbc19682d1228a41a437f887310de33746ad914d05a60b5469e8d1b191a08c41509139057e3164658879d2276058c3f8874500d9453e38086ff081e44f658990bb87be3652194ccf919ee44bc8408cfb0dfe0b4437e913d018a033c069832919de0b4c16c8cf318f20b34190801f1a1a028c38a8d070ba242ec5a6833104262c4a194d12f210233ec67b913d0dfe0b4414982a1188e037c8a48cf101a633ec67b83050dfe21cc4378cf3065208c415f879d0f361fc43fa87910f46436c1ef862306761a44342513d860a1bfc897887310de0b441658cf305a644f46778c470526037c6788d0b04620afc3ce879b0fe21fd43c887a321b60f7c3118627067634343488686a10344dc863908119f1453614982971a360b4c6ba514b9b62132c6df51458dfe45128a4c23f0599451e0fa83f6a28b0b341658029019e0fc28a1c36b0781450601c80709a5f09643248d2ea27f0ac4205909f1a22321c16b8d14877b0dac1de513d85460a8467b82d319dd41a60f99068a2731bf437f9138a2771bf437f8033006a323465891398202073c0dc5133899a130c6e750c7a26e1bfc0fa9133218e0fca89bc327226b0c6439750c783ea1bfc863834507ed44ce0fa86ff06561cbc898c32707ed44be1b583e3077942ae07390aa8ecf1d9c3fa8742a25b0d941de512b99e6194c681512989da1ada7e8cfd1188d449e380870309ae43a2892c6cb0d86448631e868ea23f135c2e8511b88320062877c32b0e021c0c397832720e20344874c6af0d1543560729102a0ab030c82a50d380ce07e40af50b98fe61e62688cd112242320a833c3f90675418e3f887909abb037c06d8c3e9a230b6416a8d10952f1fc43a24a9580c2447a39ac6531a851cbe39a90b120ca431c54b8d41099e334402f9117060e1bfc1f781ef215e0fe4069831f223634cc03f80bf0eb2351c39786970f420cea39aca9720ca431c18386fd00c22a5485780d3063e357424b802b082241ec39a8cdf19a6133c31690e88e6b42d403083071ab2366c67c8231099e18b40ef82870f221cd43ae8da1201b038c05f4d5d952a418c6ce4a9580c242e48318a9720ca431c18390b10e061c0436586c31aba0a843538639152a379434a862721020c7c6b090d320192a5615082510dfe44548338a9504de43145a48aff21470d941bf5067a22a43bc859830720ce1a5488082b51ad5419e85180611362434c33d8c4f1abe334c0b18ca721b207bc84084051906031486a4d5da172418c86390b120ca1c0c38086cb0d861a9c31c8d5d1a4234bc87786950c4e0bdc68890d31529357636586bb0e06186c154906721de0bdc6ae86950cde35ac1698a949abb430c16982d91abe320c6b5862d01ca011c61580a70c1612a46ae50ef8dfe1bf489250678e06353c8338a95216e0bda833c2d105a6419c6b050b98dfe0fbc85c8a9721dd449618f82cf005a125c891c0d107ed43be20290ef0dfe1b3436190dd87ee07f429b50b9a0c610146ce90b1080a42bc0699065218e1bf424b802b20f634ec36186cb0c821c0c38086ab060e366c3168c3521724442864cb8f0ce642f2851c6ff07560fba831d063214542de18f90aea1472a5c66d90af01a607bc37f83ef2146077c0f386fd19f243246d250a3952e42bc18f86ff07de0fe40f790650996) (ReplayFast.packedGroup 6 0xbfc19283270642352c6db8d670462078405f875b0fea1e6c15f8655072d0af62bb8deb23761bfc15e91891ace46ac0f091d8a35715dc6f091bb0dfe46ac8ec51d3897e017486851ab8d1e188c25f80e100fa017418580bf0eb61d743fa87f10efa1e6c3dc847f1ba6467602e845ea3131a2c8dd87010e061bfc16582cf004a03541aa86ae857b15dc6f08deb057a4622876c4031b490af62bb8dd30832031c25f80e1032e01f402e81e121da359c18580bf0eb21d6c3ae87f30fea1fc43e3879b0f72117c31186870d22138c24c847b0936127415e8dc5192e446e1689104a1db017437f9111059e352c11f830f231e34aa848c0df01b2321a828c0df099a18a48754577a0a20c9c17f80d30af21bf42bb8daf1b6236cc24b841123a915de828832506360bfc06985770af2078c0cb807d00ba1bf484890ed0926125c24c8411083a446c31186850d2246746c18dcf1b86037c26691aaa33b078c03e805d01c2130c8cdc0bf0eb21fcc8cbc7c709c5446e0f1807d2236360c6e780df099a43aa88dc1e300fa017407084c323aa465c6a050ed80ba377c6a180e1098608c405f906b0eb61fd43cd82bf0be60e5a828d1bb0e0a1bf438190ed233a43b4345911b0af246ec37f8db107e6466c8288348a1db446c2bc86c30d9a13548768536a23746ec38286fd0e06446c26a919d8926125c01391e0a237424418591e50af2078c0cb807d00ba470c6ef80f901c2130c05f87590eb61d743f987f50fe21d043e3877d0f361ee40cc91e71bbe0384063919d23a60ae2848c57903c601f437e9091223613540138496a3cb019c0cb91bb0e0a1bf4381911b0616479426a8493092e478606a841d23c212ea8f2c57903c601f402e8ddf01c2130c05f875d0fe21ee48f291e78d1e188c6e584c3234d479603e85791bbe03840f1805d098602fc3ae87f10f721d6c3fa879b0efa1d643f987c70e82031c6e5919d0572474c0cc91e3802a11728cec05d2339474e0de87050e060b448e980a30152014c25951d39bbe130c64880890b6e138288dc57903c601f484891dd23a6357a848cddf098647420cbc195032e42448f18327223636da8f1d1bb0dfe446c8ecc3f71b6d46961fb8db0a123469403e86fd23b2135424b841123c60bfc1938db3212236ba8f1c70323b21bf426a84930e0a125c20e84bb004e46ec06a91e181d2402a8ecd1a50af246ec37f91311b6146962bc86fd0dfe0ee48ec8025004e032c06682cf2349446e03e86ff0772359c888832123ba0b3c6a58de1044e08fc1878d2b006e37ac02e80e1097e02fc3ad87f50e62446c6e951df81d21aba876cdb1064e43b28ecc579077247646af8dcb23bb1bfc19082cf005a1bf426a8496a3b7188c83551d9877206548e9c4cd0af201f48dd87050dfa1c0c8e884d50926125c0168411083a12ec8e980e723aa03541908d64a3a3017437f8d611bbe444419080e123a1475e19082cea3ab01f4848c0e12121474e37f82ff060a035416780e91aad47461678d43047e0c3c690918f817e00dc8c751cfa22235928e6c3b9033d472e2628dcea393359c38a8d6ca38f1d8c05f51c5877208de3298236a387339c2bc8ce0a38312fc6f947338fe21cca8ded177237946fe02e9190a37b356c1868dbea37707b40f8917ea373126424951b780a6028a8dac16300dd46ce0b18156a363107424b51af80ba46aa8d6c32922563432242c653090945de1859176a35702fc3ac87f30e8201748a051a9899e13046f951a780ba118a8d2c4971ac108e654b87ca846f0afc2bd8239046e1ada23fc30b0772005400b819f08fe0afa875c05d21d5468e39f8462a34343e46ed84c71bcd467e3ac80bea33b001c038519b8e021c0c3575199a2f60c146ad5197846241aa82dd05b067546568ca8311062634f28cacd53061e36fa8c9cd31006e01c28c8c0bf231f1d643f9874100e1463631690da872f0e5c35b506ba0d60a1a8c5c6271b7546268578db6a30f08c41dc82d105712c2e37e86ff07c62c2a036c05d00d9461654b87a480e70174039406d806e01b28c1c6230d1d46066b691591a6145fe36186cd0a6d45f602e90a6a2f70c2c1808d74971f01745c7517980ba00e40375177862635b2829c41108b913462689052a2eb0f8c43351739aea0e6466b51718dfe0c648a3508b803202fc84587308f3f1f743cf50958dfe345484a8d56a2df0c6c347516ba2d634328acc23f22b145b60f0807d09d21f3c3d587630f0a02fc0cc84c522d70ee46b647b18fe21ec28b4c23f05f1459e07f90d2a2cb1eac3df51638dfe0b941655107a20e02fa846c3b9017e42340cc5161817e139c7e98758a2bf0c6c352515d9aae0ee46ba515b887e3f328acc6ff05c60b328abc6cb0d8618f28aac05d01b2022c0379153952e1d428a8c3b90571453e18c83f2a29b300423d8bbaa27f01fc15c513d87b20fea889c315059d444637f9058a18f1f3c852c7ab0ead1d563cf87dd0ea9420607482ef22254166122831d059d24a6494811d02462822494c98f024e24a25c7d05900dd2926276853f0a211d863b080be90e333ec8348cdc90df0d941c04329865221bc5c78a4910e1402e380870321d129265248d750dfa1bfc0f581bb036e427c0148101037a3234658807b01b600ec045874f0e9a1fd43f987a30f32402c16782ff06420ce46df86971b65))) (q (ReplayFast.packedGroup 6 0x357a0c8d193062607848f9819121da372c0f0807d1a8215ec189805d017e4694065806d8eb21fcc3d0874123761bfc6bd91f705a20b34014823f1a3e0e640368cdf02c2057a8fbc31306721a5c6e751a58dfe0b2c16782d1044e08fc8d251f581ce03528d2c75d0fe21e443ac87f30f0e0c4c02e8d1f006e09741438363234943b6189807d03c2017405f875d0fe21e443dc8c7d1a86353c143801708c931f603e805d09cb02fc3ae87f10f7244820c8c07d00ba02fc37f831522b2366c16582cf05a2089c0c88dcb0eb61fd439887590fe61d3403e805d1a3e323c01b84e4832301f402e80bf0eb61fd439887590fe61d3463e80371a42350c63f84190321348602e90ec98fb1d6c3fa87310eb21fcc3a6807d00ba348463e8419006606460c8808aa3e70c4c03e81e100ba02fc3ae87f10f7235846998d5f00ba435a8c9c1972326379c8e08d6d22220f548ca81e100fa017405f875d0fe21ee46ed91f1883247be02e845ca38b1d643f987411ada44446a991bb0dfe460418a806d059e058401280290732057c676519383c201f48dd86fd09ae17442e991c522220c943458d5f23da1a448c987b50fe61f1c2738d64a38b43848ea91c523db479c6e591eb897e373a8f3c4c70982377a8eac305061e34da8e2c4d703c201f402e80bf0eba1fc43dc87912326357c87183212305469e3808703064243a2871c05d0dfe35046af832121c5464e02e91d12243106422e50e189ae42de36586c309a30c6c890439781de03520cbc19709a20e5c85b90cf21c236da876c62d20d5433e867807d03c20ee487651638cf22d32876cdfd1ba6133c186805d017e1d643f9875d0fe21ee43ad87f50f361f1c6f590ed233a18946fd50ed861a1bf42088017092a0afc24c867109c542de0cb84d11bfa374c267807d1ace44446a583110c5a458c85b8db703c243b28b1c4d11ace037c8f383151b1143b68758dd2872f13441cb90cf81c237aa7ecc6411b8b18b45a34d9b862a458a1cbc4d11bc20e5c6db819709a21cbc8dd86ff063243b41f94397832e13446fe84cb00fa01740f08313017e1d6c3fa879b072e44448e28d66872f065c2688dfd099601f40f0805d062602fc3ad87f50f36352c1cb8d670ca60ee411882be872f13446a581971bfa132c03e81e100ba0c4c05f857b1b3636241cb86951bf518ae32886b6872f0c4c37f905d05a20b34113906b0c560e5a6cdc75b0fea1cc43ac87f30e9a134403e805d0dfe0c548b182cb059e325c1688227006613968f2808b08ee06460c8801889a3065c6e284e51b36433c26880e1216236ca268c4e5032e37146cd90cf1b7e0c3426881e300fa017405f87590eba1fcc3f887c70f7242c46d78fd91b65463602e86fd234e19bc271849908ba104424a50cf83c601f4867831723da1c548ea50cfa3d6433a89ac6251bdd433e185871509a2017405f87590fe61d040348ddb21d6188c147823d2325366e6e281971b36463486780df01c236cc18c8d82a19f065c6e28d9b231a1bf4069849708220bfc26881e300fa017405f875d0fe21ee489a81971b7e01746d790cf1a79463637e80d3092e104417f84d103c601f402e918d017e47ae07091e18e2a37ca8c6c7150eba1fc43dc84d100ba11746ed4d9ba3c2366c06f80e11b6642246c14d9b89ca065c8f08d9b23d6134403e81e31b7e0c3402e80bf0eba1fc43c8918d0e5e34f28f5c72f1b5d366e0cb84d100fa078c27291e11b7e0c3402e80bf0eba1fc43dc87590fe61f1c6e291eb23761bfc7ec8daf07e6100c6cd51eba3761bfc1fb8db2a3c3065c6e284e503c601f438a91e0a3d3107407484baa3c347540708df2a3ab0c2c268805d017e1d643ae87f30fe21f1c3dc8ddb09a237cc7ecc05d0dfa16dc22e84e10822126424a44e5a3761bfc7ec84e5222242846ad44e5832e3f646df84d103c601f48ea84e505fe0c7c18a8daf1a7a35d431690ff81be43aa272d1d5032e3f646df8dc523761bfc8f384e5232a0c1c18883f31a6e100c69d44e58dfa1bfc167802d092a126416582d10d861b2c32084d103c601f402e87010e0602fc3ac87f30e9a1f1c8f291e122c6028435585b723d243fc2728d470c5a373a8f4c6710ce644040c98a269b7f41946df51d59fb2356c85781971ada34cc1888d5f1b8a1bf40698497082247527eccfd901a60bfc8f4831523d647b606f80e11b0547ae0cb86fd1b8a125c20e84d103c601f402e80bf0eb21fcc3a08715228301748a08dc8a3d3371437e8fd901a6125c20882ff1abe47568ea8d649fb3065c8f38fd92222357c88884d100fa078c02e9177017e1d743f887b91ada469c3128d6aa3cf037c06c80e11aca360c8b18c949fb3065c1ea91951b8a13440f1807d00ba02fc3ac87f30e9a1c547ec51e58066023a8f0cc7f191e476631690ea9fb301f48dd86fd0dfe35b416582cf05a200b411f84951a6212647ec8037011e326a8d5c40b1b3946263128de49b8b065c2bc91891b8a44dc6d851a58c561ada8c4c579032e379c8dd86ff0e2a46926e2c5790aef1c546f341978dfa15dc0cb84d50926125c6e98499082210746e28039231237aa8c8ca970f39462603e805d01c213048c482ff064e36dc0f09190a3131304070868b0d1e1a4431184e31faa467215ec0df098e43aa0cbc5771bc215ec0cb807d00ba37ac07084bf057a) (q (ReplayFast.packedGroup 6 0x36bc6df8db10c5a10648e991d123c71edc8ecc7f50f851efe3df8c8f897a130426290b71bb51efe23f87bf216e465464751a9862a0352647c6fd237642dc03e81e100ba02fc3ae87f10f7237043ad87f50f861d643f987c70e8217442e98ddb09c2126464784931b95323e036807d235212742428c8f1b36357a6e0c05d21491efe0f0847f00fa017426b84d3232a02fc3ae87f10f721efc6a091f11a851efe03e81e100ba02fc3ad87f50f861e6c3ac87f30e82135c269806d0f7e372c6e091a909011efe03e81e100ba02fc3ae87f10f721d6c3fa877d00da1efc1dc91e3033d1efe03e81e100ba02fc8ec91c488ff1efc23f8daea30f130c6e9447f88fe1efc85b9186a40701f4187920180ba02fc3ac87f30e8201c4003906aa3ff1bfc16591fd86aa03528fdc0ef043911fe3df847f1b5d474624284811ab612746cd8c8c88ff1efc02e806d08fe461a8d1c0530149461e6e987151bb511fe0f084bd01a601f437f84d51b96350418780bf0eb21d6c3f987f50e9a1df43cd87c31b821204004847f1abe366c1658c8f05a2023a6e0c30f018e01f424c849b093a37046478d9b00a6357c8c380a68f7f01f402e84c10f7e42dc8ca91d11b6e078c8d151d18f7e42dc8ca84c100fa01740f091a3817e1d743f887b9214b11742318411083243d46a78de68f7f130403e805d0f7e36dc69e81e3214a36fc8ca862d23454296260806d00fa017426a8db1083242948e986291b7542963db87b90fea1fc43e1875d090202fc24e830918ff32346cd8d5a8f7f130403e805d03c21efc8ca84d9017e1d743f887b90eb61fd43be87590fe61f1c3a081e1018e1304036807d2376017437e845d0822002400a849500de066c24c8161037a13842e9821c8f7f13540f080d3098201f402e86ff23f202fc185830f23a234cc20c8d9b0596117463f82d10f7e127485291e4a3f301743ad875d0fea1fc43be87b908ba47de0f0806d00fa005420c819f07724742857c327215d47be19390e8a3d702fc3ac875d0fe61fc43a087b900de002422e51a58e021c0c8d251e78822106487a8ddea1f302fc3ac875d0fe61fc43a087b921f211728edc4c100ba44d417f83270642356c69e823123121174208841921ea36c28c4c7b50f7a1fcc3ee87c70f2a139c14386910c461a1289ac4c10d161a3c34881978c46065a880d0891b6543b6267805d21da104420c90f51a9e118a87ac6fd092d43b626791ee832f118c7ea84e680db01b40cb85b30e3540965a4867316993f663ae87f10f7247c25a4c6ff22022d2263ecb1d00fa017463e8d7f0d2e417258ec307062234da58dc05d00d6355c699862d21e902ce38287030106127425b86ff163a19e458d406d80da03846e7819700da03640708c9501be360c3a283b901ae46ec03586fd016617447f48fd9092612a42f0846a9fd301a418b80d48167065c26980b29fb342dc268cddf1be6194c2684745992a366c6b2445f9ada366c64d40b380da038406c80df0166065c02e81911bbe360c64a84191b36359411b87f50f6e44d422f42378f3608da268c6cb0d861bfc7ec8d4680db065c8dd86fd00da0c2c1dc84d109a617447f491890e8a449c6e787998e021c0c26291a51bb51d1637e819709a6125c20e8dc1237617442e984110926126423a85b300fa3504876866d1b9e08c401c805d00e21d043a187450fe61fd43f8878d0f321ebc3e58287057e10d427485f30c8640928c4cfe90dfa065c8dd84d109a6174403687010e06133c2608df31b860c9489390e89b871bf42698497083a1044015802700fa46ec02e8d471b8608c401c80710e821fcc396801901ea03e465e8ce302be05c46d051278dfa125c20e802709261c0c18b80d501d23f827f4c4d10dfa065c2698497237617442498499082201b4185807d03c2017405f87590fe61f1c3ae87f10f7247bc2e984e11b9d134626891e71b9613448f391ea89a301b418581e100fa017405f875b0fea1e6c2688fe9046e372a7f4c4d100da0c2c03e81e100ba02fc3ac87f30f8e065c8c48ddb224e3fa46e551278dfa46ec2e885d3064a449c18b8dcf0d161a442734fe98dfa065c8dd91890ba2174c036830b00fa078402e80bf0eb61fd43cd87590fe61f1c1dc8d4104620afc23d8ddb23961a143488fe91b9d472e02e91daa313135c6ed44d180da0c2c03e81e100ba02fc3ad87f50f36134411b807d03c2017405f875d0fe21ee43ac87f30e8246a48c4919ca353017487cc00900e108de1dc830b00fa08da6f2c051015513460cb87010e0613446f290f91bce135c8d2c32521d13796036830b00fa078402e80bf0eba1fc43c890f91a86436c3148de489a301b4185807d03c2017405f87590fe61f1c0cb91bb0dfa134418b90f91bce135c34585d10d22377c8c9c5d309cd13460cb86cb0d8643e46f384d709a143e6036830b00fa078402e80bf0eba1fc43dc875b0fea1e6c3be847f23dd064626b8df280db07840cb807d032201b468f91dd235243b68e58dda9a3f357c2608d6480db1bf42698497083a1044013802d07aa017437f8d1f222247741679195062a02fc3ac875d0fe61fc43a087b9228247bc0368d409a3f1bf48dd84d30ba2174c24b8411092612646af91ef0f6a1fcc3e384e11ac906468c990f923260c4c0f0807d00ba02fc3ae87f10f7206448888d6123e2) (ReplayFast.packedGroup 6 0x1a120cbc47f00da1bf436586c30e021c0c32a86ab032e42c48328641191e2c7469b862d090b19c4604419788fe1c0438186550d562c6c03691bb00ba1bf46e091111b9212140f091f71b7e174434b8c8f0ba6065a242c6551b8244448de806d08fe1c0438186ab1b922c6c03e805d0dfa02fc3ac875b0fe61fd43e387c320e236fc6ad8697090a138c8dc8db0a0e319546e09111237a01f402e80bf0eb61fd43be87590fe61f1c3a0806d08fe1c0438186ab1b922c6c8dd9071212b0ee47ec50718dfa35b434b84e70e2a174c2e88d669b8311fc38087030caa1aac58d806d00fa017436586c3232a190469080bf03c236fc6478d749a431d743f887b91b81323e34b8b1c8cab2c6c23f87010e0647bc23f8b1b234a46ec37e865503c247dc2e885d323b5195623f807d00ba19548bd90f88cab11fc32a8c8f23aa0c0c69e4c8f8caa2c6c03e805d017e31f48ee83212306323a63ec07d00ba02fc3ad87f50efa1d643f987a10e8201b46998d5b240201c431180050d0a067c34883d70675195623f8d751aae477432a4b1b88fe01b437e87010e062c6c8888c7d21621aac6e48d2103c247dc6df8d5b09a61a5c6d88653181d3486036847f1636444463e90b10e021c0c3558dc9237a01f402e86fd017e1d643ad875d0fe61fd43f887410efa1ee46908fd9077236fc34b8c0f0cf2118a7ecc06d00fa01749034dc98dfa1bfc8ae8d911662353e3388b329a431c0438186ab0dfa356c6ab8d6d0d2e303c38a86791ace474c2698d6098fb034c8dd86ff09ae446c06991bb0dfe0fdc26a847f00fa017463e917b017e1d743f887b900ba47e48908db098fb135458d91111b912c6e23f806d0d961b0c3808703219e1aac3208b1b03c236fc58e869720e235d258ec6fd181e19e46054b1b88fe433c397847f219e2c7458d82b100fa017405f86c30d96190438087030d56348463e8d4b1a7a354c26983b91fb2353c5a44d21856211fc58e8c7d1a7a1c546a94c7d80fa017405f875b0fea1df43ac87f30e8201b40c7920100e218b40028dbf22d6067a58ed195163a419258dc70308fe034c37f818f219e2c6c16582cf047e0bf4168802d00fa017405f87590eba1fcc3f887410f8e1ee4690909518fa47c46f350958dfa125424c84a909c61a5c8a04b1b8d861b2c32087010e061aac58d8d6c9a4334dc84a8d9104523482867c0d323761bfc26b90cf22370fdc8fb50cfa0e2433a880c07121e71d043f987b508b941c68dd80d320e1433e26a80d308fe01f402e86ff21e6433c167823f0caa34f46ba8d1b0606463a32ac47f00fa01748ea8654a1e7135406380d308fe01f402e917b017e1d6464787f30c461f1c343869109c647e424c8db11aea127424d905d191a446c6d650cf89aa372623f807d00ba355c6ad83050cab47e405f447fa37611fc32a8dc91b9e372425e84c7099a1bf46f58ddf224e17426e4c4bd0dfa130425f91870ba2449c6e546559b9219540f091008cab19546e48dce8cab11fc18b91bb0dfe0fdc6e4847f062e444403e805d0caa433c8de80bf1b66471403e847f22220c5c6e4865523c2433e02e868f1aca188c6d991e7061643ca32acdc908fe444403e805d0caa47348de80bf1b661d6c3fa87c31b92473423f911100da01f490290cf09a606442428ddea39b135c6f546559b9211fc888806d00ba19546d98dc923c1195603e86fd0dfe13546ef8db30caa359207dc3b901f547163ae87f10f721d6c3fa87c30efa11fc888806d00fa46ec02e86fd219e1744893845d238a00548e650cf80da01f46fe8d67219e12146f04dc988fe0c5c6e4806923760e5a6e4c47f062e46ec37f83f71b91121620c8484a35f07846d74dc99b9236bc23f911123e6372403686fd0e021c0c37f8ddb1abe0ee459886710d4a2cca6e4c47f1b9207848d74dc988fe44448f991bd00da01f402e80bf1b921d6c3fa87c3241236dc6df84d31b6210648e8520988fe44448f991bd00fa017405f875b0fea1df43ac87f30e82372403692050772481e0cf800500e148168888d6709a647163ae87f10f7244448f88d609b9347cc23f8dc9235f0a5c6ca4dc980fa017405f875b0fea1df43ac87f30e8216cc26c806d0dfa47141dc91af033a067c38a8dc9037a03c400280f5083a01bc665849502c2015c223814aa38b1c548e251f388fe4444036807d00ba1bf437f84d709aa47dc8f98daf1abe372c32ac3b9061603ee59880bf0caa1d6c3fa877d01f6067a8fbc1e103c636da8f9c07d00ba47dc05f91f3240a0c2c6ca520588fe44448f98d58a3ef47cc26a91f91b2947ce14b847e991f1d743f887b90eb61fd43be91d3233a47dc6d8447fa3761bfc843847f1b6611fc64784bd216e43b66e784cf1be5323e647847f23e6078403e805d216e465405f875d0fe21ee490290ed1b9d481602e90a51bb547ce03686fd0d961b0c37f80d309ae134c0c88dcf1a8e377c320862d18122cbc32983d90ce247cc5ba8c0b06a60b2a647c47f191e42dc9024c8f88fe323c902d1e11bd537be1dc8b3101fb067c32a80fb81fa03ec35b4c8f83c211fc03e805d09aa377c6a38dcf08320c3c05f875d0fe21ee423287bf8c5237ba23fcc8f0f7e34f423f806d23761bf490285d1216e174c6df8daf0dfa1b2c3618dc10c5a19043da8c090fe619c43e384e6a40b01b403e84d709a6)))) (q (q (ReplayFast.packedGroup 6 0x338c65e873582c62a520cec0fb09ae35ec03684d708fe325425e805d19ee340c67f83050102139207dc06d065246ec02e86fd0dfe067407d8cfb10e236fc0dd913b0056040465881630e6a01fc18686531b62125c25e84d3192a36dc0f390a68e6b03ec24283151ab503ee0ce91bb0e0a1bf4381873501f6444418b8d4f2112124c24b91e91fd103ee39a806d23761bf437f80fb19ce125c67f802b0375339e07d819d0e6a01b419491bb165e41a46a78315216242dc6b08397a0d201b41948653215d03ee0ce91950e6a01b48dd805d0dfa1bfc07d8497005a00ac20883f11a1a33c488c84cf08ca1ef43ee8795222601b402e90db19e503ee39a86fd237603ec2e8819d232a1b0c366839720d232de2aa8532872f4684036805d1a1a33c468190890c5a10648ac846519de1ef411487dd0f2a0a1a07dc19d0e6a01b48dd86fd01f6125c01583f1072d03ee36186cd01f6339c65b40fb833a4684036847f232a1cd48dd805d01c203ec6a78315239201fc69080be81f703848d0806d1a1a33c4681862d01f5353e37e86ff1a9d422603691ac996f01b468247358e6a32dc069806d065246ec37e86ff0322134c6828ddf0376194c01482cf1ac932de361873500da1b3465b473581a603340ce91bb0dfa1b2c36186ff0e6a433c59781bb00524222867c735165e35068348d410732337a866c06d065242bc85890b78ca6370a858cced0732354a857cd33212b0e646694b2f80da33fa39ac6c3033a2cbc39a80cd0dfa1bfc8dd81bb00521b2c06990898c6e0a3a39ac6ff01a61bf48dd81bb00520b3c834806d065235ec269873520e307946768ce118f3194c6694735a2ee01b4194907118f21cd4316839919d941c607084bd01f6370e63e8d429af741a48bf4c799ada18b46994b2f81c212f4036832900ba34341898b2f222242d489584d308fe02fc3ac875d0fe61fc43e387b923192cbe0368d0d0626038425e832919e218b4597912b0e8b134c3a24b2f80da01746cd90d918f11d1603683979a1a1c54683419d80da46ec37e86ff063632540ce8cfb0376008c1cb806d10e233ec37e86ff237606ec0808cb102c644ec02e84bd09aa36c46d78419165d06760ce8d7b06361d143454d7b833a42da3a2d1bb06b63fa20cec06d0d861b3426b8745033a32de6738d048e8b01b426b847f097a325418d805d0e8a01fc18580bf0eb21fcc3a08cb6833b01b426b84d50d861b340ce8d0319cf41a429b419d99ce444403684d708fe12f40668c95063646ec02e86fd0dfe067483481bb005203c4080828f0c46474c07d87bb06161fb46698ca70eee46ca0cecce7222201b426b847f097a031c64a831b19e60c2c0ce80fb0932126c24e862319fa31e43438053069e029a673c06d09aa35ec6a18ce71a0535ee03684d708fe12f418d91bb0dfa1bfc6bd81bb00520b3c6e1830b1fb30c3c6994dc38832020464a805d211d35ee03684d708fe12f464a8cf1061e03ec6afc6291a15353e0dd8023072d325603691bb01b2038464a909f1a0934968d98cbc996f01b48dd805d0dfa1bfc67f90690376337c0808cb71a3f00d48da4ce7a0d231f61cc8ce0965f43cc03747bfa1261d02242c06d23761bf437f8cfb090a356a3a2c06d23761bf437f8cff1abe121686681ba88ff07940f48ce720d2341a0cec08100ba03ec05f86230eb21a1c3f98691232d03ee02e80810e7e474a036c0fb01be03846c1908900d9065e69e8dbf0dfa1b2c36186411b5e18b4604406d81f6038406c80df00da360c6d987450772065c14b8da0832f373c37e86cb0d861bfc6a387bf0c7a2cba07dc485033a03ec6e7847f032e12f48d280fb098e13346ef8dc31bd52c2e1ef8b0a833b0674242c19701f643b20cec19708fe347c25e91a6832f11fc0cb872f215e065e07d8db3033a065c07d847f00da0ee437f86fd16621c0438186ab1a9e37ca0cec485222203ec6b2419781f635ec03e805d032e11fc2429111233202fc3ad87f50f361df48e78db301f611fc036807d0772067c0ce801301ea06f415c82d105aa0b4c65e8c951a4a469402a80c70145121624280fb1b9d1cd639a8d52890b03ec63e847f00da12126e0c7151a95121636186cb0c821bf438087031a8e1aac6f9862d090a302a63ec0fb18fa373a6bdc1e11b6531f663e847f22f603ec03e805d1a8e36cc11881e10f7e41aa63ec19701f61bfc6a38d651b660c3c19082cb03c20b447ec419788fe360c07dc47f0e021c0c07d84bd09821e6435784c1098a376c25e91570d0903ee23f80fb0e5e11fc380870301f61aac0cb806d0dfa1bfc63e8d7b222236bc6e0869716660ee46af4dc181f635ec88891bd00fa01740cb8daf03c202fc3ad87f50efa1d643f98741031e37026bdcc7d08fe1c0438180fb0d56065c0368d7a9fb301f402e8dc987be417a6e0d16b1fb135ee36586c31bb619046474c7d88fe065c6bd4b1b8e2a362207dd1bb0dfe44c40cb847f00da01f402e86fd0dfe2c6c63e9111234a466426b84d523ee372c6d780fb1abd31f60cb91af032e36bc23f87010e061abc03e805d032e2c6c18280bf0eb61fd43be87590fe61d0484a819716363704345832118f9370603e805d01a6135c8fb8d411b5e0c3c05f87590eba1fcc3f887a10f22370431186870d220f7c19d4dc19a82017486d90e2963711fc6bd46558d5e) (q (ReplayFast.packedGroup 6 0x3b407e91ad03c236c469e8d5b1b7e194c3208daf032e18b40ca8b4681fb03f467d90e108fd03f687091f681db01b407680fd235a137c2688dc307721dc437f879907320a8c66d44d189a231623cccd530ca60f7c69d840b16251dc60368c4d0732311226fc0ed215e356a07ec0ed01f913461518d9481fb1b0c36690e10a6d03b685a877101fa46b43e1879901da019c38286bb0d961b0c38087030d9a19040b98b8f04463fdc3da85d3037a43f414f861b08d21a940af802b01e203fc28e845b093213441dc88711b6113468d090e509a206643bf877d0fe21fd43dc87c9214a137c6eb86931bb52e3e0768067165f0d1406a4a95868e03523e1c0fd0ee21e640b980c709b21724111840b06b2367436186cb0c821f0c438cd3d1b6636fc6dd91150ca61a4c61a47c38dfe0ee46d58653204913462688dce8aef15dc6f0479980da1b2c36186ff189a31646318c710772194c3208dc518bd03f6033831b01de0354077831b00da1b2c36186cd09ae03f4623852d0f321ed207ec4d701de01b436186cd0f8603f4635852d0f6a102c6d247c381de01b436186cd18c614b48d587b582e61dde2aa822281fb12f4077831b0ee21dac85a86cb0d8615e407e87f50f6e1f643bb81730b82174c111879986b21e3631e86868eef439425e806d2242317a07ec57909ae12f407787050e021f0c07e81730eee36cc6d784190902126424e849b191a36b402380a708ce0d2c2f482228eef1df42bc86fd0dfe37ba07ec79b0efa15e40368c4d18b208c41dc80fc8eeb03b406a40fd81fa0afa3b8c06d189e0a8c6ac476b8ed60c2c1848d3c8ed73f646ad4655988e0a8c67c44858af236921cbc5791615067615c80130462067c6a185791a9503ee3f6876a80db01b489b86ff23760fdc036c06d2376017437e86ff01f6067467d8d7510e241a40dd8d21005200ac0788101072e36c424b849501a612f426a84d30932121416791bd1b7e36dc03f81e70eea02fa1cbc06d033a21c467d86fd0dfe46ec0dd81011962058c07d8d2122760ca404083971a7a44446ad8cbd0ca636fc32a917d03ce36dc3a2c4d7234919562638dae872f0204036819d10e233ec37e86ff237606ec0808cb102c642140de80fb1a4244ec54a87430fea1d3c6d9909f191a1274046419d81f601b402e86fd033a0e5c8888cbd0eee195405880bb08fe134c87a84931fd2104424c906919ee33fc686845d1a0a1ed47e987948cab1bf403691bb0d861bfc36686550ee233fa32ac6fd23761b0c37f86cd0f1a19543a2477580ba1d643ae87f30fe21f1c3ba87951a4a338a3cac69709c51d16036805d0e891e36036805d20d21d1667b90b51a1a037c26780bf0eba1fc43dc874520a643d23bbc4d523490e5e0ce806d00ba0e5c05880bb08fe134c87a8fe9082210748348cfd19fe00e4880439780da0e5c6a08cfe872f03ec0ce86fd23761b0c37f86cd072e1dc68348655837600ac24b84d30a6d0e5e8ea839700da01746868cf719e2446426780df24021cec0078286872f01b48dd805d09aa477487a802b083a0fc467e8cf719fe33c4679803901be01c43a087f30f1a357c86d419d80da0ca40ce8397222242248349071033a0e5c88890890dfa1bfc8dd81bb020203ec690906922ee195402e877119c232e46b0803502c601fc5c780bf097a1e646ef4771833a0e5c88890890dfa1bfc8dd81bb020203ec690906922ee017404087710f2a02fa3b8c06d065244443bb805d0eb21fcc3a087710ca6347c65347718eb21fcc3a0805d1a3e332a1cbc655165e41a41cb81e519bd0e5e32a8b2f20d2370c0ce919501f6195459783970ee21e5626591c08ee3451469090690ee2020402e82d11b911dc666b83991a6d0e5e8348397216119560ce80fb00da0ca432a9111211241a4690907122ee422437e86ff237606ec08080f120d24684036832900ba1dc404080bf0eba1fc43ba87770f2a194c8d98cca8f2b01748d98ca68eef31e4676477180ba35846708cb900fe058c83e47359afe355c3298d908cab03ec0ce91950caa1bf437f91bb037600a436190690d9a1cd46a7819d01f646546bd86548e6b1bfc06982cf2199195636186cb0c82468403687010e0634346818cf10c5a195435583e587ca2d2232ac62d010201b487f8cf6833b03ec0ce91a50e6a067459790691fd203ec0ce8735165e41a48dd8d210dfa1bfc0dd810120160c8407891d500ba19546998cd1194a350c03f816302ae1dc43bb87f30fda1d043af8c95017d19560ce80fb0e021c0c32a819d0dfa46ec07d8735165e41a469086ff03760404805832123aa0174311909521b601fc118879523961f743a48c7d192b12fc64a4735833a03ec8d2819d19ce41a47f480fb1a42449419087351b853fa603691bb0dfa1b0c366847f1a9f17442f085329a4346ec84f90908e6b1064263808123aa1bf437f91bb03760404078906900ba02fc3ac875b0eba1fcc3fa87f10e821cc43ba87351a4233448d98ca49a431bf437f91bb03760404078906900ba08c400c80350732327a39ac6fd0dfe46ec0dd810120d2329c66987351a65339e0ce80fb00da340c8d28419098e03ec0368cf7060a037c6789125064233cc1188ce70dfa46ec2e885d300da017422e91891a09339e0368cf101020c1423f8d0720a2342a65ed17b2332355a64acc951a8e) (ReplayFast.packedGroup 6 0x19046d78c8f0c5a06545a4419d80da31641508d1b04520c0c030918b20d503f669e8d7500da316407e81f11b66067468d82a11b29067637e84d70ba2174c07184bf060601841148daf0832462422e40fd9a7a01f48fb8db7099236546ba806d18b20a8468d82290606018438087031b66038c835862301fa0c840ce40fd9aea038c68d8d5b05a603f482e419186421a3a07ec6991b7502fe03e80b300da07848ea80fd072e07c40c88c631a8635fc6f38ddf00c213140718697017e1d643f987a10f8e089c3cd823781d6464c1114227a0ce35fa0c8c0fd01661c0438183970d5607c40c887990572089c1ef82370dfe0f8c58a42378d2e3682113c0b301fa0e5c0f881910f320ae426587010e061aac8ea81e100fa01b437f83b7044e313488b8d4701d6061434b82230ba6139c3e787ab0ec61ccc1ec8874844f01f40f080b323aa03f41cb87010e061aac0c881f10f32132c11b82b9076e1aec36786cb0d861cd407581850542086c1118639218a1784379822703aa0e4c1d9422780c2078403e87030dfe0bf416690c3044e0cbc88a906a8e6b018426590b3017e1d743f887b900da01842658734876f1b2c3618639218a42f215cc3b71ae108de05980fd072e07c40c88799057208dc6ac80ed8dfe0ee407642378e021c0c35581f10f32117c0758065099647540f0807d0e0a1b3c36586c3030a0a8410d822305ee093c0de90fd0ba618e486290bd163a430c1978d11014e1264259843b21ca00bc05f80f10eb645b43fa82371ac91e668ea81e100fa36446a98df300c212fc07180bf0eb21fcc3e38dab01c601b463880eb030a088c70085d30af71a6427341918e021c0c35591d503c201f436586c3081e06441db8639218a1bfc1f19163169115de05f869720b50ede38087030d5601b435d86cb0d86314c69b8d830542345431c861b1b1a189c3498b4918562c741db860909bf15ec35b445f80da1bfc6278c670772194c666419187f21bf40f8806d18e236446a98df301d60a8425f80e31a621e643da8c9b05a20b4c8818d6d042606442e8439781fa15dc22f80fd01660e5c26f87151a961b2c36187010e061a9c31c8dfb0d2a189c85e83d916910e5e1cb8dfc88bf03f42bb87010166103c07e845f148a370452286cb0d861c0438186a70c721c546fd862707c62d22522c4df07f247540f0807d00da31c46a9818500c20e6467681ed00da31c403286ff02be00a416682d120e51e6669880db05b21ed226fcb1b1b21117e059806d09be117c62644df816603f426f879890e30b4c52347b59aa6018482f478d8c1630aa39ad0d718bd064603086ff01a6064416582d120ad1956030828685731bfc39a915d227103f605980fd06421b2c36187010e061abc3c6419d8d5e1a1a07ec0b323aa078403e80fd1a863584030823107720ae432a83b91a8601846bf91d503c201f46f0819d0fea1d6c3be8dde8f3706146ce477d81c6130c05f419d80da318c075807d0efa1e6c0ce82d1220642ac0de87b519710ae66b08d7f19220b5406d82b90f361fd43ad80bf1bbe13046e5475f8ebe02fa07ec0b301fa21c432a845f88be352a438c0b301fa137c32ac4d70ca91cce25f900c8cab1b2c36187010e061abc31e868489bf01848ea81e109be19541dc823108be37ac25f887088bf137c02380eb0e0a1b0c38186cd0af21ccc15082f708bd21c6075807d1b12038c05f875b0fea1df43cd82b905a2440c85581bd19861ed607a81988cab011c07591d503c201f43818d571ace359407184c90af202fc399875905421fcc17b87c7014e35ac24c869909c5137e38286fd0e061bfc17c84b709be0ee43da86551b0637ac16a8579148d1ed638182f90dfa1bfc6438c970af2291c68882a10e671c042078b0a8cab1bf437f849d148a2c6416a85791b11137e37e86ff1906359c6b285790f69117e05384b308ce14b207ed1d503c201f40368c4d18ce313c629806101c612fc1dc8231017e1d6c3fa877d0f360ae416882d505a630fc62580512156039c62180a301ea06f40cc40ed8ca644e2059c0b303e245fc0f680b3816601b432a40b381da0ac40598c7f22b2346c01e8d3d00c203f48a58dbf1b6201f437f8315059e089c6d784190c5a117c66e80f900321cc43fa87b721a1117e0368c5901da1bfc18a82cf004a00a43e140b383c201f407e80ed10e2370c6cd9159062a1bfc16582d1059e01f40f084df0d861b2c32090e5044e0ac422f80b3054634ea059c39919c631dc1f180b288bf01f46768df308be46046ed80f90e65137e8d090e509bd21c607e91a121ca1bfc0768315059e00a401282cb05a2366c8ac84df0f8705cc0af479980da31c438a8c6a81fb1bfc0768315059e01b436186cd0f86135c07e8799188d03f607687c309ae1bfc18a82cf00da1b0c36680fd18b21e663cc85368f871bfc18a82cf004a47fc34540fd80fa03f407683150dfe0b2c16882cf1b36456487290e123da137c3cc8dc321c2439403e8d9b0dfe0c54167822705960b448ac87c301f221c42bc834b161521c66f58dd31a56325c399c419007a127406e808f00321ccc3a847c38e061c1425b86fd0dfe470c6718c770f6b12741f18b1889bf01b426f8c628f3300a401286c30d9a057c0bb852c89bf01b46268c67189630fc187803d093a03740cbd107011d03b636586c30dfe))) (q (ReplayFast.packedGroup 6 0x35265ec1fd192d32e60a5815302060e32658c54f194f13d48244ca58826117264fc655002e119264dc4d718e1325e1938ff2992b185436b4c8f893e0232646c6291d25322e0ab8c87a0061cda63fc36507750bce179871298fb00a41414c79826209940174c778a1a04a2438c2d110e131c6193868c98df07f458c4c6b8eaa022a633c3b50331318e121828298bf00dc0384c598dbe1b641d94c578c521fd48864c5388261192627c0ff02bd31360ef80f902ad312e0148109071e0a0a623ca9700e5311685f8156988746440384c3f81161d445c7ca9700e12d26210841f0dad2c7602882f30962029a58dc1e30f652c6619383f4962b1c7c7ee4b0b8cca291e22484b28f3b09743c5879c948b036c01e82d90fe521d62fe802e90e306f405143e5809e07541f247f5a1ce11923f9c07b2181065e03d81968fe3018483547ef89e240823f6c0e30f290af604082bc8e77018c39d47eb80fe45423f4c0e109c11f9e2d9917e8fc301ec8aa47df81c63fba3eec6d91ff11f5e2d890148fab16bc80947d38dfe40623e7c4c123391f1603d91e48f871b647ef407180ba01c2037c05d00dd066603e8198811f01ec04742bb80fe0aea0cdc07d0335067e03e819e88c3018c230408b80f6022a241c08109051176031845c88cb018c232446380c6118a0abc05f02ad12060408480811b01ec04647c189b6128215fc07f057d117e36c845e865f05d419747b98fe21f9a3dac7f10fa51e2e3f8878a8ed31fc43b447b38fe6467a396c7f30e591ebe3f987c08f571eac3f547a38f561f7a3d0c7ab0fad1e6e3d587ce8f331eac3d945f98fba17e23c8c7dd0fdd1e263ee87e88efb1fb43ea47318fea1cc23bdc7f50f5d1cf63fa87888bf31f842fc40198e7a006239cc73900311cde39b80188e631cc400c472d8e5a00623b8c5af20691dae37190468df71b6437d47638db23faa3aec6d91fd9186e36d861a87231b7c1c843938dbe0e4a147c069051d0f3637f83cc8a3b1b7428e45978dfa165a2ccc6fd0b31166e37e859a8b2b1bf42ca415f80ce057a30cc6db0c31188636d86208c3b1b6c30e461f8db6187a291c6dd0a45147e36e851e8a371b7428d45218dba14821c7c6df071d0e5636f8394871b1b7c1c646f58db21bd237cc6d90df11bde36c86f687a71bfc1e943cf8dfe0f3a1e5c6ff0795167637e859c81db11d4076475b82e2459a3acc6e120751d3e36f90008e8b01a47d8406d80da31c239ac06d18c51cce0368c528de701b462744d180da31ba265c06703da05d40af448583da019c0b6907887cb039c05280a3043a0f9410d447f80ce07b43e1447d8cd20bda22fc55b1ff10f963948fbe876f19a4259439783e2178410e42b98ba213f42cd42878e16103a076c0b322e202cc18c86ff07ee03441f786fd0d961b0c07682b906b21a2c6078639050e419215cc0ed05720ca2076c0b3210633e405983190dfe0fdc06883ef0d961b0c15c83590d1603b215cc0b306321bfc1fb81fd21061212143c6731811089e3d587c481db18e48328671163902fe3f9877a816702fc6ce80b3017e3652059c0b303d642140e4909f0102063c83480bf06521c04113840f05722c2c23e847b01da444465e8cdb00be079414382951a2234646568c8b0082036c0cb4287844e02fc6b840ed816641a407680bf844e02cc834806d017e318c6d88ce105360e646a140bfa0d21aec367870301020e5c14d82a1017e07ac84f80eb030a421417e81bd039245141c9876b050e0edc68883e507f2084c69780810dfa079487d905f097a13242e883991a950f9635d86c30e02088c1d9856d0de50ede8b98d36850f02fc6688cd719d6333c63b8c9f1a2208a406d803b01161d443a787f10fea1e2c3c887a304be0a1c3218338872f01b462c82b9810207ac84281c9037a427c834806d18a631146ae8c3f18860c1402f81e500760ae4045874f0fea1d6c3998c66857301b416882d5228a313a113c06d044e0a5c14c8c56846f00ac22d4227816601b4268906901da0a8c3b840ed81da336a07ec06d18ad03b61cc8d3a817f017c0308cd0816701b405980bf188e0a6c67c40bf816601b407680b322221c0438180fd044e08dc14d8295081e0bdc6ce82b90e8a02fa15cc3b90dfa1bfc6b88da50af2291c1698d18846f089c1dc80fd01664444036823705720e5c1498c56872f01b462986fd0e061bfc62582f710e10cbe03481ed02bd0ae603687451fa108de0368c5318c61c043818c710d56117a113c0b3222201b4627829b1ab103f6059829901f906760f680d4832b00b422d40fd80da0a5c62b40ed98b20a6c6ca40bf81da36aa059c7010e0602cc05f8cfb1a0633dc8ea808101fa341425f80e3032a1aac67c8d0d19e201840368c470d961b0c1508cef0c72342c114862707ca41aa0caccf70dfa341407184bf03e233c40308cfb23aa135c2e885d319fe106489a845d064246241188cf281fb02fc6818081016633ec68380fd0e2a343207ecd07226633ec23f8cf100c2475467b806d188e1c043818d0501c61df43ac87f30f8e03f467c8185054233bc3578d0b04521a6483582370c46033c34340fd99f611fc67b80611a0e1df43ac87f30f42038c1fc833b0d32342a05fc0b30e021c0c03e80bf1b6234f46ba80fd1b7e452c6d986ab01c606540ce8d94832b36fc69e86cb0d86) (q (ReplayFast.packedGroup 6 0x28417c51bb887e11440174237803a08da8dcc3df07f946d602980aaa36713ac35b51af9e423cac3298f34a35b09bc17a51ab84de0e528d3c079055d46862f986b6a33f0dac8cec3e3226146663918fdd8ab63f728cbc7230de9465619582e0a32709641c1505b87c6416a8c8c42d0c19463e216850ea31b197c389518b8b6212da8c4c3590d5d461e3368718a3071574298518182460e028bfc127070145f62b0851aa2f70d8c8bbc11d070145ce1b18380a2e3044c0ed516d8dca14ca781c5a70a9a21b273ac2d705a639d2729ce5305aa3c0a8b5c5ef0c1d458e29e90e0a2bb11ec32e515989da14f48abc1230a21455615a83c0a2a70ebc7ee4d43898e350a8a8c2b50cb1452e1b591308bf317e439c514789da45062db8fc6a2771b7c38951398b6e15fa89bc4fd0b3544d632486e89d03136c0448e808def1b8c2af87230ded44ce33c8718a2630ad41dd512b8e0e1c04125c24b049a1b5a893c6d7049a0f42892c07f06021d82890c491092e446e2d18db6a2330c3c0f490f6a22f08a412e511581d20b94053510383ea0f1c0d9510181de429a87fc0ef21fb07c406a50fb862a0b8c87cc23f058d43ce741803b1d95435e3248612a1a3191c3755089a1a20ecc86b81ef0436088c1f7855507ea0c7c1e881c9211211c2876c0d307e9439e033852ea1cb16ac2a68d5b89ea356a871c5ef0c2143862768510a1b7127424d8e32a1b30cc41fd50d786de0fba868c1ef0446433e37190849a6334c422e508985420e4c84450cd81ce38e269ec4c11a7a118a862c033093a02323aac2d50ea9430e02a814e8eab022c3aa913ea183031411150bd83be03e40cc50858aae421266fc49d19bd42de2768fc6a16b174c2704c77808631da859c31f01a91d9e286806f0ece04a2858c10d037542be3988742a14f07bc06a50a5880a427e0f780c507e9425601a806ea0fb017c83e4c4583be31143bf8198a1230164017508d84560b5c89f508987661b8c842c721205d0aee180822b05a60aea841c4cf0c4a119283cc697067541de0fa83c707e541ce1e39026a0e30224253506b8cb2419e1ea82b10795419617880e9014d416e15a86711ea9415e0eb8712a0a7126c2eb50518bda183a823c3a9071d40d61d6875ca04b04e41c7501984de0e32806c3a7071d242639187129203169c38948e18b4e146a0a9c101036505360a9801d029920a63388718901301ec404882900fa070a464c4490c31202646488e110122424390901920192326040807d1202373c46450218a3640763688618a033240446488091212374c2ab88e0a02b13dc8245013863e0fd26afc4f70a3524162a88fe89203169437e808100fe24046af8dfb1209357e40489090db21c7c6af8712a01b1b8c404902f1211402e38f8712a00301ec03f8ff984b20b7a7f9c6b30c213fbe32f86ae9fdb0d8c1bf4feb8b6e17627f4c5a109ee1472404c809120123c621684a4901320244784fdf89ee14827ecc3d9077d367603d807f1b3909f613e83929fa7028425d48b58352076a42cc72706b21a9a404cda51012238442c86ed0a7622d47e8c44d1b1b13d428f480990b236346d28fbf116a359441486ed041a14fc4044fbf889a148a6fec53f0dd937ce39485e89bc303bc2f481f11fe936263928712911316cc38b486d89ea147242cc86d1192044c03e808100f635642c181c5116a1ad442c882890db21b46fe8d8890db13f46f088e10226167c03e807b038a20a46f9886d111206a438d85b30b2d37f6040807f1bf93ec629c85e89c0319243754dfd920237ee338865a91130f542cf86fd03520f3436087130e520f7c4444df380fa44ba6f7c5a51bbd37866f088b51bd714ec3764de78bfa18626f0c11300fa01ec6f081c51051378609d8fcb1011377e0d485969bb7113480e4dd78bfe00ba6e9c07d0102373e2db85809b9715746e4c07908e5371603e80811ab10fce18f83f29b871c9c3894859828a0e0442c4dc18286148243ac5ff10e936fe27b85949b7706a46dbc4fd0b2d36ce040807f0cb536c61a191fc9b5f1ae43894dad8a9a17a26d5c211040603526d2c5390dd936860a283929b3b0cc416e4d9b824e07126cac2770719363603e80810b3e169c6c64d918db61c4a6c6c8b51ab223226c4cd5f1209360e1908d7f847e0b22478cd7111e135ee040807b1ad535d61d0874e9ae3020403f8d5c9adb0d2c2074d6b89b6128a6b2c07d00f6070a6afc08100fe197c47889011abb17bc32e4d5b828a14726acc4ed0b05355e18f83c7228d354e03087bd21e241bc87b800f0ca9353e2d1859a9a97124c24b841d1fc1351e88e87b69a8710646a0c4651a7b1efc038474da1521d3269bc0391a67037c0384d318f7e01ba697ce950c5a3a32695c04701493496083847e9a43173427e85949a3f07cc08381b29a3719a425c4d198b1e3eea68ac0c7018a1a2a33fc6930c4a19fa688c4fd0b3e170c2ca4d0b820207ac0e481b29a0f15542f44d0583de088a67ec6050dad33ee20580ef2156075402782f105de029465c85ad0dba33aa67cc5af0e2533de18c835e99df01fc185908c99db41dc32a4ceb881a1c4a673c4f50a35338e0fc83f499c300cc24f8cdf80de33768a9808c99b707ec0af4cd7869643520cec067033933462f68610999f0364019806e999b0c3487b4ccb877207840cc4cc387da) (ReplayFast.packedGroup 6 0x4aec4044e778c5a1cea6cec855107639dc0738d9ca58b1ac42c14d9d907a36744308499015201f4040807f258a072c77452c58932029c00f902305920c5424c80a7008e014415452c38352166273bc8551076218424c8e77018e0394248841d08d939de43084991d16441473b80a6a5831c4495fc1a92567165c773c6d507a13a2e6ce883d80f601fc41e4ce78a9e339a70ac07d00fe42ea69bc0c5018e0b2447ac02d0921003e41d885500f601fc007883d921a20f432f8ff911e9003e42a883b25663854007808100fe01ec73488611b3a126469b80e920ca441473bc04708d934de03f80810e121ab6356866d0cb5003e42a883b25663674811800f19db0314164823f06b618ee07582a8801f215441d8d9d20463854959865f001e02d4040807b1dce397c31d8e77257e08fc14182c91d26012c02c83211c1e3a2c74a8d370c4e33b231dc07b0102408c72f86a1062a3a4c74a82c90c4e093431d8808a57f01ec040807d1c9607dc15480650d524ae626b832101a93b9e81188610932029c00f804700a20b2418a82a89c2b215441d88611b3a12640568011000602dc03e808100f601fc2698491092600b401084250b224ae47228ee7014e039470a80710e82424c23292bb8be6197295cc07d00f6408c16682c9018a0c7c19080a7079a393c7248e430d924ade316864110114ace4308d9d0932210e421866b010201ec03f82df094a197412884290bd618726cec6670cc621066b888f8907b243433188409077215495d900100fa20ec430807b1af6239c10981c3105920ee80085b310c201f4040807b10764adc6bd84a50b02239c214842d119a155495988b890774afc80085b310c201f4040807b1b3a4ae46bd84a50b02239c214842d107a20ec2a692b2a57f400444552bb90aa400443092bb1af6239a95ec6c907954aee38887091a0d4ae642092b78cce23d244ec1a925352186040807f10c2197c3328899913637ec44e486190c2226433088f911ea4006040807f1bf5218680092b70cd2218295bcd71108121866b8889a90bb153c28d4855a56e218432f885d1ae2215295bc08100fe37ec42e52b58dc24732959c4f711c147ae2ae852e9a6347ac00180111a614ac62058220a55f1b4c31e52ad81be1cea955c36f07991a2626a83210d111cee003873aa553135c953c1fd0ba14a96324864718514a8e21690e2a543169c28e47e180661f82009c10f0025325e03280e5192d34ae0728d2aa53f012407f816f02954a76543842d14dd4a6e27b859682a707dc0a952998dae2d2494bc603005d4a5629d86e8a5271c9c3555291882a126c240528f87a20fda811c24520454a36087859303754a2e022860b08694a2626985910ba1434e08390d2a4a316ac3929250a50f1b9431b4687847a0a3a342c68501a61a1a8b0c30501c61a648b0528580fa03e40ef908a8e7f01f403181e30e7e3292941c21d23ce086a940c3630d6d2006400853b24322042905c62d241549fe0e580a48807100c357527d8f1e195293dc1131e0544fe2c881b4a24b1afc35c85368f3f44fc3cf91249cbf01ec0408e5ea4f3019c29780cd01923fa42e8527781e6055a93ac1e702ad445e16c8303148a49d41fc87510f16445c1bd83b2a4eb0b64045527386621002938c5a3096d49be03f82310e6149b62d7886ca4d701a4934c6e50c79499e011801b02a215940a4526585b2023a844c4052111498e32f91ca8f4717043d187789f6b0ad47da462f8ce618ba930c06724bf1b443628536a4bb19cc92dc3df0e31496636a92578d9214da92ac2310fe1494e12c8384a21b0c24886524980d24922928c6630e25493e011801b0dbe1b740a742358b5a339a119c23504661ada006c7bb21e2400c87b800d02ad49362fd861aa4971b443628532a493019415452478dbe3f22922c6e52441490e39391e88c7f18fc362863aa48316b4436523f8022119291ec6e5242548ee3348fd2a47303340138d40a46f1064240507f83be41fa91ac4ed0a1d48ce423886304b223ea6a0c6610921001e00b80071a8148c632f8618a45f168c89d522d8e82424c22e4d479a8e0232915c6670e2548a637191cca44f048c28a522580ca11c2911c6e32441487e8c28338a433487c371855b019a032403392190ba1488603384f50a65487e033921d8ab614ba90dc6730e2d486627e8532a42f0f7c38d481586560aa23fbc8150fed48563338620a42701a4908c5fb0c79483e3a387bb08ba0024037473b8e761952906c22924170c4432a5209829e05242d7851a971f13845c787ca8f07031c062868e8eab12a42c7c41d091d004e2c781ba800b0ee416a87830332001400987548f071e0c3c0879f0ea61fac003808aa40f028c7e480a6a40b15e40cf475586021d52900c0e70396028a8ffc4ff084a1b5a8fec0c1083a015c01751f980ae116c28c84708d531aa438486aca3ef168c2448d20a3e713548f8c4250921207640e91ef124a048c50251ef823a049c4c5481d929e275408f8ad48fef1fdc3ff81270ff520568f78815024620728f7c11f023a213a8f6c089038d47a637f8712a3cf1ca438951e58ace41228f0c6b30705476e2f7860ca3ab07bc85951d1a3861ac432b51cf8d62142c30851cd875a465a8e5c5fb0c3147262f6860ca38b0dcc09a8392a38716dc2be51c18cde17cc32b51bd8cd2))))) (q (q (q (ReplayFast.packedGroup 6 0xe12979cd5d1bf63062978cc17184a4bbe7008c22a5130ac423a9288a5db357432e8bd9142a4bae359917e91b723946ae88da992b42ec59d40b790be325405b52e98bd61972973c6c50c314b960938384a5c70f641fe52dda1762d028a1d0a122862aa296cc2730c4149be6ae8dfb17cd43ee6ae8dfb11ed425e29d91349a3f1bac5824c958b26063c2d1848b0dfa0ac423a84bb25b24b4c68f90fb192a1b1484b926f05624b5656d8dfb15b143ee0c782b1247248ec6ae90bb1645347e96c92d30912168c25d859309161bf468f92d51929425e84b86a921f6186a84bc6a30642425a96ac6c5258309cc30d51538d621972895c27305f93256383912b059e032c18a802f05fa043464a4d1f8b261bf468f92c125c6454a4f0d0bb13c14b0668f92d320b21c1c89592d5059e0c5496e92c10e554b8e1a792dd85fa08fc16790e986421aa268fc47521d21c9c68f818f25b94b860f581b2a5bf42ec5a752dd88520ac496e92df13c94b7629c852ea1d30ac439390e8a5b3168c25d848b056206c416192dd0b4612ec22492d8a5bf049c28a52d9858606c42d184bb031e122c1588475089600bc96c92db104b20946ae882aa5bb11d4224844b005e22be45b8d5d115d4b6e09381c0a5b3214c6ae885aa5831c7c88c863e816f4b0496880b6a5af0c8435352d584960b3c30280cb0dae043401752d3803e007416780cf03654b4606280c3059e00a40d952cf82020542966c24d0c3502de244885f258202da4f2c9e5240d4b1e850913fa27e2aea961c34f0d5d02de9618315016d4b0e88182fd047e0b3c0678221043a0eac20740b7859e009405b52c190be164c2d1848909161bf40d882c30e26492493c802f256f12ec02c92b1869a0bf2924c6b923b9217e0c785a30912122c15880830952027c04c885f249249e4958912f15494ac69588d9b25214ac685d8b20a52342ec4ef528995d635745775279858206bc06a524990a2208c6cd88aa90bf0ba4041885f0c42063c1588475249235740e18a04a4df48ec932d0bb1bf62ca2924c1c31411440e18f910303ea008c06a523ba1762c9a91ccad51aba2b6242fc2e90c42217a902c67915fd217e041920510bd488e288920f8d6a0e024f2d0bb1bf62792903d0bb13c548160c782b108ea48146cd90bb13c635744f05205831e0ac423a82c1035e03549028d9b1aba2092902cd9b105547760338536a2330c84345485f85ca020c2c9818f0dfa0ac423a885f005206c416783210d5244640e18dfb13b547466fd8abca233070c4ec50a18cba1acc2f783c1154d217e17282b108ea428488c87070d52217c017824b21d2454e371872aa1d31c8c874485f90b637ec42f513f9fb22aa288cc7130d561b64158847521d3446429d9110a1430b94174832121d21c1c85051198dda44465838dfb1609440629d853d12ad42863479249005e1b941254b8f81c22e3a002c305000941e637f920698f309d463c4cef83c233ba625c0ff18951fce06d87f2a0871354890473f899a1cfa7e2c6450dd539d6070920e9ca739d47294e8b81c641e2733c061223134f60708d3c8cff133c33f47ed898a1fb2732c0ef2561398601e92649cbf01849374e498ce24742707c1e32409323e06e8c8e9b770c648804c4581f231126cec7250d5d34de33086ae99c3037467047eb86161faa3f3c1550fcd34be2d3917c9a331694961489d8b422272686c4bf2521340e0fb928899ff07dc89f4cf39e0649e2678c5b1247533b60fc90a0991b190c82848618b4a36ea42ac55f22a51f1606c87c4837301f40408d0319fe01fc679911119e2477468686cb0d864ada0dbc6fd0dfe06e401581b701a2125c0fa80b290870dbc1e5401383ee004a420c55124451f0e39087c28def0ebc37b483d83ee346241dc31d1f891ab63318661016a1ab406380a9014e4b0401084948d5b198c33080b5092612449608021015502d669b92cb014d003e41d885510c2126441e800f1086199c420400f9b3a01f403d80810d5a392c03f8e69001e3a4433190231cbe02d406982cb078e3a2464687151d293236040807b0d023a4c40486291d1902d66ce86ad016a01ec6ce807f01021ab47348663204633b205ac07b01023a3403d807f010239a433190231cbe020403d80b51c1e01946468d2f0c7e2022646c07d00f60204725807f1cd20c8405bc1eb01a902d605680b7016a020403d8c8d0e751ab642a883b107a218424c8e8b0d5a210a721c493092213dc704c41d0a411ab642a886109321ab40638491083a410a356c8551076003c7458d9d10c21264388807b00fe39847218e091b3a01fc03d807d0e2221544308499001e20ec7458e611c86391491c883d0e12124c0d180d5068e020403f86ac9c8701f403d90231bbe034c26a82c9059600b412684950352165c7218e4f1c921b1c95b4ddf8926124401684231bbe0b32730d2c710aa367403d807f10c2126473080211c121242730cd9d00f601fc42a883b1d16218424c8e651c13135473392cd1c12398415186a8a59b02b400192cd00e1399603d807f00fa391432f8711092612442c9802d005610741418e651ca211b403c8e710292182c715852110394b3600880b724594b2e00f802125930b240698490a58f215441d8e8b204620f49648321258d4b26811886109320b24016849109aa4b1e040807f0c7e) (q (ReplayFast.packedGroup 6 0x2b840c989d4a5fb2aa457289d92477064c6ac5111859e00b424b4c0995a24c0456c415b858243ec97e815b056211d46049111247637ec8689305a61e2faa91dcdfb17e5444689a82b108ea2fc495d930717d93f062ac852c9813444416090fb00b64bf40ad9135056211d49828fc11bf61b6c37f930d260e3024276923b0a22049c50c8a27262f16dc90d523b8a7648ea604cbfb181214ec32386e89f831b6c37f84751f824c3498793172576481c60f4fc18dfe4c2461185a923ce3f02982c2b108ea4c146fd9319a5ee28ba983c5fb250d4c1623a8c3b25ab4aec9878c38a22343ec158847525aa11d415890fb25fa016c0ad91110db61bfc982930d260d4c3e22491caa60f37ec9838af0a60b11d415891110db61bfc982930d8b52479c37685390a5e11247fb846aa5ff07cc08381b4a5e310a48e552919bd6285a89cc2510c3d425e29c851091ff107430c43c19bd62b620add2fd21f60b0402d82b108ea425c1e087070e52056c6fd930f115e4c646ae926f180a049c52488ff1359056e84b8fc125fe4bc437f930d1c0244e4601929114921b244d585590a5e056c0ac83f5036a0f32948cc03149226ac2ac852f0a5a056c948530d8b52304451784ed024e14442898539085214bc25d846b03da02640b99282a5ff2c147008af69f832c0c5f88c0f25ba30ec52489b511ff1564297815b02b2338c0da83cd0daa1b2429643c18562425c2d486ff1f821c4c35c83c111fe37ec158926f05624c640938d5d23ba4384602513589aa1a2a47fd3211f824c3447f9135144219248ee86e8a26b3f0409392ff23ba44d247fcc11145e13b409388fea61b303c96e92ff89da23fe8ee85108783425c7e083c1160a477447f5097a63a4c3484b52f3a5fe4bca84bd09726432fc4978cbf31c022f9284bd2f126124c84517909714414c86093931f0a76438489ad13518054c7e9038c10a63b0f045828af716062bbc84b8ad8a63735746f58a24a6333574511530f9aba2be297ed2fd018e0344987845ea62f4aec605531588924b62989c18f07994c462fd92dea61f1c843918220a61b4bcc97f926ea61717b4321860ca613481c6075307a40e2b9a895c34b22554c165778ad9240e2b92981c18704394c0656d8e4915a54bfe6fd8d5d240e301297ec05b092e108c97dc6e30ab614b297cc745054d4bae15682e305554b7e3708636a5634ac42af92d2a5bb28b40938bf0a5a7108c01586e325a3057c29b52058ce2481287dd29321f54b361a786aaa58f00bc1bb92b78a021b5a958c6e30a5a4a4636a8fbb25214a4e26a834f0d514a461fa83cca4f3049c091891ca1f70d3c87d5267a4ce309289cc127144143ee02d90fb05d244e2933c5b7182143ee02d849721f6108c01382c105fa026406a91d503da495c1e652658b6e485a924cbdd24774bdc50c520789da470a8eec5390a594746071919aa1f70d3c87d513f8e3e1aba89cc497083a44e2805c6d9201544e625d870b0d5d440e08f8a48a1f7016c24b83c9084a108c37f86af0e0e1b5c35486e50321364627691389a631c9c660c3530d5d278626a929280b7278402d4c95863e36aa5a6c53b0a29278624584890b4602844308b4d03b6165c2828c9505fa08fc02a89e0992b325418a80ef059e46a400f81ff029d2d3643084890916069c0d180a1169a0bf464a834d2351325601280cb059d2d3611f827113c1242636c89089557033c111405b8b46016c6db49e58ce21c5a1e0cd5d0781278616780cb005d242e63f89e291ff2c0c89a8af6915f35746fd8c329047049c28843c18cb619c457c40b788ae09fc30f405b856211d40c780b700b61ca43928721078222bc47f92651046279247fc2b111fe09cc48582fd062a4b34167490b8952188247fd2df11fe380496e48ffa1762d32457c475056244fc8e88dfb05622aaa1e0c2c30362122402d87250e42168c245847507820ac403288af1aba37ec47b88f3889211b2457c065122222bc22488db8aaa11aa457c90b1c0223ca411c1270cba1acc1c04355889612ea02dc82300b64b4c96786fd0b4611d4158818f09123254968910322320d5438948259462049c5fa43558db620946ae89e106aa049c9324825a40e0d54093923a86ab330465787151991016e41185a30912122c37e82b108ea1c4c02d911906aa0b0c0d885a307810d5636d801b115e4b3c46d405b91fe1bf42d18713058606c44118489091617a402d80c101320d54017405b8db606bc1e382b108ea49e410d805b00ca01a493388af02c220940938cc1195e328c65a8c41197607a418784cd01c234c247fc6fd0b461c4c35c8593091208648ee927891b701a435e86b90c821b6c87d8825121623fc09386731991208e0c785a30dfa0ac423a882311b636449634aab9fb22aaa8a1c6730e31325696881eb036600a401182cf23524b5a46dc4750562168c37e91e710461b6c0c7914290bf0d4c94948238b26168c244848b0dfa06c4161871324920f0693c802f01324ada05bc18f056211d442f80b710460f0464a9291217619749758b20878311d41588aa515de197435983c09047122c46d92b110a2208c45592f7824e45ca958c2c30362168c017928988ae12ea46dc2c30362168c244848b056211d494488db24f200bc1aa92f317ba286409392b086ab0d5425d805905f94ac695892f584a2) (ReplayFast.packedGroup 6 0x22cc9c652c18e3e4b0a415d35726564d3c9609389263220ac961539187aa0fea415d32b26ae4b044159388a71f37ac50c538da3761864310842504fe00ba973c25106fd20ae161870b26f64d3c6db818f0b2620ac376853923764b9c296538ba70607029c4cb050db64dfc9ac5387855e4e1669582fca707063c6db53818bf6186c30c827f083a3ff4248537f8e4a167c8f452c1a5824d5a9bec4d50d554b0615884750cba17ac960537b8a0a06c42cb537988ea35729abcd3126ad4dde39386aea6eb4bdc51053738a724dc627e8b42a6df3f1457e536795ee4aec57a5357856211d427e935726be35749b392fb17e54d9e37686eb0a72191429686e517d54d7e5f292bb17c6197432d86e50bd619b429692df0a721bb45f4535789fa4d5c16082b126564d3c23a935f1aba4d9c29c852d0a5e1b2435c86e319c60f342c591e90e4a4da4216936d145e14ec50c536d824e4dae9078512a6d32f2429d8bb4a6cf4bec9b2cd5d26ca10b428a81270dda28ba9b2c6ed17914d7e27e935705820ac4995934f08ea4d7c29c852d0a5e1b2435c86e30dca338c1e6858b23d21c949b28c310a76305a9b2d2bb185a4d8e6f58c14a6bf4bec9af93618dda30c29afc65d0d62143c2888429024e20749ad935d8ab211a29add31b14294d5e37f93572016162497d5357a6ae1c942cf8d06a6af11d4158935324724d5c9accdeb15dd4d5e32d865d1aba19b42f585f3250e2bd29aac6d507994d4e57d8d5d16094d46234804d08e14d3e37f85a50352165c95986bf0a0a108c1618dc323d2124439280c701a23ff404d81db026e088a9a6c4d50d1d4d2e13982f6a6874d2c9a153498cda41b2876d32b21da034424b842300b64d249a5c1f503f2495e92b83d0a693034424b842326870f2c1e786c903e614da876c05b26564d0c87683cf16320fd41a186a8a1db016c9959343036a00ac1bb849721da0f2a9a1c6ff0e4e0d4c17b82f913c212ac17984970d8200ac1e883cb03ea06d2995c05b0b464acc0d78d312656032c9a1934787ea0f2a9a2c34f05f14d0e2d192b300ce164c92b482ba5b620aa995c05b0912168c95981af0362122c6d882f705f2027c131802e9c9b391c72787151c994bf603e807b1b354bce26a92cca5ab1214297526f9f72146c28e841d026600ba91dc5b70e35444e01781491c11444606883f49b831bb460d48af8b5a11546e0415b81a2057a02dc05b02b616c405088af212e43ec0dd81db222205b40bf852ea223430c0a782fd003e444a87dc02900560b3c0698496a12f033c068911093c7044c437490b831e42ea465c02b0042053a457c15b00b60ac423a90fb119622bc6fd926f25764c3c5f648afa5aa22bc465890b056211d44f1923b041a425c6fd92bb265e4c3c4d850979bf637f44cd49e388ea278c6fd84751aba425c997820d13594b5646580a1056211d496a912b056237ec1588d5d17cd4b5610992fd08ea4bca84bd207183122be46582b108ea22bc99590971bf64b52995c8cb121602842d882b108ea278c32e86b3258a063c995534187aa0e6a457c8cb01420ac489586ff0b62242423a88aea67b0d8c1c148cb91964cf49a0931d17c94d067008bf0a67b4c7499e533f9bfa266299ec90b119611d499e920725de4cfc997820d1c0226aa99fd32f041a26d2977d2ef182d4cf64658c031c02303a97ec0a12255232e98e88caa2af455c4db523b8586028497e50978b621bfc16180a116464cec84b4b23804e48ea465c2c30dfe16c44658b2317e6242499d8b6b24ca2f7299dc6d90e421c4a591c4ed014216c423a8b22a673481c6124fd389fe00ba465c5b117a6300c60886d912121c4c5bb872117f6232c2d8933908523f4a99cc0a10a2a143c8e7825105fa47ae19584009197232c29e899923d64bec0ac84ff005e112c67853378562357299acc150a724cce37293318a5a1b44943532f82462922996cd5d180d4cae0ed932982260e02993c18f1ab14c961a782fca12f425c678532383fe0352990c209029d242e485931d889233c2986c5b10dfe1b6c38980a11b861c9497eccf10886425c91dc0cd092d425e2d8844308ae125c01780c701a206940ed812b0445242e1588475121648e2596c7250d492c9e9038aea921711d4158890b09da02842d88b239ab2063c0ed81130a262a9e2148cf092172b946ae8ae082b7016c0ad82b108ea2a9c591890b164e4bf45964b438dca14b2596cd5d1bf62f9c511923b16852c9e158847525fa278e6ae8dfb1809242e0ad8aa705622cb459389e307c6242a593c2b108ea2c9a5a3c55716831b8c2964b27968e2c9c27681270a22144c903853908522cec2d4846b166317a429787291fed2cb602d815b16622a9a591c2b108ea4bf45a08d5d165a425c5918b471409425e97e8b4108ea0ac46ae8b2d2602416484b92bb0c7e287a84bc47505623574093923b09da11d49038b370b521c9484b85e8965b2f3c507930716592d061588b3116822c9c5048b47832642ea5a0d2fd16624c0482c930d1682288451786eb0c8a18fc5134b4188ea48ec5a78b410dd6191431f8b46a61b1c7c98086a496632cc45088bd3260f049c437530189aa0c8488852c5a58a1972553c05b02b62a9c97ed0a1059e034c24b88ff884a23fa96bc31525ad4286126823f0c352a9e158847524724bf46ae90a1154e))) (q (ReplayFast.packedGroup 6 0x19b49d6c32b0d514eae51b8ac115aa0224948d06d0cda19e456b84a508521aa431f829908d919ee05a91f3105619ec9d5929113fa271c9618a2111fe124426a92bd145e22dc392938ea587096421692c3145e4dce30886b10bda143c51385390eb14b0e30986450c22289c35893730a1d4a4605a91f30cf611d496188ff092213549ce92bd25224d9c515529188ea22dc392936725214b0e41580b523e619ec9d58475275a4eac23a93b927764b0c95f8a2526ce4ad450f52c393f24b0c2f78259239e4a029ddc47527764afc4f78a2526ce4da450f93bf89221b842128637277b19b492d53bb88ea27fc4fc936920da4d9c248866d13f6109496f53b988ea27144e493b78e3e4b229d6d1f327664eb29dac2591fd94ece9d892bf26ce1bb49b98a1ea76327e49d7c25924a61bb428690e2a75b47cc4e286ed0a764b2439289c2a75711d44dd89d9275623fc24884d5273a4d9c4eb53ab88ea27644e689d5257f10b46ae84a505ae4a8a8f9c5a5257d19ee415867b25ee47ca9d4c71f08bd47ce23a8a41268a23fc24884d5257a47cc58253a786b24df29d2d36715314e8e9b38bc4a7431c2c959539da49a4e4e31f82910d5119ee97b867aa58711d49b3925317772f049618bbaa7074d6c0938deb070a09645d8535b9f621bb233dc0b5105619ec47f849126b613549c09369159e290c959808924714d6e47f849109aa4d6c8f9d38123e54d6e47f849109aa4d6c9c0c70b0d4947ce36d86ff08ea1c4c39293810112129421486190c4247cc1289195a32a1aa29c0cdeb15894d6e36d935aa6cf17cc33c8656a6b71bfc38987250f3b37ac51d467b816a11d433d879d0e16162c1e783d107aa1b4c976d2c915f644cc57a918725bd4b26836884d8cda1a923cec67b10561bfc23a879d20da19b4426842d094a022452192bd8e3e1a92426cacf26ae1c7c370863f0dea0a5c353479da0162bea33dc0b5076a11d433d858b079e0f441ea86c90da61e744268087810e35723ced13315ea1e7438c467b816a20ac33d4ddf8cda2162426d35720da1e7633686368cf711d46ef83b5257a19ec043c42d20da0c3425292a30112021c115879d211919ee95e84751bbe01fc51a82b320da19b433d86a5109a1a4439292b3158a063c29d85d90bba16ec0e180dd23354af65638a3d01124e0c0e15239831e070a6efcdeb1aba196c5638a3d15d619b4044872527260b7205ac82b25924af405a92391bbe21845044ddf856211d46ef872726b635745024ddf856211d46ae8a0516ce16946ef81a901a60ff41ea835ca47302d441592c9257a0ac491c92ed20460ac423a9366a47311d441582b125924af405a9238a5db29d45d192ed17c94d9e6ae92bb0cb62f8c9b2c66d0c7d4d7e27e935ea6b716949a9c1a923d21afc2cb531b9bd628522c4c5d50a2902d641592c9257a02d481182b108ea4e042c4931b26a628bc5e48c310b4a06a40ed842d0b2e044c2758512a6a7357432e865b144a17ac2f9866d0b4a06a49a98c2ca69f08340a7531b8b1220ac9c092c9257a408c158847526ce218498d8a2126ca3f149b98a26a63711d41588d5d27024d6c98d86ed0b3e4d3a9b3c47526ce4e6e43089d8a6cf196c32e8d5d0cda17ac4ea93670b4a06a49a9c6410d8e165a2c4c82b0b124b2495e82b108ea4bdc9a953818e3e4da4248802d25af4b5c16453698e3e22da9a9d353268a357432d865d26ce19b42f592dea5db09646d7c08905bd162623a882b05624b2495e8deb0dce4b2c0de8151016a36bc09386ed0a724d3c2cf85890b164bb454593690a5a305c12c80890d921f4c713534f8a720ac437f84751b6e164c9a7852d0d721b943898725182e3f1460e534fa5da1c9438986b90a5936be23a82b11bd6408c37f93451aba2bac2cf8d5d0cb6197457593670cda17ac3928daf0c814b26014802b25914d165208af7159610b4995c08909494af696588ff092242847fe4d3180a20292415c6ff26564d3c41592bd2016162c1e79345273a34c41fa5345818603442488021014a4d129a1c36325cd4af6995934f268620ac698939d27364e0495e8a0ca7034cac9a1882b1a624e7c9d0938116dd4e869a7939d27364af695e86eca7270cac3535381a72610041b0832b27020dfa9cfd1b915614dfe1a782f6a6e34d6458252bd8a724af29a1d32b269e20ac698939d2686167c9bf92b30d8206bc9a35343905634c49b852bda68614b41fa92bca6e34e5c9b8539d818a034c1a1849105f20084052539b8daa164c1e8539984a218829cbc34f26954e5633c925aa7270f441e5818f07aa070c1ff808306560be29b8c82b26564d3c23a939326e2305c50c8bb515de4e36216936ca6e34dc460d938d17714dc69ca8a150dda14e47e29371142d4e569ca8127070a0e04128836105f60f44041818f1b354e56575938d15894e4e995934f08ea4e4c6f58c31160a2f245178b97024e10b425085150baa485a9c9c82b26564d3c23a8deb272628949c689fea7274e4c5c6938d16c14e4e9c981270382071c0c78083079e0be481ec3d520794e4e57d8acf271b10b425290e304a24e2604182faa703094417b5357958e2b2498cc67920d94b0e3ac853924454b06015938c905720ac96148b789aa1a92459d2e90c3d20ae99582c326ae4b0441582b10e164dec9c088b3116e4e32459c4752576) (q (ReplayFast.packedGroup 6 0x13540158425036a2134393885f06ba23fc1ea92ec909b06f4249849500560344069847513f2124c24a88ff26d22bea3acc475109a1c9c9648758a07b16a42f44ae3a64e0f42510c36107a127ee47f88b7092d21360de808708ea1d644fd90ed1aba41b4336884d1776288455992070d4a1c9455a4a218d4a1c945718a2097771b24369863695c70ac41e883cb031e0f549df4a219472481c51d484da0da4d9c571920715da1c9442649fb837a11d4249849501a6034401589f99aba0ac405ac1b501691d6604384750eb2156447f849709aa22dc9ce872526ce2b8c9038aec8ab306f457084ed240e2bac2d487250bd214e42ac881d0a211d6624a841d084a108c23a861926ce2bd437283afa3ba1bb205ac3f5079d021e04380b50cc2197c331871110c21d641d78ba3141229d40448be504b20b7c158923925650ebe3ac80b510c2021c1d7865f140a198c9da89c091e719b435443af91e61d6405a866310c2021c32f870908ea0ebc9da865f0cc611d453c8d5d20da4e64158866d25be18fc3698285123f0f2c1b19340875f29c45f4936717c61b8437a891f16ce0ebc4e2c81d22e5247e81e935f05a61002479c759010e02d4330865f11e611d49e148f38cc6197c33088f308ea41b49cc866d0c7e4eec9e08a4e91e711d49e18a708eb302d4331866110c2021c51b8ac1139e022432f8ad515b2198456084752521021e05a86610cbe198c23a8861010e1d6451089d9138e4b0c4fe47598cc2197c33192f72689021e23a88f30eb24afc05a865f0cc2218448f808711e61c2423a9367143e271451286e10dea0d8c1c083b11039271623a93b2923f1d6404388f30112049c0e3475991e6021c05a8861138a197c33089f904b20e144fc84750246247c4fd93b10eb227fa4fdd31913f5271604388f3016a198432f87110e124f34093847526ce4e0c5dd48f3810e23cc4e29357076a11d4635c42d20da357433e92a3094a128412d908d01ba31aa9abc8f3138a4e3404349c5816a198c3308861010e4bdc4df48f3816a198c43080870cbe4bdc4e24087816a198c33088610cbe1c4423a808711e64d5c95f93b708ea41b49e4c66d27830d6435453b78cc246e45575357958e2754044935727924ad457d5357956e496c33681c3031e18fc81192b291e74d5c95f88f2a6af198432f935691e7197c9b38af4810f218405a866308ea0ed432f8661137628f40438a3490570d6c357479d8a762bb205ac0b50f3a20ac4794dd78c42186c22b8dd6a07b0dfc35983610cba195c158866d079640f435451efa3de45ca9ccca71263229ca3cec82b016a1e748dc939908ea4edc2d184752782406a9e5c359081d4f069e0825920da438c3368429279e1aa29e0cb67271f1c9c9c753b794e229d42c58a4ea73311d405a879d0b4646e4244884f15b22b549e58ab08f731ee487b515fa2be1aba8b7d16f0d5d1e763ce882b016a23ce2d1844911e6186431081a926e71b4c3e947dd8abe1f729b8c5390fb91d662af8758a66f144428a86b508524e641c148f3889212ec86a88f2a637033c10d479da6361e7405a85a3105646e49e0933726e24d4c9b953378b464f0423a93370b464f042448475276e11d441889f527971c9c92186bf20da165c33693caa7831bfc9e0935320161c9c5c653c193de4f04512537393b2271c51782590e3e4dcc2148d37279f12ec195808305c14e6e29c902ea3d747ac353532187aa1c6a98dc79d016a168c98d93d126414e3e1ac8d36a64321849c7531ba6421e7405a85a310564f4423a931b27364cde99b91f2a7371bb429d93b513854c6e430931aa6431e749cd879d016a168c23a9321279e4f46392935aa79f17bc32e82b123e637ac4e9532190c2275204bc0972642076a9e6c25925c94dc6393871f172d4d6629f89aa8f3b20ac05a92f70f393ec61c283810d6a144c30586ea8f3b168c3ce8fb1160a1b6438f91e89f63168c37393710dda3ec49ac53718e4a4dc2833c3df15751e763ce93ab20cd4f2e0d783490d4d4f0636c9242a75711d4964506788ea4e842d1848910a62adc92186bf0d82165c0d783490d4e19b432d90670e314e86426925a8f3b1c94393871f0f3a2ad46f58abe952b0d6c54a479d88ea4eac6ae82b12742063c3ce8a4307be4efa3cec3df0f3a4efe0e182d507fd4eae57d91f19bd62baa8caca7520374ed45f24ddfa76a29e2668c25919a119ee2848380880719b432b40b5816a47cc33d8403139e282423a9367140e377c50288ff092213549ce4ddf88ea28249b38a0720da19b431f828510b2406c4f444038cf620ac23a840314ea2e8c0448ddf11fe124426a92bd27922fca6efc82b0cf6100c53a8ba301122b6423a8be504b20b84252832b08524f1489f8bf2880719ec05a882b08ea100c47f849109aa4e746ef93671742022445b92392741377e9b38a72880719ec05a882b08ea4eac9e09367232a100c2c5cddf20d9100e39386ff17d22f8c48486e10b161bd420183cea32b11d49b393cb277e0964836866d23e202248ca51f197422e9c96f936923e14efe5f48be316ce4da49df53cb88ea29c49db8a78a7832b549db8adca7574eac9e093c3a78602249e4c4a5278f10a49e2c6ed0a7211a29e1d3b5173d4f069b38a7114e641b4336863f2776216452753bb850a406e1b1901aa773022412c906d05c2) (ReplayFast.packedGroup 6 0x1094571934925bd2b8e02d8ad515ae11d498c4367810e2b8c043849301a622dc068849507ea00b41b382c907961b242c543678e3e0d9a4f0c35913c122de45b938f1cb13aae39391889cb322dc0438ae3892613549e04a0f893e39624fdc66310bd22de02d808708ea22dc4fd8ae31422283a571c65f08ea124c26a939d141f4d9c5b449fb810e22dc4fd87250d5927ee04388b713f6283c508c65f0bf64e7430c84d50886125a507c05b010e11d49b38bdb24ca2f424fdc65f11fe125245bca0f010e27ec392805b15c6284423a8493092a034c06884d5084a357483682b10cf222dc5f74ae393f61c940438a0f26be284633093aa941f021c4fd872500b62fa4949935e93f7016c0438475142217bc4fd8b6f26ce2da432b866d15c527ee507847513f641b433686ed0a723256354863f053211c25a3c3d5079d2b8e37286ed0a724cc24fdc9fb1f8a49945ed4a11810e016c5e78b6724ca2f62507cbd724ca2f824fdd31917a125ee3318eaa92532bdc9b78b048d5b197c4fd458b8846162a218c5b1207d0d9e33192f280b7021c02d8661092a108c2188b4700b61c24043866109261c44218866301a6125401682c90042197c141841d082200ac06886ad001e11d44bd8a0f0bd214e49b08a1102a202d410b892906ce297e97b89c6942306f41068a5f1421283e582934515c525ee64a808700b61c4433186ad0cbe1984218849301a6125401682c900420a0c20e8423082200ac068800f08ea3c6477d83b5016a06f4106814f03b6063c50792bf06ce048c6ac897a941f35645074f19810e016c38487110cc61ab432f86610862124c2f4853901a6125401682c9004200ac26a80d108ea3c6410981b506ba101c3544f19816a08340a781db031e35643768c06992b11d4043805b0cc61984249849501a600b4164871108621ab432f84230056034464a8efb8426085c0da815f24ad3256010802b016a4ecc1068a5f829e4c9c0ed4a3b84b23c7478c8f1b1df6184c18690830cfe1e443de4431810e016c330849509261354218841d01a2031c9e084690ae2088a218c08700b6198424a841d08ea480423a808700b6198c32f8661092a107451d843114be32549489207257e2ee264acbaf257e2a1252fca5f18d713b45d4c5ef2501297e6f58ba9257e29ea507cc6b14bd22de1fa83cb0ab31b2431b4431a78a477202dc08700b6156437f92c280b7021c02d85590e3e1b642188475141e3f2445b458ba5a6157c29645598ab2021c2c5872519292b8e57189d8942330445088ae38b564d6a2c5c0870862016c2ac8ae309da1c942c58b05145e16ac2f4820d0a72455a2c5c0870e4a162c949c5a926b52b8e6088a11041a4cfa2acc05b010e4a4c2ac88ff092a11d4960933915c61bb22acc47526ae4b042ac9207184a2a2c9d882590dda14347f9cff306fd4b066088deb17f548069009207278a3092900d3c51821283e50c92071421016e02d8431010e1bfc83c92c3141d41e647f9369092d283e38f86d908ea22dc7e492c9142a481c5074fc98dfe3f2245bc71f116d2c9e2db8ac680b72c9c02d8725010e325664a84d51659325659184971a96008407390792402028c36083d1192a0f328a0d2bf159d2c9e02d8725010e162c96684d51a960284876458b8e4a4bcc249405b810e162c02d88ff092e135442c88ff092e13549ce80d101a611d497684751bd64e0c9b38bf895c714e42248468958f19e438b405b8b16021c591805b092a00b4960405ba1da021c986805b014209ac17d458b8862021c23a9293158e2b8c2c591dd0bde2c9c814c4ed25012c9e3938a8514264afc8368baf0cda19e481485b1181a490c35c86368b1711d459384750b152c9e1da914109da4cbc9038d5926ce311460a86e506c61adc1cf85eb050a18f2571c72708ea4b2423a8b2715c122de45b8492958f4a4c0438475158e4eec5719335240e2e1299ad335240e4ebc5295335a40e2df2571c4ed266a2b8c8ee533589da481c99a85ef1f624edc37653358dda4d9c9de9334a39f473c35b53bb88ea4eec54293b523b94eee8a085ef1f621bb428493b78d6e0df6286837d21c545066f58bf6958f2b1c276920715d62b8e2f7865d0d6e0ac41b08ae2958f2b7c6f58ae894774ecc2768ac7240e28ec95f8ac4958f2b1c8a08aeaa7672b8456192bf14714e0e6ac818f25630fd41ae5293810e3aac94984929d5743b402d834f23793a96128808305620bea218c087086223fc24b84d510b223fc24b80d1018e06f445b8725044115669038aee8863156404392b125ee4e0a1b3c2591d523a947518eab0986018c218838306d20d9c39887b719494b0e9b492c309254ec692993999502481c545538d8926125406980d1005a00ac16480b4a70711d45729345240e2bbc39285a91a0d4ac604381bd21da125424980d301a2135442f8559018e4e0c110872526fa0cac958832d172d4e0e04381bd21da4d7e24a841d27894d5e6019207182d4d360df84a4a27f0d6489f5341831e0f3a976d3671842481c60652c38b52402a948ca85240e2a3a8eecc1b240e301a846c0e70145156697b855893f314e4238484d8d721af431b4759a2be4d322acc0870eb2213423a89f90ab241b433686a50e4a1c7c579920715d127e623a88ff092e13549b4939d26ce2c02426c1bd08ea124c24a80d301a2)))) (q (q (ReplayFast.packedGroup 6 0x2ef63958b418ab611a2533cbd3262e2faa507c6650dd61bb4323853b260924169848bf0875f11d45ee8bfb09da35640c783af278a3094371852d0a72157c288812313450ebe36886d508461f4c24a86650c3d0b8e37f802f06ea4a62042c085113a168427b8597031e22dc23a82e314ce283c214844715360ebc3e0890517912a6e4fe87c11459299e1718085113a168427b8597031e11d461291e51681283e042889d0b4213dc2cb82e3031e148428d81130382283a508c2d90709283e2a88a2e85c722dc042889d0b4213dc2cb818f08ea0b8c97790790852111c1d787c1177a396453343af978e2a6c5088a2c85c7113404285a109ee41e2042c8b7075e02141718493092a034c06384d5005a00842088423083a0a0c16480a7141d0b8e22385ad116e0ebc042901d09ea14847ad811308ea0b8c54e8c3104b248041c1501d875e435a042c08508a63c7e20e8494810b11d486b8f1f0926125406984bd005a108c0428f5b85c63042042c2c9203a0b8c54e890f1792136c2db91c31b9e128c7ad84f3010a0224677871aa03b0b8c61d4f1fa1ae407478f8c10a03b16b480e8521022611d490791c2a03b199480e50d7984a3c7e27a82e2875f3c7c8ee8493092a034c068802d0056108c16490790b5e06d41d783d09e3f10742238494915f16b422985210cca2c8c36985ff084a405c24b810101a222bc0da4e5984b2435a4bdc6650c3124a612882e0916f016c36e8e59164622dc2d3872521da40fc2f48493092a159406980d1005a00ac0108423083a444c960852103924ac245bc0b51e3e39644bd8495083a016c45b8b050ace11a245bcf1f016a39644bd8495116e124c21284d50dce4a1c4944f1f9cb225ec02d8f1f0926198c24a841d08460d8c1c081130a420d3c385937c9e3f39644bd8495004200b405a805b116e0a0c8f78f1e941f495c1718a0ea4af0b8c6124f1f8926125421191e1005a034c16480c70042029c20e841109aa283c9b487111477159c28d4a0f98222a746188bc904b228ec2db8a0f1e3d47be4bd8e59092a00b424984230056034402d9257036a405c1d7c6c9075d478654593b5182d455e330900a920b07040898904a07f198c8f44b41976a28645088a8a964f1b9494c456ba76a2a7205acb2700b602d42b5849508460b8a2b5cb230e3e1b7433085ad1f924da424b802d00560084211841d222615ac28d4b2780b613dc17180b48d57096487142e38aa22d0205ac05b0dba1bfc72c8b23016a169c39285e90aca43b4249849501a60344016802b0042108c20e92c12522444a05ace5912f61254212849309aa47bc23a80b526ce4a1c58040b59cb247bc4bd8495083a1094211849309aa016c23a8b27016a27ec2d7852125920b8c15892871aba19742f98c2c85c7198c1a780d101a60fd417c81cf079d02d672c897b0926135459389fb092a00ac06880d323de11d405a82b105c635749968bc11836455c2db903e85c739644bd849309aa2c9c4fd80d1092a00ac06980b50cc61074212842300b611d430f825105c61aac3858521022647848ab4b279cb225ec8f7805b164e125421185af116e124c21284d508ea4b4c94392eca64f0a6431f52eda5da17bc42f9201274a4c6612c89e0a5a74a1c9694b279cb225ec8f784950056124c06881b5116e00b421284d508ea156496992ed2746217c9d293b9164e28aa986c3df16f54bce9da8a84a5db4d9c60652d3a6ce30b2966c54f24dd4b263318618a587063c1ae52bd8b5a4af2570cae1156e499457545598ab2405a95ec09d08aa12ea457c5ad115e00bc20e84bb039e148280bc3d1202e0f328f7ce5900b64af48f752c18b4e084c10b9112a57b4a4c24a802d00422c8c95e85af1b4a49ba95ed29309261254016841d084600840158b230e4e4af438893a6a57b444c290817f0a354a4e36e86610b5a490a948c52103921c4c33192b0a3df39644bd805b23de495e24a841d084616bc83c52018d6a470a8f7c495083a108c24984d500b64e34331938120f147ae35a89e0a1db16b433086dd21d944fe89f83cea3bb16b427a9078a2af02d489fc2b10cb943b639291e8a0f3369428d503f8d623f1a80dc36313c30e0c4f086109f33044c8b94f958bfe3c76133861a9e3717fc135861a9e33148421490e29df71b9436b4e5980b613dc2d0889d26f6153c28d8fe900ae40c40a44a11811212940e289e18852044c290497b9962016a47fc553135d217e9b38c208d5b13543544367a2e61bb408985390a39021e02a852080b7021c02d836710be19844bd86ad20f22fca356c08710be19844bd88ff092e278402d8367010e217c4bd8a1117d6198447f849709aa03440698bd316d61ab43928bdd0b6e0fd41ef86eb1f2a18947cc497b90be198402d836715b22f944bd86d90e3e3f248768ae3a76a29d24bdc05b06ce2f944bd8ad917e629d412c837f0d664f1c308497b92f6217e043849510be22de32f88fe90bf016c1b3885f14ea406c56c485f810e016c1b38495083a124c26a866310be2dac9e28bf30e3e47aa1b3c087116e0d9c330907906ce22dc5718661227d2b8e57183670cc222dc36c871f1f92016c043847526d2125c2128e590dc24b7c37a866d20da28141d891ee9cb311d472c866d20da2d9c9ca8be29cb3198495e4ae380b60d9c33088b7010e2b5423a9369092e) (q (ReplayFast.packedGroup 6 0x16cc11748a3984a24446c885b7031e4c4c1b1871b07aa0d741e683cf058a0ddc8dd8a5e8bf3066491a84290bf2228c26fcd91228e137a451cbb908f62a6c42f9263184d17e691a8c2517924c7c2db90528333470c9a28be081ef23240cc85f91bd603da279cb5716e9105e5ab8bac81ef470c2fc8b9b14da228c4538bd3037a181c1b18fcb0dd60e041bf804104a2094c27980f702521d943b6872d0f12105c23c93670f82192a279c8a517a6468435b84f317a117e64618bfb23862f341b186ed07020dfc284825123421adc5fc84f38bd617e20ccc8c9033213ca448c72d0f5a10d20cccdeb033108ce2f992bb0d6e0ac4510422fa6261b9431e852d20463b9a0ccc22f09da22442768fbd037a0ed4376853f188a3ef403e81bd076a0d8c1cf837f0702018411980410331238e36a852c912322541b186b723420dfc2f58bb304a217e630e86e5112111de32f924c84af19b4444422f89da181c5da88e711c62a2c1b186eb0d6e0dfc1c085eb045e094412b81130236187430d84510e22197c99f8c23031e191c6ac84770bf12e8e7f6804106c64a042fb81988beb197c31044f38bea13cc8e18f5b0b6e1bb438d854107be263c1058b6a8beb13cc8e185f49123114421f863d051646522fac891174616dc38b8ac70ce22e845d292630cbe114421f92dd249913ce8e181bd0c0e0ed445688a914de2f745ce847b06c60e041bf825704a6066435884f109e6197439682d70f5a10dc25241999f8e1adc7de81e30bea03d40cc515388f6128425285d505ae454c2be44df979224242db836309be194438b419983321cde3c08736a68b2fcc7ad8ba6a68313b46c892350a22063c214811326261f4c80b861f003e1c4499f530997724c245ff8fbd18494cfe0ed80e7014d4ce62768fbca66f4c4c3e9861aa66b11ec250525784f21882909c5ff0bfa465278ec4431e39090698986650c32186c221824123293c769098f1d2329232633292572626232292bc6652512495c46452898b62199404e9288a66330448998c0ca65b0d8c1cd40859a06021292bc1a5034206a42ff85fd1ffa495c8ca53138da617fc80b5311879a0f3c1ba91e4a61f032c1fa530997fe13b45f0530580ca01a415650a1a1424792977d1130795093e012824f058a03528f2d1e523294bb61338dd6a5bb099c8ca405b80b612ca969c85123294b2604184a6a58316dc57252918be619bc32c52618c7a18dc146868aa4af17449304acd959a2b9c7ad8b02a493019423651ef8c7a18dc213828d2269479606582c8a3c3063c3e951dd95be2b147de8aeea387113442e51c1a2260f328cad113005e45c60d29016a2270dd41bb802e82b7124c0ad8536a1db076c0738222a1af007c053507998760cc454e506b862a0b2280ecc23151643645c04fc3883a12427adc47b1211382636d86ff06ea17fc36b485d89ea16bc42e4ce388f639225e3c47b242e2d825abc5f30cf241ac38c4b4d85624d025a3d3130afd2d0623d9366953719c423d8fc31052195c15883d50d620f3c0c78fbc94cf496c5ab4a5fa5ce187251dc61926e61882513c47b1bf6283e15883cb07aa20a24fec4f514751cfe33986470d350ebe06781fd06b902164308085075e22dc4fe873f116e11d44848bd50ce2496c5b192b523822f4239fc8b7010a0ebc4fe847512122f545eb8671141e17ec50c873f09262e6c20e84d509b6187423682a11f112866332930e941f43445e84a098db619947e449fd88ea2f7c4fe8671179a11d42498b9d01a6195c41486b107aa4b0c7de49fd97be19948e0930f17b519de33b8382921316dc6e791c3031e1ac432e871b115f0ac45a343af913a16bc1b183af06c6199422988af25ce187a457c6d1115d0ebe1c084950226108c704408592120ebc042919514be02141d78909232a4ed49ba49f387060b7c04191709213218423a8085075e24244f99399276a4d5a4f9c8b717e229d45f2825910c211d45e985b714ce15f427586b10c1e1c5c372852d0d2614e42eb4909875e4782482c3cd07a20c7c67144a3a76a2a2a1d7c905075e10742148085116e11d44f9849513fa242450484751536049c5a684a293fb2a2c50c932b176927ce22483ae920b0ebc20e84490e7f218424a467784a218721d7c3af010a22dc23a86770e7e24144848a091bd6128e23a89f313fa128c27e92fa93fb48a451749f3a5ee27ca251ca9d09462f224f9c9c713e628bc4fe833109b61a7c33686732622289a504d2dd22e524265f88a7517462824251c4db0112128a482c8b7010a0ebc33b873f0b4619944828a0f0dfe2d044848a2f1b6e063c6cd808309752d0639f88b7010a0ebc33b85a3120a283c3328b4123962f1c8b94e5986621a7a5e3c12713e649745134b41a5ba4e2c5164a0f8cca168c37f8bf117e6472c5f5867324b624245b549058cca241429d8a0f0cca1ba499b8647024e4c3c5134a0fa5ba4cda482ca0f17e11cfe1d78085249119de45b83af010a24142498495018e135401580210146054433b93c5178d19de5ee8c23151628645da8127011238cc6cd8e391c7a390471a84dd0cee1cfa482d24908ea24145078e5916822fca5dec5fb0c390ebe43088b7010a0ebc9e28bbd092613545e3c475120a2f1c72ccb41263d2f1e5f9931114cd2ef61d786db0dfe19942d8871308ea2ef4391931f17e5) (ReplayFast.packedGroup 6 0x3dc1b7904b0e5509b604286e701ee470c136836f1bd6412c5e9426da386021437380f706de17e41368199004a009c8f2884307aa48ec6f588a484db470c04286e701ee09b42fb836f0ce237ac5368b9b09b639648258b628bef37ac5ea426da38609b40424333874e4092136cdeb0b6e27941998ba4810b021413685f715de309447281992452220c5c045f7919209b42fb80f71222066413685f7122203dc1b785f9242630442db91c317e62f2461d84db14722e5c1d189b70a7a175a51ccbc91876136c54e8e590cda19cc9438c368bef02145c192c124520214285d217157509b6042826d0a162b7c5c18bfe8a172324136850b01ee2ebc54288d50bee066460945f786de19c426d8e5920962dea285c08517062b0c28593a915cd142e33884db245228e472c8ab284db02142fb850b251209b45ba80f684db199450484490e4618642ff85fd04da4b4a285c5f70a1603dc5dc88eb03320dbc5138c268a17470c0428b8315a613b428545f78bee2b3407b836f20950e8e1d19024959b48a42fbc8c90bed24a62598b23033117de8e185f701ee24a45d388bf08f639240cc8bf4925317dc07b85b709da2b3449481991f8e227a566c5f70b6e2f1c724492989da3f1c5e545f7810a470c5c185f7275224a22fbcbb50d921b4c6228acd207648c429c85f6988b16dc4f24bb5976a4ea45664bb58b6e289c90b8aae97070dbc5da419986de17e4909865f033248c45c1861a9813134c2494bb5875236525c1c1a522b52de613b861c96eb23ac5ba4b5b96b636425bac36f0cca4cdc0d285f92426186430d84431f992d6e0c783d525552d4e83a87b694771f4c1c6492995822b4456c847b1811228e2db818f206d09b633290a106de210c1e881f5034a09b44518dd684db09b443f48a3804a21fe01791e501960fd442145f982820a041c944f38922008420bc14f267d02161bd88a324520212199cf5b17a9090699f811b80a6076a042c85f238602142d281a910c24c4c1d7921904823b9c36a86c906ee166c269811b09221c24010841d0dea40bc0c48c45267d0216042885f2386382451d84170c4617ec3708bb50dce181c27989290ce236cc92d8a5116aa21fc4f284db0e3216ec2dc869b0d3e0f9c19985f8925346e45bc44f396a6063c5c1441794763824042885f125213cc20b86d516b62b1c2d992fa96b7302c5ba8a7f8ce2496a279c9090b6e11ec563921716b5105e20b84f316ae302c5108a7e925319949448929034211246f3861921421b4c909930f07952d4e4848d910b6e11ec90b8b529c13021442f91c32752382437085fb1e3a2f4c6c88b77277a4a1a78ec18f1e3a2e0e2db8b830e1240bc29c85d8976b217c37085fb0cca4a245da4e09a752382478ecc0f16ee49cc5404e098b6e3822494c66512512f4e5e9926516d53b9e1e890130799382690b90c90e2d3466228861c988b430c30e4085810a217c62293132686186a5fccbfd176e2d0460f4b83a66e186c1b092e694cf16cc90b4a3ba752217a494ca3b0482110c06480cb07ea4c4242ad2190483199451d84570481021642f91c3035202143918a0912522e0c0c7885506c6082c1c081231329215639186e310aa4e6c5fc49298e462f741b188552302268a042c1a9031e217c8e180851252299c5c14c458e12117a533ca6723722dc2533c4ed1ab23ef45d98a6697f313b47de8511024625f25c1cbcd173a2a6c9d48bde92532e049d4888387be4072042c1a910be1bfc33285b1201602144948b830ce2220c92d8b70910719c442f8665251213b492d888306c6484c37191a10c323c745bf4bb59e3a472a5c1c1a9031e2ff45c184ed1ab2496c5d9c651250124a637f85b10cca402c0d49289031e2fec54588e51702308c27692130662160c23a8665096e186c0418928810b02148e188ab251216c433281a50966110c976919490bf03dc464885f11462ecc5838a5f16092ece5d991c301ee232442f88a310c216cc5da853b0bb12ed656c89e515b52ece46480f710be228c5788a5f15dd2eb626d85da94bf19ec4304a218662136c338869e90bf06a42d2885e91c7134c24848a381ee232443085b30352169438d83d5079e0f3436a83610b364b2c1c08113267d217e989865f24624cdc228843f0daa0dd41bb8ffd0922166a3dcc5b31a3119ee2d989e484670ac432c40f781ee08cc5748adf238619366f58ad0846703dc1198b0511922b3c23d890915e517de21492348467232407b91c304660f042fb853b0c9a1b4c2db9235085248c44f28acc8c9b470c46480f7268217de7ad8ac08467470c56984ed15de2b1423d8fc70b6647740c782330dda2bb429c822e8a172bbc4288ac523ba2a6c0c78af10333197c08dd33714760dd41bb91ba81ef232407b819902362eba215c67b2341046e5ff91c317ae046c29c83630cf630448d086b7181a17ac372863d250e408c33687190e2e0f542d988e30795046e46a8c110db61bfc08d84eb085617ec37286d71c1218f4943837723760c94931861d0d1609e48f78ffc8857304408d836326624c34215850b070110ae28a81230416267208dc36311ae234c303850f0a22468435b8429085e10ac08d8c0d0bee498c3988c130fca136c338864d0d3517e63dc864c89bf0a2c31e4199833217e4451853909da137c8e18bb9261211ec7e3818f10be))) (q (q (ReplayFast.packedGroup 6 0x3b9c1ea82b1075e166423a8d5d13f9105e0b88a79082e23624f9c5a503520d8c4f9871b056216cc9594417882e05c45f08bb717ae16dc36f8bf317a6063c4f28bf517ee2e9c5fcc47b1b9d2fde393822e97a716dc99092aa976f0dbc20b8bb583521f4c808441782e22f8420b8bb19bbe2b7220bcb6f082e49945eb441783524aac1ea8416902b0e6c1fd828510292e8e6358a7a9707431c2704b818666265207bc36f0726044c09c80f696eb19245104ae7a5e62ba254dd3b516092a2e2168ae694c3408c31c4a5f84a2438a510d16b0d3a0b4c47249fd87fa2e5a3cfc23106021e7a4bec33312d124a637685410666261a46cd3b515b91d6e3368b74882f0ff45b743a5a75612ca15cd0e30a1a0e12136c35b0d5108be3308fc88333083c06a41718eb606640428171045e25f45ec422f82e20e940d4826d045e0ae21d2c75b033202140b88c1717ee13b41d28aeb06c6468495a8c14874b0e940b8426d833202143ad86ff0b62455c60c8a5f182d05c63ad8199010a05c45ec85af12522bac1b18381022629f20b8c75b0332021420b8bb1182e237446c81bd076a05c45fb84ed2672063c1368aeb06c62e8c1c044178eb606640428b7d0dfe16c48ab8c1914fe305a15cc6d90dfe06a42d286e310c213f437b85cd0b9e0ae451d837702be105a3adc1990eb62a2c4fe93b515dd27f61d2875b033246e45c0475b97061d6c5108199010a2ed44fe8a7b14c211ec8368b550ce21c7c54649fd8b5e27f42148b550e3e438c12c8adf158a2a6c5784bb58dc62ed453d8a61253a29bc54d9235151a14e481d4bb5976a2edc9518b4d04b22b7a5dbd3b515892ed65bb8ad28eb748a437f85b122ae06645da8b8303321bfc2d891570eb64ed4578475b97061bfc2d886e31442066436c875b172a17bc53f8b6520522ad25aecb5d20d92ed65298a7f15192eae0149170972b4ed456f4b77a76a29ba510c1a910c217342e7921902e21c8c5104a398b4a06a42458a39222525f6391897c833348a40cc4b5f84b2323253ec55110d9288610780d507d60f3c8d483ad081d105e37184910a6600842a88416874b1b8c1d29196919f0ddc80b484180aa31f23b8c5b122ad066604281710ee20664420926514fa300c5d58a2127523012420cb8916b23d6c5b94199919e49943b88199119e2d7c7ad884096bf4ea45af48cf82e206649d488ce96ab1b8c8224b4d88f64afa573c5152546044c128839290834ea45ca41998ee205c45c1819924ca2102548c5b715034c841e5484182e21dc45c1819910822a020ccca910b6e1a4462281990bb52a465aa8b771566294412c90e32546117c2148b630e1627f252cc4db0bb91dc60b880850dfe16c48ab877114b22e2c9328c0494b31dc4042817115ce29649398a9094b302140b8877115ce311452c4ae7971231145b94a838b6e1c5a52cd27314f91dc637f85b122ae1b8c0b88bb5119e1dc4541855f2066499437f9157157a2e5452c8b6d04b217bc5a689090ca611d481782df21c61c24041842909712a0e0b885b10dfe455c5da88cf0ee249944ba8abd172a296412c90e3085227f48ac8b6c8ee31bfc2d8915702e22ed446785b7242e1bfc2d891570ee205c45da88cf0b6e2db41b783a9206e47841c648cf9506303c46793b515cd233e46786e30db21bfc1b783a9071a0e3c5ab8c79181647fc27f8b490c02109a5dacbb524ca2ed40b88bb7150329fc5404bb797062ed40b8884194fe4ed4572475b89ea15444fe886d026621040a18441222600bc125853307961d6c37c4bb58dc62c8c0b88bb514a2311452b4bb5970605c45da85b7176e2f4c55d915912e52f4e0b88b83176a16dc5db85ef0ce22d325e3c55b0df12d362db871d1b2219641ea8b4c976f27946588b6a976b25ac559825919622d8c5cdc12307092e0e371855b07521be25bac2b111c92dc62af86e315992d7623a833105c2020c871842909692c8e2af8acd87621be23b1c55b0ec52b0e2148610949319c447241718db206a42d28a490dc6218427e85cd0b3628ec248836f06ee008420e933f13fa05c253ac16d0a6529262d281a90db21b8c43084fd0b9e353c90c848b1476444c9588a39218128ee37f9127202d28e609b809d03b525f61d6876a92530dbc0a2904691cb17bc32c48df803e00a40a748c988f641b2461c25906fd22968198a74912b40cc4a9485f92d6215609191728bef096495144f3853e11b2136c36f0fa60ea43a7422f86de0e9451d4199972a136c5ae4085810a06a40cc885f10aa0664042885f035216948e18861075e08bc77386d50d920ddc2cd84d30922008499f8171829e157c29981710df108be8e1886110be06a498985a50db61bfc37186f709fa173436b859b06ee13ca0ccc08506de06a43e992ab07a20c7c3a7840510c20ebc1fa40f7949225b2042c0850dce03dc0cc85b10892199449485f7033309b404286e701ee08bc0cc88951186239423d9367247a237a117c26d010a1b9c07b836f045e2fec5fe8a7f20962dc2117c26d2386021437380f706de08bc5ee88838dda14fc19989a2845f09b404286e701ee0dbc8e1822f173a289c5ef422f84da021437380f706de08bc199836f0dda14fc513897c845f13b45db8fc70dda16cc99c8bf90a72063c117426d810a1b9c07b826d0b621124332892904da17de50480850dce) (ReplayFast.packedGroup 6 0x3dc2d783630a9e4ca4436487f8dca1b5c428c601252d0df6330844709650ae61ea8b46849f03dc12784a30afe0df404b80f7049e2ddc15c820b11550ae612c82b886fb093c07b809711aa15fc2f7885110fe13b435b837d1f6121fe1bd8b9514f521461278b7701ed137e30184de8aff1bb404b40f7849e21fc42880f70b5e1b742bf8bab0dfe24a429c84f510da146c0a18b2711b121fe07b8145071e0e842bf80f7028a0e4c3e981a10b5e2eac43f40f7849e03dc5778bdd110615fa400c1a9079903de12780f715a615fc49483a38a7214fc818894c81ef15fc1278bab0dfe24a407b83a3074220041c648ab94de14fc49c40f7925215fc1278bab0dfe03dc1c69025100309448b586df0c8a22ac29f8801126e2682455c6df11562f6c49bc9fd11f503de2bf824f125224dc07b83930a7224fe150847081ef0e2c8dc80f6926f24a42bf824f126e058409c83930fa606a45c0493794c22f3429f899492531bb42bf40f781ee2d9246ccfc515d922962d785391ab522560a288d88aff093c0b88af3049e05c404b8c25028a0e4c12885af1251093e2bf8937049e2ecc2a0853b133216dc44a88a5127d26662bf8bb30a76150429c824f126e16dc44a899904162eac37f87f9126a1b742d784f510da146c0a18fc5164e24f24ccc5b7133240cc4f9d217149d266649a8cb11eb624ca44ac2590e360f541e6837f031e41021e0c67116e9093e2bf824f1766150429d89f3133222541e049f3946e40cc49749998bde15fc5d985410a7224dc12789990b5e40cc27a851b196210a44a391530c2126662bf8bb30a7624dc12785b71522408c563871726ca2b5a49bc57f13e628e45db85af206613d45fc8bb30a72150428d8937133210a43554bf9849e27cc51c8bb72066252c7e5857e976f27cc51c857f1766150429d820b130d2ece376857e96b71c9c9e549f38afe27cc5308a6d0b5e40cc5ad84f5158529b69da8deb14d927ce2bf824f14c237ac568903313e529860d48a6110c12d6e7e58936950322740d48a6093e73f2c4a5457f849e05c404b8b5b17f613d42d785b7150227cc0c78bb704b22ecc2bf4bb7953a16dc4f28a9f25262fe45354a818b6e2edc1588a80976f16dc5db4ac384b22b0a601cb051eb632c45674bfb812e13d45ad85af02e2093c2db8bfb158609645fed21714b52fee90b8abe95870e141bf81130d662b0c2904bb7960a17bc32e89e508f62c1c9498ace97671ac48f54b5b812e05c41278b5b14722ba45428c1104b217bc27a85af20352d6e127817116b6025c27a86dd02e20f447738a3b05620ebc372889d181a304433c88e496b706a45734a618b9e3b9a127ca61012e37ac127487f96b6099413a887e96b713e46d2851c94c305144bec5af121124a627a8f189213153c43648fb84ca09d401748a38c0218f2127c24f20220e843dcc7d303920e3a127c24f012e1bb42a0897d07be48ec494424f83520f443e990172046093c46a405b8cc2016c25985b308ea15f220bc3f5064e0c8c31f409782e2021420b8c1b17d230c404b86d506c21b4c1ba8559180e13b4484862b1505156661881a91bde16cc5638717185a19b42ac467d91a616e204bc08502e2105c5f48c311836025c60384ed16b62bec4848bb31505025e20b8171010a306c04b8a391719025e6188b57185a025c2dcd265180d025e5d588fb035216941e683d1202e007c016886109fa1b941d785cd0b3628ec85984910dbe025a20bc171082e2a3c2dc93b515e5105e2dc8171082e19f43dc8a43153a17bc45186d50d921b4c5309029150929860b88a9d035216946f7859b0b6611d49b38a9926420d741e7832114c1228e0b88a3911462a1251cc1a907a21f4c80b9023049f06a41e8824d079a0fb443085cd041e093a3dcc67d082e16e43dc86c106c21b544618171160a17bc51c912915d128e60b88b05035216946f7859b0b6611d451c91408f73105c2dc81710f722edc4518c10976f17bc5db825906c6473c1c14bb782e22ba4451c8a30b6e27ce99083cc8f7306a41e683d50f722c1412c89f28f7306a41e882b1079a0f546ae84750f721c6a51ccbf713ca2c1a33ec171147219f451c8171082e16e45db836115362b9c2768bd38bde1ada5dbc171082e16e451c8a75031e36445734a75879a07bc7734a3991aa234e2d281a90daa1b246f7859b0b9a173c95880cb018a088c51c849100424cfc0bf8a748b73105c2dc8bb71aea0dbc3e9818f02e2234c5ff8c2511d6356423a847b0742099413a8bb9071e46542d881cf087612d25dbc1710b7246e45c24bb58cc212ea46ac1a91dce0ebc43045b982e2105c2dc88d311aa2d6c54248d5882e16e4469817111aa30445adc5b716b61c6a46ac4170b720dbc46a8d7511461f4a46ac171082e16e4469836f11b20dbc6ba82510dbe1bfc9518baf17ee304c46a86df0ce228843218c79181a27f627f86011df523661d0838e91a70dbc5da45b982e223642dc867d950a499452d45b982e2105c2dc8b9707be27f22dcc8d9037a2f4c9558843031e0ac45fe83df1aba1c6c5db8d91010216ec2dc825111a6496c16f82db21c64a8c33e8bfa97fb36445bd4bfb81b600fc8844bd391b20dbc1ea8bb70fa6063c0d083f5064e0c8c6c891330c7e30325dbc36f0726044c09c83fd12ee458c5bd48d986de06a42d292ab07a2)) (q (ReplayFast.packedGroup 6 0x2141018ee68aeb29ac12c8ace8adb016c87280848ad70c641fa405b8dda016a199c8fb071905c61e08b6c80b7016c0b8856d010a1b04392822f06de0ccc5d8864d0ad617bc8148a850bee2eba2b6c05b02e20dbc3608361010a16ac37f856d0cd61c4c2da85750c9a4bcc2769235085a2f4c5e4464d959e2c145218b4d15d116d604286d50bc637ba2b6c085042615b22bacbf317ea2f5c2f786b70ce241b42ba89e48adb0214287836f0b562ec42b692f309da144409185b48b731c2425945b5841a46e44bb456d957e2c145838a4315d213b42da433386de0ddc36a80850b5606a46f7859b0b8a1244010934f267d05c604287210d920cca02dc08500b61934287856d0b72304427681708b73016c326856d010a143c2aa85b9107e48d22dcca85175e4a8c12c8a8b15d115b602d864d010a2e9c5f982130a1e2f5c23d85ef20da197433c82b117de0f2c10184168a1f170c430405b8c9a03dc02d43a5953e096458340f78426021202dc0850b5629842dc83a5172e3044276923508521444089850f0fa603dc1c9805b20f1143e2d5880a874b29842dc850f010a1984392822f0dfe491c2b6867d0b5613b41d2467d950a2ba412c80850aaa349c0e587d28a1f16e453080850cfa143c542467d94c216e433e80850a1e2252455c429114b155423445b58ce216d244aca61276a2ba2287c4ed0aaa143c41fc42908d119f604285ab0cfa13b428784290a22044c1c987d31017063c6ac8475039612d233ed30d1052304a2dcca6116de29e45f988bf010a16ac37f867d10162fd43928661045e17a492382110b662b742b681cb0b71202e53f8bf28cfb1554042464da19e02122e3d2170b6617a22dcc2590fa60f3469481fd1fe90e96330850f08520e922acc661010a1c940d48559004a405a2dacb5d0a1e182c510456d8cc23fc405a84d31a9515662d581a926a60f341e882110b8a171c85943af8dc24212199c56d205d05c65f9918f179103de9c883cc812f190c3378a20810b0ebc29c80f7010a025c60b81710daa0d8436486d306de2bac1c0811306662f64251c5af0a390cce29c85092342305431e8533050a05541cf4171875e03dc042809702e2306c19988a515d616bc1eec4f506cd0cce1d780f7010a025c60b817118362f6429f899f06662bac5ab8c150dca0d8c1c08509250217ac31e82852046247a1d7c0f7010a025c0b88dc0812f03dc0b88085012e30c41d7853b0a822f9481989aa875f02140b880f726c2025e25186c90daa025c2d785590a7221b428d9221028610f48894097810a0f7425186c1012e03dc1d786ed0a762f3c2db8f5b173e27945fb8be6875f0f7425183770d921b540d48861075e23542ac457f8be61962251c57f010a128c2d7809701ee13d481985590a820d9c4a7457f87ba2254251c3dd1472025c07b80850dda14ec5e785b716ae1c5c5488be30cda408c31f43dd812e03dc04284a30daa0dbc46983dd0b5e16d2251c09701ee021425185af150213d42bf85b586ce2b822bfc4a3028a16bc43685390ab31bb404b44a3812e03dc0428a6107bb1bb429d8b6724ca2f3a127c5411315025e04280f702e2025c12784a30daa1b4c1ba83dd01ee02140b885588947093c07b8171010a025c51c83dd980e16dc7ad8bc125262794619424f81ee05c40428b8d0cfa03dc0b88085171a025c54085b881ef093c07b836f07ba128c57743dd849e03dc1bb83750daa15fc2d785b50a72147428d814308521934355883f07b919362bf80f70daa16bc2da85390a3a050c28d824f06de0dd421e92d28b6b1bb40b8824f01ee0dbc57986d50afe16bc54783610b6915fe2bf824f0c9a4ed45d18a6e8c9b15fc9da85a501ee1b540d4859b08ea1b242f7824f0da6195c9b3866d0c6e2a222bfc5ef049e03dc1b7836115a615fc8948ade8aff093c07b836f012e15fc569853f129a082c469424f81ee0ddc1ba86d502e2093c32685af115614e428e851b0276050c46c8541087a202c88948d992220f72455c6ed1156093c0b88a9d0c9a16bc07b86d5158522ae12780f706de05c4441c6ed1609193612780f706de025c2bf853b07b72b8c56c424f81ee0ddc1ba86c90daa093c441864d07b6093c46c85410a764ed410589348c9b03dc1bb83750d921b54455864d11b122ae1ed824f01ee0dbc45588d98dda093a0adcc0902b5235629c820b02be14ca455c5410a76082c4a4489d8b6617621edc24f01ee0f6c1bb83750d921b54441c6ed0c9b16bc29c92210a3a146c0a183dd887a00ba1edc0f711a6093c1ed83dd14da16dc376853b13e50f761ed80f706c2230a1edc0f711a60dbc127864d0dda14ec9328ab0849f0f7412783db012e03dc1b086d502e2220c54285b7113a3d6c535489da526279454f48838b5e16d21eec0f706de05c41278ae907b6025c2f783dd159e11ec9b38b010cae19b45dd43dda5263114583424f812e16bc07b836f06ea0d8436a8171113a06a42cd85cd049e050c1ee85af0b6a211c96645b58bde4c621eec5af10c64b321edc0970b5e03dc1b086d502e2220c45588d504b2296c4248845150a0e0408983fd080221b429083dd07b614e421485d90bba476c2da80e30d32417246ac5af0bde2782455c0f7012e220c1b7817118062ba2441d033113a06a42e790c12561093e2d7852103b612a472140f7849e) (ReplayFast.packedGroup 6 0x4ad450e86eb0dda14e47558a1b0c9228548e5844d087e099c13c8a03005e14fc49181590dca42162808532a0ff0d2c8428a15214241fc50e50a1a56a0eb43918a17081e0f548a186af143541fe375864920fd42161a5827305ee41ec50e86eb0c3617ec50b864720ff4ddc50d507ba56a0eb497c4f4181c6130c82f460f8bde3d0430750798dfa48ba83ac05916e9414e3319242a08f0c0c9565045879a1b047e4866906b921c60ec87128fd7332c43887eaa083073c0da503b89364a2a814c4cd194940762608ca4a037131c20c845ca02b041c67f5013804212423b3c0350ecd3fc620487129f07104c2868432911f168494d487d80d218fa427c25105551ff60d49354844b1b8c427822511d63fc444785410a76213c7c1887d20661ff27c1cff10a72299c873488f909e223c5338f829fe3213c376888f242e1bb42d986e31f07439c2a78f82911f1b8c4474fb184a20aa23fac4cf04521fd27b2cfc5100533ce316871690af245426d889e90a71134918484f8dc6213c429886306c6153c9948cf290a7213c3728853019a03242a790e70ba21684363836690a723ac06680c910ae3d942a990e70ba2357c2268fc510a53d967e587fa909f1b8c4758f6510c637ac4274f659f6223ac7b28ff100ce0194011801b202a082c0a89013031940566f587fea02737ac1d587fe9fe323ac7e58f65819a03247d890e70ba21b8c36488eb018222fc7f890131022048c29e8f651d924224400821ca0271b8c1b1820b22fe20c27f8c02300360544105814e9f631b8c6d28f8390c622fc2ae885510213d96437887891d7019423892191b4a23aa7add0af00e13d261b583d707353d06472825105620bda78ec0a505f93c6e33687169e33197c785c44d23953c160fe8c6f24860fda73ac4c11ce93a2e1838e8a91ab169446a437d8b5a0df205bc669016d3bfe33392d8992f07f464b4e6181b639825fdc59f17f519f62d2867c9db7199c78d4d5f8b42357a5a6c6ff169939e606c9116801b017c00647f58c5a1fd49054e6d80fa41fa72cc04b2071395e5fc8084942328442004e438aba11c21a8c35106820352710c2732499382630c8f952375379e2768ddf823e14426ebc31b21fd37068b786a49b673b2471081631db5365606780d10d1513262648579246d36261a38c038d061aa222bc65f08ae495a095d113005e04ac0d285011805039607280a6888b17f42228618800b036c00248958b4a22526bac65f08b2495a6adc6350dad225644a859b1a4207dc06a4d4b83de0fca694d0590c72349e34182ce955703145554cc383d606ea647c057029d31f62ff8bd298d700bc0d291c0981f13fc2134c0382b20442545c28115152fee2e18db68e6743bc3994bf98dfe24da5fbc6e5256d2f4e32f861a979f1e0c3544bcd8ba2340c5dbc1fd07992ece0d2813103b52ec65d88f411cf20b5c7824bb197620b4c16c8e6c9763395c16a8efe975716cc6db467d834e19f25d1c03f191d2e561b7838e970307cc083815e96ef0ad485d4b75883a00ba5aec53b12b529b65368a42969b00b401486fd037641ec0688b47a1ea02ca593c3270d1d2b9e24584b295032a0452d4adf8b4a2b7a571c50102212b7e28281a715be2b86471859a95bf169444a85970922069c7fe4a9b8346165a548c0371a792a2e7e68a27151527861ef89e0951704c41c74a81962e467c5cb4a7b9eca3c2c1698f4894db2ab415a8b0494c3186c36985fd0bfe0e4c51cc131005d289e1b88373005d2886192828e93e707c487649e187c62c5a4ccc3d90e3526568e2839306e200ba4a4cb4f0cf22d2a49fc5af1f7200bc099851c926f16ac6c449298142462a09cc1390729247e1f18b089223040c08286d691b314dc08486d691a7031c068822284130824991417f83b6430c0bf81da912b16942ca47b9821214ca33ec5050b2d17de1f18aa08ab307f41fa44b587d6330a1edc5ab23cd0f063dc838c82e302141098170845f0eb43e1417180b614e404285ab02e21c94330822f0bd21b0410185591dce072c25b8d4b090e3fea0b8c05b0a72021425a85f700b602140b8820d11a505c633e85f700b602141068171112a0f6a0b8c53911b20f040b848d98daa1b242e3c3770ae90f0629f83c1276a25520b8cbab010a16ac101815f0a5e178c2e3817091a7234c29f8e011281234e7008a76912b14fc70089b48bef016c33e88950a72021425a85f70bde02142878bb111a640a497948d3957e29fc58344b5a02a12d244ac0850e424dc402d46ab8dca18e233ec05b0a7202141b788d3071e16d649f839280b703dc376805a8aeb14cc66d852c8adb19143248afe896b16ac22390490a4613e425a870903aa12ea25ac5ab0bd207547fd84b480b715b402d86dd010a16ac33e88950e4a08bc2da86d50d920dd428e851b0276050c214902f05060ecc78592330aea49bc7c188d50d562a7412c8b048d5711ec57486ab150923560d4859a912b15b444a867d00b61b7404285ab0bee32c478184f52066143c0a181330a360ecc46a86c906ea056c1418f831e1615d423d8ae691ab10a42fb86ff11aa4bcc87192330aea0964593847b221641b246acb0715d2289c56748d38406072477348958cfa021439085b50d9240ba2dac08500b616d4405c1c91e0519f602d854d0109193654c8259160117de54d8a9c8b6b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a724d2c53b0a7e2692959cbe925632fd43218beea55b1b6c36c9233024626e432189aea53b14fc4d850afa4fa1af435c86bf0c6e18f4299852d064a07ec26b90ae902b0d8c1ef8fed04a2205294cc6db0dba4a6494dc6470c922f8a94cc6db0dba4a5e5f3864517d920ae383870d105549f635c86bf00ce14ca937c5392061498e36c86dd0dbe498c3218bf5024e2c1a931c6d90dba1b7c5f781271601491e51586431461378638787070e1a3782921cdd70d4937866f08d9ca47b1ae4383870d0d7e031c7facff50a5948d609189b8a4671b6436f89b302462c027c1c0431f0515de07185769ef70f8c38c4edd9e663b741cc8f7a99f30e845ad460f8656183a2c6c6dd19f1108e211858d092d48be488802e82a7054c2ca521f85860f4290cc2732427199c30d520d81d608728f7c5ad08a6146a6ebc4d71bad47ae15382a900f20eca5dbc1f7176d479e06f86991f1d47960168025003e4bba8f0c649143d477636e86fd0b421c4a8e7c59f0b5606d2850c5af2141039602380e4a3533c0c2d3854d00ae146a8cac3e306d60eea8c7c6710cb138863338e20a317135c8b151858cca18828b8c101020a165a8b7c5af0a413bc603f807d1de13e9637284df114600ba588c3e3162139de2678e769f4303640384f9f8b5a148a79ec7210ac640ba79dcf3b1e7a3e7c3168fa49e773e8479d86251e7d3e8631486271f41458e193868aa2b700a40a4515386460aa28a3c57309a6163a8a0d185066d449e20c84c708c9442e0448942836707dc0d950ff80fe01f47224577860e15da877c07f06020b4c82f4f8f86020cea79bc7990ead3c4e33386189df33be43148f130c163e3a77ccef90c163cda876c0eb03da088a72fc1ed21d92f0e0248bc29aeb01240a74d53982a2f8c29d8c2c990f189c90687970f56192a534cd5308ca00443f8c0170fe1299620e88e290b3197c42c4a6380be01841cf4a5d9cbe49f2526c70905ed28d633182f694370e7c50d805f190d26fe1d58b5a926717142f448378b2e166c269841d096a470237ac0df243e01c233bc3250d0d03f65268a6b01fa1b143728a650c8a191c5318a69246243fc2268a5d221614fc818893281fb293453586f5146a20dc6ba8a690c92191c5318a650db617ec26f836301fa1c0c4df8113122246ec33b49bf81fa1c444df890914b926fe5268a6b1aea29a43238a650c92298c2fd863d137e187414a8da508dd26fe07e87110e0629345358d7514d2191c532864914c617ec37a8a3506c6137c36d883708a246ec28086d7021a4cfc8bf89be81fb29345358d7514d2191c532864914c617ec31e86db106e382430d850105260a5407e86d7021236942994fdd897e138a6baca4d14d63f74532864514c6197c87f8f950dea20dc8778933224e297427a844d1aea14cc28f80ff2411449e5268a6b0a7e442a877c07908de46ec28090eea21729343768a6aa1ff29346d28a6a9fbb293453588371fba1b4487f86810d063694296853303f642be85780d4a1ff18fc5268a6b0d520a64864c9f90dd93f765268a6b0c6e19b488584f50a9e22242964bc780b20a0a526c763075a46e452647638dc62f1a37ad0c914d60ea437a8a631fba1c7c53486430ec629927eed0c914d60ea47ee46f5875209dc1c686c90da61bd4384861aa19320dc8648a650c8a191c5318a6904ee197c7e7861b089a1b4c52e86ed0a7e24cc210c3a70841432687f8a630c9229a489390c9149a4ef49c950c9906e0e848648b5aa24f449c526901106b20e845ad836f054e07bc894c28d07ed449e3729127221613d4828854f0aea04d46c65127a24e1b4436586d30d8a44a4885d10b14b944a636f8837089e471494c5127a2162974372844f106e10f451393bd0c721aa414b838ca22f169c3928daca2171bb429f8933221301e472150ff906e09dc2fd861d08a210fc2268a2714ba0e341d38dfd126543be0ac8532a0a304fc2b4851e8843197c13b8f951f9e186c1c8842100ae04b40174eab8da2165c2cd842511c5286e1cd839f03ca055a4fbc6fd0b4a402a4efc4d3091d270e36a86c90a6124e64e189390a7624d24e9ca79151e14f44a149c38a8214fc53747d98b82066c84d87d891b327b4755905111b2270c50e89df13a6286a4efc3ad06b22d6c3ae82af03de03ac98149d3942e1c2433989d30656277c4fb8665142a190c34e49df89321c2450b89d3069619cc34883ad0cd6465c3ae86c90d8a187438c83d507c6277c23383cb0e8a0aaa4e9c3ad081e0f548a149c391b2285c75589c321a2286a4e1c65f1f8a285246cceab20a227b446c866306b2197c4e18a1513a62d6c15781ef218303ac03c821c91b327b4755905114364ad450e88d91c02285246cc70d0e0617ec475861d0dca137c94392612376135c28088d8a0a327b412890c1142a414450b92b5143a43bc7008a1aa1df414450b92b5143a1c24475866306b2270c4e990c9081d274e1d093b513a543261ac81ef0d52362434086ed01aa14e4857c0eb08e14146857905123322872857c3ad1f8a2872828c64520a142867dc851aa0ff0ac463f4eab93da41fc4e190a11d56286c8578a1d0dd643443248a17249a2852857d2b5075a465c50b86c90d8a404430d89d3142a09643218f0ca14309448508a17245228747e290af1429430612890af84ee3fb44e950a191d6) (q (ReplayFast.packedGroup 6 0x37c1828037273638e29d7c7110d5d4eae06f93a7990e380a988c30726214e6e26191be8ef31de48b28462a70738b49c0c2971c5d4c4634a833aa2c303848df4e3b85324dcc7164c878cfe315e14d8e2e8cff38d46438e3b18ae38f42338e330cfe38a471f80eb0c52104c26684650f7a43c483787cb221a38ac19091611c46067426a8e391c6e4e047168d5181c61a646a851619c5238fc3148c871c76119c719841318ae38f426684650f7a41bc8868e2b0cfe0e647178e31054607bc9cd8e2c8cff19fc2338e3b190f38fc71c91611c6919fe71f8e291c824c4433f8c86a62338fc34a9382990f389c9888c86a077105481d539b864203ac0328e39273603528e8c69723a14e4e9c980eb1c054e4e71f80d7006e01c43a480ef0f4e38b418082d306721a6471c4d2583ce078c7118e251a4a4e4c70153a5a1261d1471a93a38c46118a9cece2f0526389a3bac0650ee94e3603f830b21ed42465a4909098af0194075846703e238cc71a8e390826130471f938d09ae035417f8321064a38ac62b8e28a7370c0c07184d709aa38f471b80810982018c80d90f121ee079c0f18e231a4a38929ccc465272b18a471f53939c5a038c01b80710e82424c9ba8e4109aa406c71b539181d64334701938b806e4df60708070a2c303ac03284c100c64e2c00884191c6e4e349be84d5272218a4714832501aa07740f881ef1c7a38c42ea916127054e462608462a7174e2c9c6ce4107c24e0a9c5c4c108ba4df6075806509821ef4878906f0f964e2c9c08e2d26fa15ea9c5d0f10f96130426b8e3d0baa15ec9c1ce2d27030a8c717457b81c615ea9bec5d51c7a07c406a82ff06420c947158e29046218a432a537387c238fa92ac4cf08c5108e26984229d1701fc92a47a588ca1e4600b920a8cff0a8471745bba6e638ba1f0c7a51d161894183869701c6130403185bb08ca1ef487887890f221f2c325867f09ce35c41f090f68b771a5c18380e30c4a1304031801108c643c43e590f709ce0f861f085bb0e351e9631284c10f4a43c423153759c5a0c1c0718e771c522a4654882931c5d2a4671f86251522389a9b9c4cb02ea041c71281e11c62101484f9088a6e3482c71a49239242248c29d892ca6df01540a5526f8a7e15045ec4ebb965614f459f4eb38cc60d3c9374ea39d463acc1698ebaa6d327845888fc5161f0f7c1f18b0e96230f7c58853658d0e0aba9b0c9e126bf0f7c48f853b26af0f8c58652ed99564bb46d149ed8a76049c4f649d396de27d40938abe938345cc52149bb949e294c29d8a5a927324e44e94935926a4d5c4e0812313754d5e08e811f146d24d649a8919024e24ba54dc5a515350926016824917a6116a841c41321054d4e6ff8dd50c5a3532969c05908b53f7602781509bb3014c36d86dd083a4b4a6a8c49b1fb9065636d86dd003e065269fcd3f0c4e18a46ec4d3f9aa2189469f50c7a18e138a83ed07d001a4d3e00a845ca6930f440fa83ca93af249c503812313ad0e4647d8390a68b13d477d534186b20aba99bc3d722614cc62d29136a64709dc23b531f889a472c3888ce69f7f169c2b08fbea257199c89553198ac24a8274fc44d19cd385e33086a49c170b5c16a8e9e9c0b385c70282d31c15385e16a82d71c2d4c4e14d863ca55f1b2495753119c4e182c71946f98dc61be2805c66320154c3e09781590aa606320d9c02b0a06353c0d98594a613111c25d5303a5f60b0c97752fb805e06c48e0527d85f603a4052526f84de0bda91ac9a709b62612857d0af15b9457e36c86dd0dbe2c1c91a8bf495f31c1c38686ae95eb19144d8456d8ada2bd43238af8a15f10b45674de181c2037c6c041218242457c937850d1bc2048c37590aea4c71efc80d50af8db214e436d89af215e47244d94de18a721b6c36c86df1bc22bec85791c91601378636f85390db614fc97d894e8243457c36c86dd0dbe04843758adc824349bc8af86d90dba3784090915f02ca05a42a08da70242174c937915f0d8233a463690ed080a36e45c083cd24c5048629c927d02421b7436c8be1215e2f6c36d8fc517b10486937915f0db21b740908de18dd6264a090c539215e37849818121022a457c36d86d90dba23045f48bf50a862fbc45e87d126121cb412a8c8ca61317b430685ed082618ba981d15f0dd54bee36f86d912ae42bc7e28950a5db457c6d352dd89823f5e7eb901aa5a712a422d4d4781ba406c24e8d46a57f0a3c152411b8e1e1b6c36e841d0b1e116c2c8811aa55b079493b517981c245e294eca1d024e2f827fac7070e1a49f435c86bf1fe948f626b8636a4670f8c38d515f8a7249f436d86d90dbe49bc857824f22be48f49569232a47b1b6c36c86dd2565457e91e87070e1a457a931c6d90dba0f8c595523d8a7249f4857824f24c64afc29c882b247a034485787070e1a370294cc6b90d7e07c40f68530a47b49f491e80d4a4c714e493e870f0e0e37849318dab0b92341a127c5390db6093c29f92991bc24a744d492cd8c8e26b294cc53f0a762684322899e849f14e436d86dd253237849658645049e2f62965cbdb0a8226321cfc165073d4ab69568afb0c862c1a960c95704b226ba4d0c53b0a7e268295fc6db0db21b7495986d90dbe4ab48808af2a4c71b6c36c86dd0dbe207494e9263125a4ade506812313b94a7694c86490c8a) (ReplayFast.packedGroup 6 0x1ecc3a0810e88c3067c6438e0300724332001c2311c4638c400183e1873238a2001c19f219a321c701807f1c56004400180d70e8a01c43a090932765043e6438e03021e067a197c23d212108c60cf80ef1c6a38b41188e2906060cbc3a09093213a4e5432a801708c10cbe6438e03033e035c085867f02be0584039423182160cbc717419f833e38d201cc03926f9067e71c819f046238a41818c871c064eac26093950e750c462c381b4846308c41928e41033e38e49b98e34846338e4034819f0cfe38fc06a83111c6a0f84118828e862338fc71a8623097a321c701819f0d324eac33f83e11c82135471b91d30f7a43c48b287a70f961d2c2bd80730ba6058411183f923ce0cf471582d12045067e7168e3f033e0c443148e348623321c701831100d24e0c7148e351c5e0a747138229006e01c43a09093213a195405e84628623067c2728e41190e380c18893831c6a133c39d44e5990e380c33f831b1c7203549d384bd09aa135c71a8e371c7a474c04090f11a8600dc71382911c5219fc7338e3108cb101c1fa431d86061304314857b0f9643c48318c9e8613135490142bf8982314a118c32b1c82135471b84d71c7a10640408063274e12f411e82451c4e38ac1808d25211d043e06b8070821738d418e8e35021e38a401182311c82042c71e8dd71c5a321c7019395208d08c671a810f1c524e0c18484e4821f321c701810f062e0c947208e3526ea38e2087c2bf1c4a043c086802918ea31cc1188d5b1c8108c671c82311c062a4471a42319c7638d2085c4651c52042c71181e71c6a0c249c08e2d1c5e4eac14d82931c06389c01b80710e9608c48df91650c4648fa232d3830216388c0f38e3506124e5453442bf857e38c423280230cfe042c0c7802b003a0fdc8898ae2857f0afc714810b0732388a232c4651c820afc714810b1c460c9c1cc8e3088cb4e0c71a84cf057e38a4316810b1c46077c03e805f06121d848e3906f22ca1e9215fc029057e11949d58e2d0b0b0c5c1474465857e11940858e2303be01f471a83090b0a3904717829b1c7e380c31290ea8b0b0afc0148a2088cb38d401484cf1442390215fce35057e0c762608e38857f4e0c311810b1c46077c03e8e35061238bc14d90eb1c0508c618487451c5601fc8df419fa70238a2085ce350216067c72083251c520c84715823106120afc9ca8654857f042c0cf8e41064a38a403081071c4a0c9c71883211c560ee418d8e2d27561194069807d061203c4015878f20c6426c9e190f6833f067c3c7810b063a38b418b8e29062a38ac1189370833f041c712810b063a38b418c8e31062a38ac1dc83171c5208c423280d3061203c4015910f21360afc0cf865327810c762c28e29190e380c02e81071c4a042c1918e31063a38ac9d58465018a01f418480f10cfe4e643b08cef02b21e9c0de85bb07f2086a2ddd3ab262238fa2c2d3992756119403081071c4a01f418487f088cb042c06281071c4a0c2401180b103c6078471e8e31197a321c1918e411c0638a473b8e348217042c71a430b8ae6125a085c10b1c82008c33f846501aa0c2c714830901ae13966438e771c05042e2328e0f1c62042c083802b18e62c9c34586231c6a139471b93bd092e35042c28f0489cb008c33f846501aa035c1858e290612131c643873b1c05119671a830b1c524e0c2dd8e2b097a01840838e2500fa0c242328e4109ae135471e8e3703c61392232c231097a041c7128309241618b43cb8e8b22ca078c2328e3d0832134c71b45bb8b7612f41858e2900c2041c712807d06121d7c3b090f70f0241bc8788c571c8238d4316879108cb12f42324c5781e200a426b84d51c7a315c71b4e0f820e389408480f100520f549db93bb0f024e4c26b84d51c1e38f29c9d3bb0f024e0c0838e2507aa0c2c714810900524efc3118e352726078418480f100560ee474593c3833e131c9e0c573092e38da9dfc68f276d383e71b8e0f07724e4a9dec4970922168c2cb53bba706041c71281e1061638a4030807d06121d7c9dcce39098238d29dbd383276d4e4e9c98e2aa76f39040838e2503c20c2c714806100fa0c249cc87f1a1ee43c471a862d0fe211929ccc4cf1c694e4e1e682ce861738d4085810900520a3c0838e2506120c2c9c1d3a71c71315e70783b5059d0c2e62b8e0318e631d43bf8e41099e188c03e85bb21d50c26184830b1c820c1c9c1430b86120bfc014828f272638d426a8e370832135c71e8309017a03c4015801d004631d4639862308ca1edc84d830b076a444c707877f021e3892185c2ff005219fc1678e2b06160fdc718539386120bfc01180290cfe03549cc82cf1c564e4c9ce539985fe008c184802b003a00a463a8c73222614046adc28f0eff18cc6ad430985fe008c014867f1c520c4418183091c8238b4715877f059236c4345477f9c520c3c71882ff0cfe0fdc1888e4109aa38dc71a841909ae38f41848e2b061e38c405e80f1076a0f1c7128e0f0efe43c49cc53b38c461f3c71a539b898a0c4c87b520386361dd2006c00d08b919fe71c867f098607c471e467f9c724e9c9d9939b1c52077433f81eb03de380c71292031c614e9e07093a6a767188c9cd8e2901a2033c71f86270d1e39029d8c24b059d4e6e0ee8c8703d607c40f78e031c4a38f4718807d1c5e0a5c1498e2d1c4e))) (q (ReplayFast.packedGroup 6 0x7246a04b0580f643fa581c4f523512bf60f9906095ef019472c4aef89a62f3244ac4fd11292b9e02f928495bf007456f43c186de0f02572c01d18952b662d18ae69597199c9cb47a38f4649da55dd36505592aa607391a292a7039c93f431180aa40e20e8c1f70202074418848838b223fea3afc72520790ca61948ae48b1b198c2c6450b810a0ffe3348fc88653142c56c88830a7213d41ff8aef15522c144a98b0319622b2c26d832916862bf43af90409553220c29c90348a17220c1ff8aef0a7614f428549d98e4e0d647f7495386b248a458287271cf61aba441d2291105216e36d918c8def08fc8eb450b8dee2c12194c5b307fe2bbc28589d912a61f7458286ed0a7214ec56c83290dca16ec57e8fc515ed0ca64ec89530a161f7458286ed0a720ffc577853b15b213d45208aa920660ca427a86dd10b6485c55d807906b24c3c1578243005e10f46e54aa9a42e0eac55d4a41827a113c28f47dd8e3e1f724eccae507fe2bbc9148fcb16091cfe41e85328a17142c57b8b030e7e1b9437dc5fb24221bec31b473fa4362bf237dc3251c45142e581921b15fa1bec3248b05256a142a37bc6f712a51bee581921b15fa1b9437d85eb07fe2bbc30684291b96485c4a98abb1f964ad458246fba47a49821ffc3ff1e09155e21e851a87ff39dc58186eb0df629041ff927315750ffe1ff85b326420ffc2d98e7716061bac3248af724662aa437f85570e7e0eac4a9473f9cee1bac581875f0c922bdc3768e8b0a723d0c7858ad88aaf1ca436d83ff0426103c1ab82171d16177a1ffce7707fe1c845828b030e522aec2ab833114821bac37dcb030ebe1924783455787fe1ca455d83fb07fe1ca483343ff87fe155c29c88828aaf155c1ffcd1f157639c41ff8e7716061cfc7e98d1f1576084c4ec83ff0df6411c847c6e509ea14b2823c95315b214fc37446fb9cee2c0c37d8b050ebe192457b8a191c422b2c52090711d164bc237dc3ad0df5347e73b8b031a3e411c582902f0dc2497457e504796061d7c3248af71c4249cc5204d1f9a3e411c831c6e1205d411e1ff8afd1cee2c0c820c6730d353f4e10b8ae5a3722aea1ffce7716062b9410b8abb07be0ffc34b925a9e6f19a48f44ae595ca2b646d6c5a71b592b964a985550bd216ac2cf89d915ca047c79b4f438a7e40d45824f37a1c214fc22f8b049e371b6c9154f079c422bda782d0cf16093b660c78bfa9cef4ea45828da527521c9473b85e90b3e2b942d589d90b4e2b64582910312a611c40b9852e9d171bb43888e8b1db13c061338c868e7f1cfc57e4ed9a212254a745c53f1d3e2b6273dc6631482198456587111cf62bbc37685390a76150456c895310da40cc08991ed13b139ee38887091cee4d6a480c6dd12010ca64ec86ff0dfa0ca4554819315c939de2d9885b03e2172428583491e361aa2738c22f1609396e333834b26951e1639387849c8338ac3a283ca9c7f38f461c8679187538f63388673186d18c62f986790c6138ee2e78a9a85c3022417046038c060b3a71cc44924611d8633987609c6f490c3574e358b5a146a719c0ef044538c629980ff0ae938be8788ca49c5b0fbc7bc4e2b86460a3a714c1f507e9389e26084e29c4b00fc2198f370119388e26b868a8d47135c59346a18d461a8438949e9823a048c4f44e1f88924612709c01f0052052a708c0c5263521460a0813110a1275e1c590c2931b275c4c6811f024e25424c6c98d023a2b5a707c0e701511cde03e822b0e6e332a704d37d098248b2028c05500a2076a701c2b5252136ce0828fd287230e9c2d3813f0a3a1b5427c84fb0721356e33191dc82a7054c89b41b5820206d26a0c10103d606d2692c0e71a33013c0524cc18e161c448c44b478dbe289c5a386d6993f13543aa4139874e04e2643c8750c3931d626d869a92031c944804a0182822802639c66304e24c9262bce091f2a21d48dd925698a71c9c3318cc095c7289c1c94a918c3a1b4c1c94a698bf6346252fc6010c6d288633482fc940309ec01849db9402047c09189da9403282c08e8ada93a32744500811d15a1274608f812313a1268654f8a8f09b629aa494c9a125951fc626990fc81af035c73d8e5b05a639c23d2c709081d1e5e76c8ec702c6387a3c8c1eb24191e3e6d9878f1d3605a4709478f82ce0594708478586a6103a3c0c07b06020b5482e476988f616023b0c6430d351d7e57e864716050cbe034832e8ea713d48f7473b8aa621b213ec373026209f233fc44d0a3e1b44918462d8cce187a2ddc6c50d8e376a2dcc7690251161e2148a5e89cb09ec0a38392899f19a404244818e1616e2230c6ff0b190f863348928864f130c0f487b2857b0c9c853423180ca119c49f422789523c7a0cfc1012081043e1ef83e312b1042e26180dd093a15e40cd87850f02089c3a984810012023206bc0d71e860b5c78340d785b20b5478040bd80a62dd2001c003033e03bc71683011c560c0c71480bd01ae4e943a040d7833e03bc7168003060638a49c8939c80074ee4001819f214a38ba018c36f0725000e0cf800301de38b2001c2311c4638c41f082311c4638c40f28c871c0601740cf80d700061ecc3a084611c66043c01880371c4e08f40cf80c50182321c701810b051e188c5ba8e37057a38d2087c2311c4638c40f28c871c0601740cf80d70006) (q (ReplayFast.packedGroup 6 0x6c83a42bd80360af20ccc01b033128e600d9302944f006c97d4875803621d24cac01b258d24fe00d8b2e922b006c850490780363e92481c01b25dd093e00d824e86a3006c1a84837803620da210c01b084123ee00d8dd691ef006c62b48ef803631aa095c01b0255082600d8208912b006c44a48eb8036298245fc01b16e9227e00d8a8a896b006c25a487d803624fa43cc01b144d218e00d899490af006c47d48478036444a41cc01b23810b8e00d82e29063006c8dd481180364752406c01b2165201e00d8dba9007006c6d847ff803647d23fec01b1b551fee00d8c788ff3006c65e434980360d223fbc01b1f99035600d80d4805f006c017479780363ee23c9c66922751e3e23a859c8c1f063c15890ba87af19a405082fa875b183c34e439d86d60f5c7a486ed073a14fc3c9433386d61ada112c42d261505463fe88d4819b1b5446a40cb81d20d7a064c5531fd1030600d833280d3006c7804067803647cc6f782c30a0901960f581c90435009e2208e34804b312c0ea8149029a041482440238036050451c401ba47e006c1d6801b233248fa00dd18100d2032474f8025249e019491285392492006c013845b247e030420682130a16008c0a78359019a032c345887d00cd01a600d80c9247e3a7c0118025029e0e849164065a47e006c74f80c9004600940a783a100d201946794025a47e4604034840b004a0e541c78b95255e489429c806780ce23bc374406790f20f8c4064025a47e030410988eb00ce4604205924906b20194012844908e214e40a887970dda215a012d23f2302102c1a5806900ca006c01288f682a33a7c3768810819303042d78ce7247e03241d0854f0182084c11240c9888e11348c0923f069601a4032801b004a23dc8c0923f01820d64034806700ca05141ca838f04264abc20388eb01921e5c42b918100d2019c4778edc81933a7c40888032441030674f8f65102248fc06083a11d3e0194011801b0192052c2a7847081831fe400d80231d3e05240609181247e0d2c0518151102220c4431811d0006022444f8cb110aa22fa064c0c90182019c032878f0aaa08720a8c8391d3e0544403925682a320e474f9181247e1fec3ff87f71b4a102c0a84839a302006c0118e9f0292369448147f98036008c74f8149230248fc1a588470ff2240c2aa854f11d637ac41c480da30248fc1ac89152286241a401ce9f230248fc1ac880d074201a40328649055609dc401526b88261fd292bc54f0449240e91f806700ca102c3c748f785060aaa477c277247e0d6448188f711de240e3228649120523de91f835904ee23da922c7271fdd46067b2924510c648fc98283630756204403284710a9e460445f5245a47e01a403283a1055948f691e8392a487400c73a4fdf8b423f7a91fd225247e1554475523f81923a7c06085d3044548f636a85209b4309bc6d050e782464daa477c64711dd3d9603290c8944302845104e9f8aba4892679c2770555201e2d38561248a3a7c7b2880682a3439c2d9806724960dec2838deb11d6054403480230036053c7618ead24d633cc4035237828a45bc917c6d5071d05461068150a45b01a403282aaa457169c2f4522180d2019c76e521b8cbe3f3a34dc66f0d353eee27b8fba9e170c7c785502184a2387a2b3c44d0ace40bc384870b2041482e2d78522a4071b1436385671bb519fe2b4867ea3df416417a4f758d261a647ba51e79a5643542d483b6a0fb416417b4577898a15da725cc070b6e306a008c0890005003683e801100191de603d80811c95055e3bc8156a3c7198c6ce51d19f7214828e3c42d094d46de60d8c331862392460351a99e0a147a282c5050a0600ba8c6cb9907ae2d428c4c4c50d2e139a896c2d51d31443e077840706bd44360f885e8a2071a4c4d68af5137143fe26a8490963701f458d4ed580be018476a50fd80ca012491741ad835a173c6db50f5809a116a7d4ca9f22862a627b8c9db1256049c4aa4f5d898a4742705ce0b00053a5e7ae8e9705aa3dc27b7cfa90d2a3dba876c3ef22263b9a875ca99153e190c5494ad988762b62802d0051899433603f830121ed39ee73d91e3203512de39285a90d5e12dc07490a493a3199c4e88edb2375429e0fb84d307e200ac87a50a5896e46dc259509d8ac234bc2918dc909f605226f3c53d1bcd064e55989cb03262a82848c08305e941e6396878704bd065e06e8196a0cf064c8975061869e3fba4e8c9d10c31054600d802300ca05424e8c87504fe18820a8c1510319261e1318271005d1cde2098736929727444c381271295065e24e8196a08f13d44704197897e065a81ed03d256e047c08e8adca07b264c496812712ad2ce659e864716712c965948647164940e61b291809fa7309c29e8bf49fa32da433c8b6a9f9330845638c24844b08949104fa184e617d27a1c3d922593c2e36486c10d9e1b549d84793877a0eec626879322193c1e36986c90d9e1b54125905923ae18e2782c12f027a00ba745c6dd268906ce24581b29267167c4994adf80522b7a0b8c60702e1016e303805a800b07840024e7b898e48da520c569148139de33493149ab71c9c6ad4e718cd241e252fc6e514bd2f0e0b78bc2946b0d4c51a4e5980663e826dfc17321d9228e37288a29a83135488c4d258a9e3f4268fc5a11b7d312e0ea8d24979b) (ReplayFast.packedGroup 6 0xd9c52086e5158a1c14631464b92364d1449d83630c461a4407e864b0fca1e2437683810a72044c08e8119024a0dfc7f48f03100a08a4129932d07be2952402c36314c6201403c88151712221c5ac8b7316fa1cc423d85b709e215f207ed3b501fa4ed41b186ed070214e4089837f1fd2182c30486b709d64a841b387110e164e845298a5714a211ec9a68dce9277246c497835906c64d143118691139e192c3768789070214e4089811d02320494531837f1fd20944562880504a624ea402c97f1356267c40289970b6e1ce42788fc6939f0d64393836306fe182435b84eb275e0d9a12bd11704ae1aa24e6c5b3211d24be88b86e509ea17246c48219033a32da48dd345123624bc56a89cf146e0ca4560919f15464e7c04485ef06b227343058daf0562461c91c83ce939b1c9c995847508f62b4435486af0cda1c4432c87190e2e0ac41ea85b3079624d636a8594925f246c49783631fda4d2c9b2935a925f0d647f6825106c60e04562893492374dc449789d5268a273419492a31236300e8dc89ca923709441ac86ed0a7e246c562c3ab234d24be9b8892f128f1bb429f894e925f24bc9a293710dda14ec29f8c0306524a8c5628217128d24be9b886ed0a7614fc497894fa212253a497c53906524d14305892f180744244a6d1b91289252e884894c925f1d7c91f83ab128e0534497894d26560224601847b1296000a91fc359247e461e35483d5230d4dc67f6937106c61bb429d853f26e64d2c03c937504b220544f75375902a26f29b9c3f911b2085c49293b512314dc609386ed0a7220fc9b5534599624d129adca4f04b22d9a9a2d38f268a4d6c9cf536580f220529add35b1fd94d1637393451bfa1bb429c85212212248a9add10906c64d2e49a8380a68b4bdc8848dfd0dda14e429d8521129948463729210a5b30d8c8d084eb06cd2f3e331834f25b209cc5e782fca50b4a1417b533786c64cda42cc66d10b148962d99224827309dc09c473b98d61cea20bc14d000507d642187d303ea105a997c7251a6d4ca634086a8a64b4e14154531b888625ea98ac91102954c16494864713492f562268bd4a60709dc5484ba58c3a2e9428d52fb84a218725efc47526cd2f562b08d2f0c3a2e9627c84fb25f5260e4aa82771305266e4c1853f17e2387c9b38ba508ea2d046888bd4930726d49b38e1f08ea260c6888b4113352cce4b18b29265e2cca4d2c9a517be15044c852fb84f2099c01752f1a49a3e5413c802e926715546888933092146ae0828c8e8c4313f446a461d8c3a188436891aa9523187454885fd0bfe051a8a6c4f30be918662aa84708623007422c914d088a1b6c30c86d10d961b1418852ef826645ba965c54f0a6543a6164831521d14b1e41888750c3131e6226856918f12f3e8d180e9179d4ae614a9210a56f238c45b52859a620be263cc4450c321b442ff8c78a29b188430d845910e93b662ff8c6a973f154c3a94a71a05a2442508cb8716b22dcc5a08b888d1f169c3928561221a375c54a86a91c221a3a502cb6713de29544b78b590a7e047c044851109da071476c8b72903b20740a68003142237f45028a7101122e7a508c92512fe022449d475fa36a039423947598c8a26343ac8a0715ae284453947598c8a1bb429f892712a24f3449e44b78e4a1d7c3308759096d30a68a68c289317267c29d898aa4ff10f443e52578cc6200c357524f8ad240c271dc4fd1c75492639387a50d4d2b161948ad315d64a8c562523f8e4e103a0a9c4f70b42054a49ac81d04b224d2916c681245948f6815863e98071c9c2cf8df3221a171410c80d50692300a8e8c6dd0dae1c1428e51a5889e11cc024852288ab11543544e1785860bda541cb7d15062dca22ad1a515f21dfa0a3c14723a111062d684550a3a146c2208c6a88ab16b427c879718d61154291475f8e4a385a290c7250cc22dd43af431186221482916c68301a9478e1a791e2a44b11d468f5221887a00ba8fac21901a947ce26b831b01a9475621e8d2ea3a304d401751c19f96253a8ddc113121104b61d08b9506de4044132827521661b7c37f8b2f1df621fc4288135025a466277dcb2f1df546ae388851aa35313fc43f519986de40441d082750fa62e548c0c1010295444e21490ed89b641c2859c36f07424062850c1fd1dcd42461f1923aa0eb33e4826c1ef209a08727e6c5b31b593ee62a690469f4b063c2d28db69ecb198c9bf4f4987c61c6c2d983bd031e223a782d3291e053c0615a8a489dbb19c41d647938b521e4a74fc24b059939ee1ea89be8acb163404243918aca0e42508ca11038d35b61d58d6c87770e841a5826f202235b48d5836107aa044c1dd81c70562424272fc7970a3909ee38882fc84d3148491e84fb09f209ec134802e869b0cfc1a680d49c6f346417a4e358d2e3e326ebc0c701a2086a661c5af1fd2147427d8cc29b7715e473d4db386023c82661ccc303b536c60fc85369b572e0472f4775854e1dd41554cf39c260e4a49fc357127d32f607480a88037006c8e84c8780364ae2282c01b0a0931e600d91a88623006c18849878036261a635c01b1e09274600d89d098af006c8764b75803638da54ac01b15290e4600d8390968f006c6434ae380362b8a3f8c01b0fe12cbe00d8db290ff006c43f485180362142545c01b168d02f600d80bc94c3)))) (q (q (ReplayFast.packedGroup 6 0x207648d8986901706bc40585990daa2eda405c1af0b35148683e82a886230d3c33182fd05f2098c69341b5803e098c78e41ab805600744818839058206ac06a4139916e166207ec0fd036a04e40c9c65f0b5e214c22683110da24bbc43a4139836a03f432f819302721c942d58b2d1b82135c6834139836a03f432f8139101617e4110c27711d504e609c8521036a1b6c07e865f1cae064c37386ed127224a41a388f71f2a007416680a713b20fbc1d9935f0e3239f47a2862705aa0b5c7928f6105223c2209cc1b501fa04e4110480b8da60dc41b9868f906248c2110c1b50db603f432f8e5703261a3c376935f0e3226ec110468f8326294a290c1b501fa11246e58e390bfa1b1432f85b1148e11248a686ad0d52125c3368889125d06d607e868f0b5e064c40e8725222e15848d2910d042616cc0da880b0a41207607e868f0b5e064c04286ed0a72329c8198347132e207446c91bb1279265e0a289cc927b265c575886f166d2076322881d127a1504544481da76a2bb47e589508d1f03f40c986e722121a3c39285ab04261bb429c824f0bd244345ba8703103a17243fe8a950d522c9c190832510860f2c8f291eb07661b54364837705060ab40108af6903b16cc0dac1b50e351a3e8848193096f1bb4210c9290c8a262a110d1b914ad06d65878645162103f60c980fd0e4a06d47f7865f165a3704110878301a20d6410d41b581fa064c0da8421096e0e4434744b78dda064c07e84b7036a08843ac8645237228123acd1b9139d10860da819301fa10842b090310d1d10860da819301fa12dc1a380a90842207432286ed0eb2273e5b4853f12e1108607e82218ade40c20dac0fd0e4a1bb429c83591b3a1aa4388866d111217a207ec1b50dda14e407e865f089a2e9463c8cc1043d03f63768193068e06d421080fd0442273c3228aa126ce2b1c33c84750b66496c68f8a82939f46e44b8854116fd08861d3822081fb10840c981b5196203f432289ed15422adc50885a125b103f60c981b5084246e45c3819319622ae407e89f08843064c3768a53146606d465884210c8a265c50a8aeb22f6267a4cbc541238225fc4d58b4125b216844cb442194a6108446ccc150a8226a2210ca33084215044e78aec8843294c4e78950868f1e0c13641b594c606d432f88f71f2a10841bb83468843064c52a86ed036a1084531865f11ee0ddc4f688d916ae2daa46cc53b11b127b61ef925b137719e4313932d0651236655a92f711b1108632f88f7125201e4210879d06c620541c089ed16d106d63768a5514c6064c0da8645154219e42f987190cb20f541588843137628545ec92f715d526ee29d835da3722d9a0dac6e71252354c03c835d0f3a0e9c0da435d8dce4ed440a89ba868f09dc80b8101006106d61b78b9506ba1d3c02a80cf068e09943e98e41036a06c4156807902951e763ce8ad6919f06c44674a638dda1b9c52a819326c21c6453186790c4e0e6c1b583fd16252a868dc8b8894c71b9c9b0871907fa295a210c3730841295e5bf853b1fa129560c987270dda0d6452989290c8a3fbc4c5d26f1315294e03c83ab13dd28ce1d08cf903de43044f7c359055e0ab4343832506464922290cee70daa475442341938a42064c4eac5af2066252a4e6d20b220a330a4e3c145246e0e3c4dec44f087a21e24a5c6e50a9e13d47188908928b197c36d8dc2927716cc497463b8c9609d4132863a925f38ec27e867d25a114860c985210dda14e46c487fd0d023252492c02b123713fc2ba4919965e38c2443c6d506e615d2290c193010a1484492464b871a0e540a088788c77008c43c838e8a43064c1078359040248b435441f983fa07e429742e396b607bc6c483f684af10ec236419383264c8c8dc888705c6064c12b891b0a420e9c1b791171e062edc6eb838b152a3b9c10d8fbb08aa18ea12bc88705c6442448c8dfd0c96445c12b81f11bae2a52325c64b149d14862aa861908d24d44290829b046e241a443c2e30326221c1b7891b074e1bb429c883d8dca137c80b8b8122da20f42974887a3720b8c0c98925110e24bc376871b0a722732443c3a7110d24be0878fcb26ad249637386ed0a724d8438d87190b6619b4999491b9b120d7248cc9731262467c4ac422180f204fc2b4818d03da08821aec36f0e9e0d7471487d28c972c248cf8b6a86bb0dbc3a78d7f07950b8e0c983a119f20d640f782e304ca09d448c835d125e1e5c803821d018a01dc325435d99f207bc1ae491986b201e410a82ad051a4ca406a47e586e233ca325c3f7055a0dbc22a435d9b1246641fb42e3854e1d3c8944193832611dc1ae865f05c6192c6ce829f0c31192e78c86ed273e37f429d894a86bb064c9a1847685c727640c9c7e50c96300c9a2891b0c961f94376853905c61c9488b85a7221a3c0c6c491a502260fd484e81c1087a145c0c788e306ba166c8dc819285c70b8c8dc8a3285c70ca4376853905c62ad44e6921685c71bb47e585390dba467c8dc8aa1128a1b9427a85331482372c0ac843d05c5221e03c86e509ea4c3c5208dcb09be48823f2c91b0dda14e41ac88f3139a1c5a325c64b0fca221c8dc89ee910f4ed48dc89bc8fcb192c48d892f07f223643f286ed100b150488489248fcb192c48d892f07f223641ac93b5138e17bc1b186dd0dda1adc2a084eb1232) (q (ReplayFast.packedGroup 6 0x44403c935d04aa085c40a89f084ab10a49b6425384aa0254129809504aa0634376853f136209e44da4255812a063412a92f7145a28a413cc36308561bb212ac111012a01e410b881516d906360c68111012a1bb429c86190dca4ae492687090e221bec2f4423784f229a20c6c18d0c9244244e2422189fa170c5a1418d812a08840888095031a08dc21d844b22121bb429c86190dca01dc26f802f0a022d0c29985c90b86172c97f810901aa0a3431f911922c60f4c599836522fe094e4c889db22e508de4528110831b4f140889109046e18642aa86e5083e43d2088c18d0222094c22682550c8e0acc5768fcb0ad22542159c111263e094e0c682550c922bac7e5894e831b04440c68253022209543248647012a1b9c60a837d0dda45cc5df853911b2044c2b48fe9085230a43e0425384a605640884253822232c412a86490dda094c4028a1484a70954324825322e60474884899e84a71bb429c811104aa19242a0910912fe136c84785b30bb5044612a86470222094c25b41198b4619a425d84b3013e0264244811884a7095408886490566286412942b38d5a1bb408882550d8e0e8c5694253a3e22b5208cc4b51471044612a86490c8e0254373811102321bb429c93051aa611246e4411982222864356411184aa191c04a86ad02320d8c12986ed1fda45cc29c930504a2044c6e4842905662f6c5038ba10f82136c23d907117a229cc27e8110856714ec8bf8a1684a72fac6f58c1c82331ab412a86471c420d8c37685390ebe1b1c3668bdd1152280c4568b9d14de02247f6917304a201041298119023a2ef44c4842900f24cac83884790d32137439c82dd1eb641bc1598e0d1c0a195414b8e068d9b1b9c29f910922fe248a363ce210a721d7c373853b0a82484488484711272248c4bc829b1d011ab612a86490a431bb428ed1091315095612a86ad089a147404a8af11f961b1a28ec2550d5a0636226851c82b31484376411180f21b9c76d8667243220c436986c502b2460c0c68111075607dc732891a8d8f3edc6e4895484ab025412a8af11f9644244aa42558d5a1b1c658825489e330643228c1e84ab1b9c04a8bbf0c6a0d8c37684f509e2191460f8c35101215042f7836722e61adc2d08119024a3fb460582550d9913c604a84f50dce2efc1b18c2b183230bc47c85f3234215041b391730b4204640928fed180a11ec27886570cba189c1158a1a8ad315a46e446c78d8e1bb429c83631fda182435b84eb0dca11c47f385328d9b11ec2788d5d20da286c1868a5c8d8f0254511836322ee44244d64221a2120882356c0950dda44244d2463594521914511455782263f7a290c5390bf613d46ed44378852372a00cc0190f3210da28ec6ed06c614e4272d2fb06fd12de3ce86ec86fb1bb429c8f99248109a61b189b5135a17bc8d983668443282c42a892a836b1b1c368926083233b5c0b38e1a81fb20545c5409581fa02540c881b50b5e0514134844f087a09bc43141b581fa02540da8191069e3acc366822106f90cbe2a78d8c84e311342fa4191836a025407e86630dce0d3c62986af0d52246c385827104c61e5c0bf83b303220cbc015813322de08c433b82ac865f03f4331834f0dce06d4629891b012a1abc3858987062310f467341918f061c2c00d8cb1250a06448eb80d1163200ac41c8101121106d604a8cb101fa0d3c04a86dd0cc61aa40da8311065e09bc75985211e0e3684695432f81fa0d3c0da86630d5e1c2c62980950dce0cbc25b41b5812a275407e834f012a198c0da826f1d660dbc27291c505fa0b0c0178d2b087a11b20dac0fd069e198c357870b18a6025437381b5065f09c4131879702fe252a00dc79702fe0524017843d003505fe2b4817f0a3906d69c3924f076505fe2b4855718d5025607e81b5012a05fc1f0834f237a088635486ad032105fe04a81b501fa33c421d83e118a602841a78a210d521ab4131898702fe0c4204ac0fd065e02540da866323c6222411088ea865f03f41978095036a22247598d8920b20b3c01489068c670694017432f81fa06d404a826f1d66222436f86ff06de00c416181ab90a23bea0bfc02b003a23bc84f802b003a06ac0d281ef18ad025607e81b50cc61b9c1a78889103a18cc06280c3018e0254415807704da082492b8c5305fa0be41d987010e160fd413182cf055a1e0c477863508e200ac236817f07920cba40ec34f0cc638841398c53123518ce07e91e311d603f41a7866318a606d444486e70c6612dc376853908e20a54451845b08d118ce07e834f0d521a046c486630d5e1c2c3808af918a606d4444881d0c65107e20f8574903b06d407e834f0d521a046c480d5111207c40334633892603540d0863322121b940f781ab079e2074174817e8c671b9c8f586350c661b9c8f5828b22120ecc1578995005613fc21384670ae9246e8f589038e8a0bda444c09b18e506d60da8077219106d60da80fd069e478c44486a90d0223ae3768539206210820dac0fd111206d2366c34f0cc61b3475948899c4239dc5e741b581fa478c88481b50dda14e421084691b121b9421d844b01aa137c017815d210912de83e91ea836b03f48f181b5096d1b363a2826f264906d607e834f0cc61bb429c86e5036a4a1444486bf0d9a1b4427f8d2926a22652444c6e5168614cc0fd8c870d51) (ReplayFast.packedGroup 6 0x1e7627b8ae1111d1e0615891948ef3359441747679ff622da3afd27913d225a23acc143026621d239cccf1117e0f82381ce2104e6199c97c82f68df70c147a046e79ee2276c4c846cd8d0a3e2a1a3c725068e1554886821a8d8f1b24443427d84fa27422b2c6ff0ac91ab60719188849308f412446558a2e46aa31ac5a5116917e618c910e8367168c0d945b580562b7a2c5c5fd263515d603e87788ad30f0c785453b8dfe2652290c05d1eb514760198e7881b7036c3c04231809a08c2284c3071eb913fe2d6930889f7078c3ec4249803e0922085c1e30215046e269811a89bb05a43b344b78dc6162a23cc89f0c951156392903e873b015c65c40fda1660d2c1d0901904de1b7c07e839c8857198c480441f829600ac0809171214228e21eed349268d0e8e17e82fb067e0b3a1cfc05708b50e761578f071a5646b21bec6e509ea153c2ba4367846e34ba1aed007043a03ac22a82ac866710ec2258a8a85032a34611919f167909e637e84fd10fd09560a388570729088637284df0441094e989846c81830e8436a84fb09f2030211bc44f087a051c3cb9318827f0254375412d9eea3dba095c28d0223365471192d081fb19a413c4095812a04ac81984f501fa2904828813f087a21e48064095825604b407e85af022202544ea8252825b08dc0958111025a191c32484f50a9e1bb446c86e507460cca11bc12b046e0e4481980fc846f025409581110b4e08dc4a5825387ba15b211bc12d025604442d386470c92252c12991b9170d04ae3768111025604b4324851c8257442409580fd0dda04440968649042608dc29f828117c908de11b89aa8257044409686490a4244243768111025a1924095825526b22f9212ac64904aa14fc10982818ce2496c5b34255842608de338925b12dd04ae09581110dda04b432486e50a7208dc26f822106b908de29c86e5110e1b7c32386490a7e137c110896f073a257c37f883d04de00c471886d109fe2cbc87e82808443221c1d09011071e09d448c41598aaa0882095c111025a191c32486e717c604ac6a986ec825704b408892a50c8e1924376853f135219c492d8217170d044608881590255044688486ed04aa04ac710823702220214373893924220a141b3837d1f96256c8cf898e86fb2b4c4c48363073e45ca1b3c53b0a7e268c8cf895c846f04ac1348277249a0e4c38182370bf61b6c908828b1df504ae12a837d022204ac22685af1b4a2e92095c367012a04b4323825506fa0444376879d06c63fb48b982510416107c5b4812b08562faa095cedb24323bfc97185fd08a204ac592442b8c8e02540428a73266e2c9220fc12d012a191c12a837d022214ec2848b7f0d6e0e742f58b39242602121b3c09504aa0d9a1bec09504aa0df42158367a60a1bb212ac25506ce11e45ea836701fa04b432386ed042613721b3c367096e09dc1348393026217e45a3883120960df420f812d0c8e1d643764367896e09a4825827706fa1b6c37685690bf608dc926870306cd15a6096864709bb273c196869524b512de2268fbf1a5e2a4409a84f90fed11e610680fc825b442409643d397e229dc8cf8b2886fb09dc13483a7071904b625b8479025a0f4c2d7809512960df225bc12d23860f4a23cc09507a611e409690e50b5e3c0c4a5811322e615b223cc12d07a615842d7844d17490f4e04a83d3025a0254109847923722db223cc12d012a084c6fe91b912e9107e145921084d31b4c1b8837310622de2096c269012a04b407e82770856107c23c86ed0a7e266c5f6447984d2025409680fd083e0dec4c189b084d304b407e842b04d1107e07e812d083e10ae2269302883f02541e9c9a50dd909a607e812d04ee1b7c2fd8269177a493421f870310f20d9e3f28efb072504b61b3812d012a46e45c5864517210eee2d3894a825b04b407e833309ea153c37283a3910e38c42da433389ea153c199436781fa04b41b382538ac20e847818b03208e04d421e825286cf02541b3837d89e23f2c57a89ac86cf03f41d0812d0dda14e427a83338dca38c4443838e8567153c847427987421b7c137834b2166406478382f6825b09e407e809507421bb429c89a50e520acc29f8bf117ce19142f78bed025a1b94594888706660e3c2758e30856703f404a892b136a26b432289b1025a258c8cf83bb128109e68dc82788503015c46d4279812a25d46fe8b6c84d30a04534425390f2030207ec0fd012a094c088856d17aa09a413c864712a237f456b427981fa025412981110ada2f540a6832915fe2b6c4aa8f710a7e155434286791da109a607e82530222085c134864723722ae2134c11101fa0254129821715fe27b455e42538222094c12ac5fb0db618642aa86e52422229426f82951062493428087030f721b5a129c0fd0222094c324894704aa2b52129c11104aa03f404a8adb221237f44aa418d8c6a191c8f040fd84a603f43248647031a04442b085a7234a02543738bd5213a4a9450f8429088e45cc1b38bbf09d613dc6008c29269a3ef212ac5a72212252a07ec253022202540c685a717aa18d407e83630702047413440fd80f2085c07e4253822206342d3894b249e063207ec363012a2f542d3836709d63fb435b860901f906360c6811104a6191c12a9173131a01e410b881516d109563238dfd04aa4bdc49342558c8e))) (q (q (ReplayFast.packedGroup 6 0x38ec0af8225028a40d429785b3050338fc38b41458b4a099401183890dbe05146859136828b1bf48ff85251a1636da036c12d028a0f941d0806d206a089496a85b30d9a0c4471e8716844b04b40a280fd04ee0f9414086ec80db03f413a826f04ca2cbc0968023028a0f94036838904ee09441d086df0ab6369411283d51c56459c4318fa918e21cbc4c48577254e14dc36284868aef156c71f886318e211d48ff91b70a4a15dc3218c3709a3467c5a542258ab614e459781bd04a2103c3d282870e0208040ea848509a21b1429289890c26303c21d82250eea29ac5e4919f163d184e71f86850a7211d48db85770c8613ca2bbcfaf22d6499a112c22514b22ebc9038ba6844b2f845dc8c1b044a3082268cb4923fe14dc25c85b30ba2447c4c48e3f131e034c1478f3b09a21dd45df44d19f0e3e7474c8fa3007e351a243cc0f084f119c15643e581fa04b43fd813104ca09d40d6cb2f120e1b940958a5e825b03f4137812d035a4662188cfd313710a064c58fc5125109a62168bf4835b03f413283a1026a095421e854f1abe401c7ff92d4825b03f413a826500da0e2413b826f074222b43858311029621441f2883d025a06b4268412d9296052c08088ad0e46401c1fc892b00ee087486a80cf03ba43e43468b05084e3b54096893905023a5c2bb912d1ebd04b6096826887cb01b41d088ad0e4603f413b82650e160c441c4885104ea052c3849007165e09bc1f2848709a34834495448780da0e84456872301fa0994385831104ea052c36f826f04ee0e24428848722e216cc3808525262a17ac0808b2f0b36401c38483e50a7200ac1289149092204fc4c484d1055a1dfc14683f708da10a42ec86110e651346385870921aa119c25d4487965e401c45687090e161c8c0a583e50e021744906892b24be251a1f2c0cf018641540d683e50d0e1b941cb853687cb14e408982ad08ce12ec171868d09a22efc1f280950eea121c8db44d184d23e1c71a897886230e8409a831104a903b671d8927112901b607e826f04ee03b414887fb11460e843b1829f0dbe134412b840d0d0a02543358e3f00da415a279cc0d184216dc4c744d181fa03b43fd829f04ee09bc36f84d104ae10343359056884f025421384f1890e257a170c4f109e61bb454982e1144913ce321864914560b8454c44f18dda28c41708a9e890f190c3248a2b181a419c5a543e58dda109a134c6e9084d03b607e829f08e214e407e826910ae040408283a104de09dc572826504ea227c1488345053e044c2ad82e301da1494243842923f2446c8cc825107c9121e27980fc884f28c45fa8c131372379c61340ed81fa0d1414883a104de09dc134885715ca0414171826504ea227c2ad853902020cac1c482510dbe14dc2d980ed07a24aac15883d5084e0b6c7d444278dd2109c323864926c62f8a213c5d909e103b61ab8345053e044c128842701da40b498a442789a603542e783e5085211b21f2c3e50dda1454958895e87cb1ba428a861317d10b8e372863f1c4614da134c0fd053e09d4015814b087a11bc07e82750056153c0a540fd87421d3c1c6837101fa0d6467c82a705c638aa07ec26907420e541c6874f07ca0a9c07e8a21123641f207ec3a1054e0e341b880fd12950f961d0838d0d92465c13486df072a1b3c3698371090e43f41b986d50e9e1b1c29c8467084e0a9c23a883b12d20a3c71580cf064a0a1c4aa815f07ca14dc2d9898d012a260c9b3898e931b035c3748e3f13423eaa4b4c6c90daa240614683d28eeb1dd423d8a85180e025c606477597e630dc1128c3084d325a41d0838d090e1b7c1ca86cf0d921b4c1b890fd12020d2c1a282990656465c13486d50e9e1b1c29c8467084e11d40ad87751c76263404a8989236e190c6108c0d1c9230da4b4c3a1090e01d44b44923924641b48db448787424d041d08487055d263e2ec8c20930748cc5a7448787420d141c68373130625420adc487091a056a4c6c6e91c7e1a744c4ca9f1876467c5a84983868a1b2436a83d382222eea140c2810d3a1bac71f4281850226941e9853d137125e63748e3f0d3a0f4c8708c1292d30e341ca86c70a9e32e239ac0210da61b2436a8c0f0a6e340c2e885a509164cfa399cb37182e416c54340ed81661cd4399829101d9257e5128c0720ce2d124adc6e91c7e3e324aac7a5215612ea4a8c38d05560dc4147494f87420aba4a5c8db051d056e0ad802b0929251e5fb91a9005d250628d87110c3d24f678f80b32132413c698492fa15a1e92495c8b515761ca446d4927891a0352491ca2f169e419c608491b8f4a312c2b482f4913f21e444f4919a45e147a480c299255d059e79781671da5189e48086270c523dfa480cf290c4a3cd247cc2e907a123be0158021029523ae65c839491b70314067821c91b300d40198002916b0ab4715840e915b413420748a99f123e043298f46825b04b47d68f730d2e3e9a44fc147071d221e334928290ff0ad453c486381a6448a428c38d071e01547f1483d8dca221c299838d071e14049b746cd9c7e1b32415ce3f1ef50e761ce8394903b1bf42d28f1a902b13dc3ce841d0b35201651083d7062a4ec23fbca21237a33c41f0823f00b2107453088ef0cfa43ea358c3e32285144e35885128fb316940d48eaa846b154c11a47b9805a0d3c4c386631c2d) (ReplayFast.packedGroup 6 0x744773407580ea09bc37284df02b60e4c09a80fc82b71b9407683a7066503f603a826f01fa056c2aa854f01da0e9c47781ad052e0a6c82c91ef08fa013c22d846c835b03b41d4806d0e561b9426f826f074e18f431f86d11b2a34548eb8c4f0a6e0b8c88f833f1ce238da0adc6e509be03b41d381b5124a1b1c1c983e5028e4a7a07ec6e509be01d4137806d01da0e9c1b7803101fa04d40da8555043d05068dc8b8c825704fc540407580da03b41d4813f0256278403a829304ea0e9c483863f0a0219b46ca8d150eee0d745a1412b81da01d41c3829304ea099403686ff0dbe251c91e81f480eb01d4095828b051a03b41d386e5026a0e4c36a837307a504d607683a7028204c40d68022825701d4957839d072501d603680ed07520e341d3813500ea153c1428539027e2784095815b046e377c51789c913ea3ed44f342378d6a0e6a03ad2af072604d403680ed07520e341d3826d00ea0a8c86a863f0cda3654627854f0182052c082813f13c20fbc37285370b6608dc4728e5317f909b603682a904da18fa09ac0ed074e1b1c09a442780ea0aa209ac0ed074e0e4c09a828b05360f963728e3108de015c5974135872603b41d383e5084e04d41be4427a53e06d21f2c39300da03b41d382a90222313c0da438d87820e32060c13f0182496c5c643c180da0dbc12b8031073b04c40a08906871b01b41b7825701da0e9c018838f0a9e0e321c7ce13202e05168c08075055241ac0a283ca871b03b41d3836f006203f40da4257851a408c1ee41b5a2da14bc925928709ae06d20add1b916dd051684f8cf681830304619412d936e19c44dc40ed8dbe04b412b85ab01da051422a83c081db056c09682570f8603b41b78b95204a03f42aa852f0b6604fc140415b84ae1f0c076868500da04fc1f7815a84db34541af40ed825a03b41c69025071e099413a8131035a18ea076c257025a08340768257828a0dbc0969019010906460699110828b04b431d8487028a09bc1a78eb320b20a9a0a2c48703221d8c0a24191887e486a0a2c06d07de0e74243802d059a13c452f813f04da06440a28429083a10ec8828719129214942f6860d0c2218947c98f511d0e194c16b8a9c828b04b4036839d090e04fc4e3819107de13c401682cd14be09b42088021028a095c354829f05320f942138ef90a4a25220a2c3ef0322029c38c894909e614942f68577085a18347a786111d0a09440a2457796c229ac7da8bc88a4b2a648cf8c3689e72fcc33c8bee890f13c4243813f0ec606ca278c06d027e1d8c4f044ef97e621fc5954487873a297a213cf910c163c5a1f2cf9b1f2e3c543fa8f388743190c1d64191968a0644549439d8ec60e721afc31b06bd0e76036866d027e0d9a1c4c67117e90dc693e82f6828b04fc03d89e107de0dec1c68f1106c2182401e82d704560514422825d0f0e1adc277872c86cf278438c4357a52e2fd21a3c3df123d095615785850555089609f8e3f24b62e4a096d109025906468cf8c30828b089453c412d84aa04b41b7874f172a406413a8370825b0d9c3e1812d01da4062096c12d00da04aa096c25506ce04b40a2806d07de15541ab883d027e0d1c4f0871103220a7c6ce4145873a23ac03a846c825b0954096827700da0fbc1b3855506ae20f49b4813f0d0a05120c8c1911ef104b612a836711d601d43f2839500da1554096883d1c223f6c95f4371a3021f4a1b5c64313710d9e036821e86af1b1c42843338daa0dcc48092ae85c324a44d9425585c2153c199838f026a099412a843d08d10cce1c489bd12310b861c6854f0d8d08de09f8982844b2fcc8988b2a844304fc4f0415b93c2051671f8f7c825b01b44288c4f07120444157412b827e25941b5813f021e250c4b29131136d044606780c306bd03f65c09167079903063388c3080db44241d0806d018203b41c740c180da084c03680fd04ca030413b83a102221ca414f8275029600ac10c812b08ce116c3eb8df30b664c84207412b914a01b2088c4710aaa01b2060c5a7046e03048be40fd80da1b7c80886d50d9e1b24369837106ce084c98a8075129e1b7c80886d300da1b541b883670d921b3c109931500ea0d141d0855504422542076c5550d8d01b61d0806d172a03b41ac8b5b028a41d2076c3a100da0e3c1b980fd04de09d443c86c90daa2e5413b82650d8e04440768863044a04ac843815f084e1cd2095c6c90daa07f46d840ed874203f4132826f04ee09d4036838f172a21e41b986c702221b248cb85390da60d8436a8251025603b406780d3068a057c14387350a6e0ccc12085b3031e056c04a8989131e32344c18a9322aa2d12076c12b0d0a465c29c828f025a0d5c076815b012a189c279415b8d0a256a096c4270402083c607815b01a904ae31e812b250d044636491970da61b54096811107aa08949578095036738fc38c4111a32e14e412888db02220254943898909e206cc5df82e106560a1c49592e100ee0e5c2cb412d8d921b4c36a904d02590d762d9871c844b33b419190dc825b465c29c88db02224a1c14786e9131238fc34e832b050e109c9708c0f08ea248c2cb85b30bb23f22036c3a100da2d6c0f7835901fa09bc1c4827504ca2cbc0968085028b083c43182bd0d5104b610e88db06ba01dc55d406d81fa09bc096808501fa04b409883e500da)) (q (ReplayFast.packedGroup 6 0x147e1e08b4b036630dc61c8bc51842136c28f85db079a0f3c2d986d50562338c6fd878f1819147e0c7852500622c045158bc51872308426d81eb14b24b6c0e0853917de044c7dd8fe90a3e30342149335186d149661c81b3046a14941a0821318420f045a582c1237a2f141e781a9181a338c61b45258402149204ec669013a1ce2292cc370a4a084c0d98c3907822d2c6108e49181a200436a820f1bde173406a452583660f045a5823508ea054461b8c0d08f60f845e241b387aa06ca1e0c3c118721346629823487831a4441542358e6a08d42688a2b22f6294c4d942358a4a1344515875918422a6461c8235178a022426d803116020d8c3ba89b30eb630b4326838302260f042534775823a071a3adc4d10eb230842928c39046a2f1426d803116020d8c54c8a2b178a0224253842922f626cc27a8553046e146c089813d025e1c441c18875227108d629284d1145600c4580844722f608d44d945258e6a134429291728eb300c458084d114561d3e8bd8217136513461098a99186e0214268473580622c02296c13f2079132e296852f0a02132a399c03120621c942f485ab2456053409f87111b3a0d6c1ac821b03da07bc238829905461f0c81e8ead1d820e6474d472f80620ca2396c59113bd13e628c8c8e89e713cc57d406d89f201b2391c01f22b51c7603f8ccc8dd31a4c271427f83fa2032135c27f04d600ba0dac3e3036a3aec374470391b201ba374c3e312c91b1e0318081098e43da362c64308691ad6299852f09fa4022351c08505951a3e0429148850708fc01882828d0f4a8c12889fb0eb628d2337c6c107a10e8633783a08cff242c89b466b87de02ca295c8471dcd14a64a182b512c912fe3728e30848714a42958242878b12fc24d87e886f30f141bc464781c641748cd82d109320392266d0a9212613349a792748c770bcc02845778aee076a247d1ff091d187602e80631c39184e96089428c1b00a400e82828c133ca42668f308c030fcc8a782f88b5b08948db458b89a617422c2d235137115de0f58e328153435465e8de5055d00464a18985029a40f405480111259111632f88530cfe111476c44578cbe3e5422b858b005d159e2db85d6810f0a0c5e380868a6328bc0938bf28a4b2fbc0938a2a8a2729e409389c889f3000c70582d91d5d0d564e4811d1285050e2a783550286113c8b744f3960e190c58044f18852094407e44bb84960dc2243c7b9005d11be2d684b288ab4814194443f858647921aad27f122905fe3cb817e813b16c404e8354884f06941e8441f970214c21f2cc8f0975074689a83e0836b07440da8b2087a7049c1c141198cd22b6408c43c1885208da13bc27707450ea61d5834b234d0e9e1d58359234d0e761ac86a9222e367435187a48727168440a438f8b421e72034c01f00d1009e27c8026871b480c2b343878b4e42721b9c4f525950d9e01891ea804b013c0124231887a08c2098c02b02622b8a1a4c349096a103a13bc04f04ed0d76368875922dd0cfe1a5870286670d2c39742e38a0a20da146c4d71be509de1b88d19018a0b3a13ac729126509be0448a7884db079c3d14269963e11ec59a42658cbe367212bc99d08f6261211bc5531b1908965e08c0708f630c20fac24319f90146028933e83a315045ae41b58a7e25720d6c8750d1d06ae226861c828f09a45e5412b88520cba07ec61121c617b461b40ed97d214f460d4075805e2cbc07f853080db382c74e403180ea01b407683a90062030609f89e107f901d603680ed075200c409f8075172e2c5c0608a5b0f023aca060c9e122962c5a04bc3df26ad00c6018836f01da0ea4036813f23720302018c36f0dfe01d436f809701fa09bc44481b5035600c207ec09700ea021409586830d021ff204bc07500da03b41d3809704de0d3c3318eb323c606d401882fd009e1aa41b7815b0dfe1b7c3728947165e180429b8147176e321c07e841f2011025e03a836f0dfe03b41d3806d04ae04ac341868107ba35fc8158e8b012d04ae036836f04ae18fa04bc03106de1f9480b809723022a542134097819e0b249a4407581da0ea40368075027e025c61d8b99025608dc5a88e21233e2a7a095c1ad01da0ea4036813f012e08dc5cc409780da03b41d4809703a201d403680ed075204fc04b89e11c4204ac38c867121b22a720e8c13f13c207d204bc13f01da0ea40e88097044a08de71f925a844b01d413b827d078105161589290812f01d413b8097089a2a4204bc09700ea09dc018836f01da0e9c1d4806d0fca08947208451028906d616181b4844b46041e683d503eb450c112414581da0e9c03a82770fca00c41b7806d0dbe2de47e786d10d8a199c0a28a3a83a301b409f80ed07522e5c0d68b930be619c41b7871907aa0f2c158918e835b01d413b8e210719025e03680ed00ea38841b7825704ee2ef401883a7089a0e3a03ac06d01da0ea403a813f1c7e0d9c03a806d027e03b41d48e3f012e06d415881ad1876239461941ad80da03b41d48075012e06d4158836f027e38fc0d681d124ba239461b41d194fe30c20dac26f00620dbc03683dd07a2031419f847d05ea073c68c41ad827e03065cb8b571725025e09f8e3f012e496c5cc4097818204fc0d6925d172e025c52d41ad972630e49398a9882b72e044824135885a144c8c840fd976e) (ReplayFast.packedGroup 6 0x1a6408884091e4a0784182864682230a9c79180e31d5a3b7c07a81bd1a7234ec207863b192e126479881e30fd101966df8555000a36fc3e185d303da00c40ea8ead03963b7c79484c11e5e2fec799846900961eec878877d0f9615ec7918065024614fc574810b264e189c11a410b91f60c2479885791e5501962e9803d0a85012e794901b08c63cac64f8626807b025479940059cba01940f58edf03e23cc4794803d04ca3b4c1338f2b000a3c9c70c816702c63ab428c805701f207bc792804b06be034402f80dd02c234e469d810b05b606f40eb820119de1a8408892eb1e410b6e0a588ef020a4ef201ec06503e23cc40f58edf01a20994769804b000a3c9c72e816108ce0a7c79780311dee05947948ead0caa00f40a68447111e163c7958267893a36ea01ec03d01a206f454d8d4723623caa032c2651da6012c72e80651e5e059c70c8f3305b6099c79242db9e520d7c02f80dd00f6079416d8f3111f63cd4313877f27350b6e79480dd0baa042c1848f2b058f12747eb410b8e2a3cd2032c0051e4e012c1328ed300be397406e816101de34e469d84671c32058c756805704ce3c94163821b1c6601940de81d70bc2179c76f87131e6203e4261810b19de3cac790841d062a0b9c41c82ca858f05840028f2704ca3b4c2338e1902c63ab428c82c704261f4a163c04b081a09947698d3901de05840028f2708ce38640b18ead04ce3c940f2805f1cba037469d821d037a072482b8edf01f20b1c79884c319de3c8418a82e70d450b1e06e807b01de3ca42608cef1e420c5464387f11e6a3cac18991072189099e18c846484cb3974025835f01ba3ca403181ed02c2313c756803b17023b7c0df815f01e200ac00e802904ca3c940f08cef1e420c5441c82c684cb101c0c8880681b70c6c26a819c810f03fc27c404b9e4600147938e5d01ba01ec0b080ef1a7234ec01882ad08ce01347978f33054e1a6479480630982012c76981651d5a19541328149029a00a408087d5089a3b7c04381df05a2036c82e8f21060a0bac79281ef250509960028f2708ce3cbc0b28ead1e52130403181611e661a640188e5d1a7234ec0de81c91dbe077c06d8f21047e08c4465826521ea12643ef824284cb075c30b861524321c4c34785e325a9098611189a50eba0c42025c0051e4e0ab407781611e463ccc34c82a708ce3cbc02680311a7234ec0f6804b1d5a098430b861504ce486422692c7020e099416d82230eba49141c3c9a506210b6e22485ab267d09960b0821d04ca276a130c1ed000a3c9c15680ef02c23ca42608f231e661a64153804d1cba0374130821d0436174c1fc857b0f9a1e9c7c7833d1e420b4414142619a7634e40b080051e4e00c415682a7009606f472e80051e4e3c8c0778161055a3ccc34c8f2909823ab401d824309320a9c2338d471e56107496987d510d9090e06e90c70119012e026846701fe403c0a792d5048608c2002ce5d000a012c1958e1900ba127c01f80dd02c20d7c01c8b8f0e861d2c54b85d3223a1e6c5d187c509c606f4168869123f617e40ee8f25271a213c16d404b800a38647918e5d0eea127c3a887cb0f8a39843f682d105aa3bdc3ac8f34800b3974002804b1dee3ccc3058f29093e00fc20982e90869001672e849f01ba3ccc0028f350dd21f2c87890831e510016799800506be397414f8ef704c23b7c035849f11f63cc41c387b1251640ec20890431e550e1e24f80dd0ea21f2c5d184e1037e17540b5435f898a130c79a88fb1e61098607781eb04c212f4262834d152a24fc1af8f3484c307ac799860b093e00fc06e8161070e1e8c5d185d30ea247ec3c587b103924a2c21c8ead002e048c130438783d600c4214816101de06f410e85d3070e138496787cb1d5a1ec408f8438800b3ccc0188e5d093e00fc21480dd02c203bc79182a70d32001476f81eb085e138c3e4911d1746023c0de82d105aa087410d8f21070e1ca414192cf1fde1b9c756442f89823ca2002c699093e03740b080ef085e35443f684e909c63cac79a85d3097a130c15e8f311e4a1fc446d8321037a0014790442f893e00fc06e87cb0f921ec488e8ba3011e06f40df82d105aa3ab4790814d0506141c303843885d31e043d640199e6603bc24c80a705a20ba414f911500323bdc790842d085e08ac83c42e99e663c8c15386990c8e0ba46d94019853e445477b8f21008a182c11580188fd301f47998f23054e1a6432384e3060a0c043e48f251e42426c11f82e918ce409a3f2c49f1c491f4e018814c858f01ec16391d705a23cd40458313220d1ee6018814e8f47127c5c18ba28f3b2f342b985911a1a3caa3cbca651e551e3e878901c8f0f13847ea901c8f03424c80e46e9898a1ba2077c0eb01de0ab23bfd0f124a91dde70c938b1ded1dd654b8e588eb705a475647599b063c823a7c5271da51cd66638cc50e251bde3f883e08c1f183c0ed41d18c9a0c6c0e8464d94421bdc8de451f904a2c1a268c0210e710fc637f909707e104c6500836f034a2ecc47c8130846b134411a83df1725134611a83fd172508d6268823487830b0417c423587822d2c11a87350582149428f8a2b00622c043268c2122f626cc102821501aa38fc38b85b723ee303239ac73500622c0428f8235268611f239ac34b0469147e28f864d8a4a28ac018874f1601))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc40ce82bd05fe0c9c7924065800a39d480184c1001a3ab40778c4d255a49d476f8f251e621fc439687f90632126479a87951e45015e8148b5318ed009e8bc8239078900367948057001a009c7dc400d801a021c72e80f900ca3b4a07cc0f902aa021c72e80271e4e015c002852f0b86172c0cf8edf04363cb2043cf2d004e3c9c00680570ba613040a580dd0f0d009e79680f908e2009c0068086804f3ca407c84c1001a015c2e980ef027610740138f2b2346397406e82c68277141c79480f91e5e130402b85d3000a15143e887b521261f2c80d8f2b25aa170c26989df0eaa126472e80dd09c103e602b8561001a15bc3e9400d801a075472e400d837a015c002813b1e5a072476f8f331e5213042428ed303be03e4006800102ae0bfc6a3862704ce1ff209dc0dd1e5902e666780d919b9021e03c87d280cb03fc0188fdc80af02e40328f2700ae021c07f816d0f71021e76980871e5e3cb40328f27085e04ec79881f1017200140778f3308e205ec10e8223006240d40ea81c90caa397476f916d01ba39b417082ff0c4e135c06a403d807a152209dc13b090a3b4a09dc08702aa16cc29740659e5a019479884c3010e3cbc2ea800501de04ec769826503ce3b7c0e48bcd03d615cc10e85c102f61f6c70c8a9722f10996796813b1da6001410d8f28827702e4077816d03da05bc10e813b1c31019621480871e5a02e400281f104ca3b4c032817b241a06f40ea81c91cba3b7c5d1874d1899019605c8087085209947698f2d000a38648bc874121521ebc3ce806484cb11ac0b7c0ff009205bc3dc40878aba021a11dce19000a311a10dd0052039052e0778499093e346472e40879e5a02e400280ef04363c9c02b84671c323ca4043839702963f9479880f11da6490c93a40879e5a38640708f29000a06f40ea81c91cba3b7c0198ccf0e821d0c05f911d011a431424c8f2b083a47e423c84f9010e03c476981df099a066c8a38f30843702e410d8e191e523ccc0188413098205340de81d51cba00fc24f8ba30486059c3a882bf0f621b1210dc00501de45e43a090a9027608740f681eb00ca3b4a09dc005037a07546708e5c8173153c7978507000a03bc05c813b1962346472e821b0efa1d1c667817b1c31086e002813f0a8d081e09f8bb88173153c6588469089a145c7998f2d000a1be405c847100622f0c297916d040e086c3cb40b98266153c37c8cb108d210f422680571e663cb40028907040e086c79584911e66135404a80b91c7e3cd210dc49d18963972103c97f130a19144c0416788261edc878877b0f964a2c77b829f1e46038c34c8e2682cb059496689ae82cb19141b540b99e662c5431f8627012a08d2032cc4d1dbd01067368ed2800b3cb40b080ef000a010403280b91c3234ac86a85a90fae0d2c10f40b980ca0104002816101de02e410e85e50b523cbc68c875a81730194020800502c234ec0f781ed02ce3b4c10f8163050e33ec756406580823ca4260800502c203bc03285d302ce086c0b280b104760584077804100ca059c10d8165016202e439483f91a7634e400281dd05a24a0c17982f11e4645043bb4167808200140b081671a561f0c65880310a5a0534756416783da3b4c020800502c234ec70c816702c6179c7568c4b21561e4c2a6814c82cb01942e980411e521304002816101de34e469d820703ba386407081650477383c846849900a613847938e2f0f95059669d8d3901de0584002804100ca081c0ee8e1901c21ca41fc8f290982018c17992831dee0bb4178816483bb34ac44390d480cb01047948063000a0584077821d043e07740f581f103de0fe476f8f311e4a01f403290d519ae0b4437d8f2280cb3ca40778161008208740f68ed303d63b7c03e81ef1e4a0774803821f11b6130403180051a76386407081631d5a312c8558cfb09321e147918509060a3cd487b868d21e24e8a020cf290982018c002816101de07540e581d91d5a3b7c0208e1902c605a401a8ed31e5e07b4032822303c608ec793841304c9099e26a8f2a84cb00d470441e383c6149c798423b87f23864070807d1a7234ec11d8ff119d63c94791830522c108ee02980ef163a12c477b910520ca0bb40b2cf2321de3c82032c00503aa3ab40208e1902d23cbc07081cb1dbe076479484c100c603bc69c8d3b0bc2179c798871303c601947938053163a12c483280a70eee3c8c1768a97219a3c82032c00503963b7c0ea8ead008238640b48f2f0bc23cc40f185d302c63b4c0f6803501ea01f4794841301c2130403891bf171e14843a582ff0936001c3cd87ff1e56139c26a86751e69010600281d51d5a072c76f80f503b206f479484c11a7234ec023804100ca3b4c0b28f2f08ce3c9c799823b0ba617842f38f310e26407427d90f10af21f2c795857b095a4194791423b82c23ca403180ef000a0754756804100ca3b4c0b28f2f08ce3c9c209804703963b7c0ef807d098203d400c80431e6606f411181ef1e4a40743db909b0ef61cc485e8ccb251610d42f8836d04750106002804703aa3ab40e58edf01ea07640de8f2900c634e469d811119d6101c206829f06960d148328f251dee4114258804105963c9c39b8f2082233ccc1fc8f290982018c79180e30d32044479a862726221ea43d581d7812a193a088cf2303963b7c03e81d903aa) (q (ReplayFast.packedGroup 6 0x406c8b2874b002a06f40058e5d03b2072c7968001001a3ab400280ef212a386486f8dbf00321264053834b0221006600080171e563ca480d8015037a002c72e90f10f961edc8ec81cb1dbe3cb40f684c70992138c79880191e6500560008f29002e3cac0068ead000a3cb40138fe71c3200d40708014804f3cb400081ed1e52005c79580ef1a7234ec2e9802702e600ac72e80dd093a4b72015cd2b03ba12bc8f340279e5a005c7958f29098e386400b8f2b001a3ab4002803501c2009c0378f270e961e6c2708499093a2aa472e400180023b4c00b8f2b1e5200ac80d403b878e432a015c00d1d5a03cc00b8f2b0832131c00280ef0f6e1eec8ec9003090649d462692ad1e623b7c79287f91aae46ba000ced31e5a12640068ead01e6005c7958f290832018c040800501de127424d8e5d1e4e014c554910512a606f476f81df0056038c79182e505de3c8477b80010456322a015c1df001a3ab40798f29002e3cac0158773217e426c363819b05fe15e479881f10ffe135c79a8307061a3c8c1728f208057077c0068ead000a49da00cc0ef0d321a4c79191f31e69005e796802b1e4e001400c874122f2005c70c4019805602b47934017807639740158f27002e00347568005008e3ca479980630826407426081670932254c76f807d01ea086c00c81e31da500ee0158f27002e0034756803b030e3ca4796800b01ba127c80e84c1037a06fc8788edf0f9642d43c8403b8106386406c8e1900563c9c00b800d1d5a001479487030e82424c8548ca50176182493b874e8057005c02580871cb9005e0208e5d08e2011c797800d1d5a03bc7948017014a12642548f2d00763c9a00bc0171e623cbc794800d1d5a00ac76f80f50082397400281bd00ae012c7934017801a3ab40208e5d1e5e0014032849909523cb479380af00ca010472e8017014212b425580ef1a7234ec0f880792505005e0068ead1e5e010472e806509523c9c28680431e5a12640158edf01ea001407780db014606f463b87650eda1dbc07d90b9017e1e9c3cc87470fe210e4219917905fe181c00b8e1901e20a7c1418f231e423ccc07187eb0d320ff419d40f1801a010472e806509523c9c0778ead00563b7c07a84991e5a036c05181bd000a3cbc63b80430a1a1dbc3cc84391dee182c79940db801a3ab47978005008e02be70c91790e861dec7c18f2880cb019401088e280cb019479384d3001a3ab40158edf01ea010472e8f2f000a03bc05281bd18ee1d9405f84930b6a15cc0cd80b103be1374769847f1c310196020804b1cb900ee1748f82805700ec7988065037a00aa032cf2d1e5e010472e803b1e62134c2c887551e4e0034756800500ca3b4c0798c770eca02b6849901d1e5101960208e5d00763cc40e590148077010472e81cb0076010472e84711e5e003475680051a5612a47938f9f0a1a01e4490403b8082397479684711e5e1754261800d1d5a00140de8d2b093212a4793850d007613843e587b5027e152a01dcf2d1e5e010472e81bd08ea11c469584a91e4e00347568043093243542ea84c3031e001405780ad01c63c8c01d82e521023b4c7908ef7045609b43f78582808311c47948f2f001a3ab40028f2d001603740de81bf1dbe00ec76980651a063cc42ea804080cb003475680050ba60104798802b8b2233fc0158ffa808303cc26081e7099a055c3e387d109ce43442a4403b83d640547fb8fe7020e473c6f94015a4c601ba005c129055a04a407c82d11c32019409d8059001a3ab402080f51dbe03cc769800b01e2005479680dd0076001407780b9199e126424e8a971e56107445f872d047e3cc479084c301b617e479a8f2503d21c72094c00d1d5a01040798ed301ea3b7c07881f3025104ee0068ead008203cc76980f51dbe07cc07882ab025301e40af40f99c3200143f04041827611c4796806502763cbc0a5800d1d5a00ec002815509320104094876f0f42299479885d50a89010679680dd002a04ec0a58065083a3ca426081550932010479980f90d2643fc79a40f99e5a3ca4260813b1e5e037400280f88083141c24c8f2f000a03bc2e985d509b63cc43f881f10e5a0bfc1308edf02e601020aacf2d1e52130409d8f2f029603740068ead007603bc04682430ea21d5c878879b09c2175479884630fe23ccc34c862706363c8a0a5c00d1d5a00ec7968f2b1a8e3ca209dcf2d01ba0034756803b000a04ec70c814b19be3caa0a5c08700c904ee23380659e5a3c9c7948ba30f1e1d4200acf2d01ba0034756803b000a0194797813b1e4e14345d187e50ea200542dc413b9e5a1a440328f2909820034756803b04861274795849901ba3cb47978f290982107434880051e66238c79885d501f3139c3e587b5012a1522032c6911e5a0034756803b00ca3ca405e84671e4d02f6260849f04850196796800d1d5a00ec0028e1919c23c9c05c849d010e3caa025c04b095203bc8d1800d24da03bc02984a9083a116c8d1910500ca089c333867d04d621d430d406589522992025cf2900a612a407791a3220a10740068ead000a119c2a78e191e5a3ccc22d803501c2130476d806f047602f43a087cb01e2424c032804b1da6149c33e4087883a0014077807b08ce3ca470c861d1e5a3ccc0708ccf098208ec3a087cb2126117423180150c4e019426a8ed30a4e) (ReplayFast.packedGroup 6 0x153c65886ff0dfa1c146738f1f01660fbc113903307521bf478f80b30dfe04a40fc9086844f153c37f8cb10dfa1c146738f1f01660fbc43186c309ea1b3c36591d1097e2c9c199421b8e4e16320fac60503ea007c25d41f3846a0e0401341eba14602ba0f4c467210906ae81e8384820b10fc04240ed8daa171a005c00b050d02b66558cad0e2501b63728924809b0a6414d82950e8a013400f8247051201b417b847d05ea1e944a981ef251d01b609f80ad0e8a041414c829b00620a5481a806d271e49040768ecb1d723ac475082d321d503b60c680df1e1a3d9c1698f4a80db02b43a2810505320a6c0188295206a0fe4072806d035606340768b5a8357035c7418f671e9643cc4a18a43060204743f940ed809a0a2414c872701da03ac0f780d50d5211a4146824910c61594906406d80da2702056c04d0512041414c829b00620a5481a8f95027e1c443d2823503de03ac06a81ab03d2483481e80ad051a3b2c3128ecc83d307bc07b83f6809b1d140828299053600c414a8e2b051e103c1438b5b064a01343948a4d206a04fc11a81eb01be07a20f5ca7b070e19cc7878f4d05a63da2026c523009a397a0f4c9391d9106d609f89c0820b012401881b5020a13d40a741b585320a6c0188025090a07a40248295206a07ac65c8d75042600a48b687451c820a3c71582f5064a2d6c0f98939070e035c0da93051ca614943398f5483e70bd481a8bb1027e29e44a18855148507ae14c829b006203ac24281eb0e4607cc8b68e2a83e71b7420787a50e02177c96a41eb85320a6c07587d50a3610f414a904903d200c4012903504260724100823105160a2412280d507a20bd44318b5b0d0a0e3c24a84d90b6607ac09f89a111522a720f5c0d7012a0a020f4c04900621b54123810324120124081814f046205220f1c4b50799077e851816683bb2e0439f852e839f04245fb401d80520074816853a837f00c409d419f90de025a0ced3ad080106360b28031002a048c0ce811d0226067c4be818c833f25f49238a24833b0d5c94d92b282cb05944d889a90337192411a418789ea38c20bdc6ff201622dc2d28c0880a706a4029416782da059c0b686e3239a258453f895882e700c41d9416d92ca0254375896482cf4ea44b14157a56a0fba0aac3fb21460cac128907f05ed052e53e870b0ed502c605892b6817300cc05c41438dfa0fc206ec0dd218904360868378828317ec9094069805201a209dc13f160d04a637e893c81db1c449bb40bda4de03b201fc03f0179044608e81c0821729f43858b54820f18cc80b40fb8696396c139907a81f3041c55a80f901f62bc2083c13f24522bca07dca7f065103e609f93a915e503ce27a814281e30d0c1e0409780622a94078800501e603e407d86ed167e15c41d880971c5903ee09f9229167d03c609f80f081f32cec29c813f167e40d407c8b3d0ce2025c38c40f181e22cfa07cc13f27522cfa079c85512b903c62a89035012e0ff458640ef8e3e418206fc9431486048c53c40db8ebe272a06cc25104b2387c60340cd95d245ec50940bb823a2872058c04f0ecd02be057813f12ad02be37191cd129902b676183952079028e12b89b68127024c2aa873281271c947f785c90b962a52037c6790651018e1348b4e80b317f430f4027959e009c5744057930a442c496404f80c6015c392808500b2168c33080a30126429403187250146015c056804f0062021422b88b70042220c38f8727003e405c1b085b308ea1c6c1ea83cf056204fc0a08d5d00dd024e0498bb4814700c402c806301461202027c0310b4601647ef80af009e2ed2057c0590cc2028c23740598896168c031805900ae1c9404280ad0e0e198493890a501d21aa43c180af06ea09e2057c057015a10ec01740598062015c03187270912122c05188b7003e01640268883015e43a41e740af83fa0fd454a9152815b00a446740a380c61c9c45b85cf0916220c2954099896a0f2a032c7130d820f2a031c06300ca1bf42d18661227622dc2c8866f0e2501be517832922fe2fca032c05700c6198496b824d204612249348dc080c719842d186fd0e26198493886bf11aa015c2d1866123be429202bc06f00ae168c032880b0132200c23e809f00c606c43308ad9130d026602b85a31a4101be02b85a300ca202c04c82c11a420352031cd4f0daa487c282405780ae19842d186fd0b221224037806301461c4a031c6c1069e2edc1e683d1101a026403140a3869e01bc2458661130e021e17e8a4d013e0b0c017406f80ae122c2448591005200741bb8a27176e200c69b872718ad015e02b85a326f616542818065013e121a032c66124e1018e33082f905fa2ed41618a6080af00c445b4053819a0f42025c6e506fa153c84240478b9a2182020d03d082d00f61ac932e80570b041f583ce804f2d041944019809e04040e78148802f16c4050860f07ad00562b684f2801b037c15d80371885001600691b90009003609f8be0801707bc9064005a4522d92000c0171e563ca480d87bb0efa00042e98005001600f4797400b8aaa00060068ead002a06f40058e5d03963b7c07a81d91e5a00040f68f29002e3cac0028d391a76406c3db909b003202c407080e303363864791817321be36fc0858ceb081a0d649938f3520ca117c79986652205006600b8f2b1e52))) (q (ReplayFast.packedGroup 6 0xf7c4464143826e020403d806700461b8c2af84cb1cfd008e00e80230285068e03d807f1ce639bc38a8e628287234c033807b010215d403f8e69078e3a240d086ff003a050c0e6900a828701ec040807f1cd244642e88e950e2a3a4209bc01d0047124c06884d304350076033807d00f601fc0a181a90c6a15d472282c3058200742da802311a6002c0d4857500fa01fc03d8e4505860b0400e80310c6a06a42ba807d00fe01ec72282c3058216d4011800f1196238c0d14023841204dc2468ffc803b18d436c84cf263a122424582090046002c0d1842303e20354371843123fa007407f855b22d9068e2d281a90c6a19f42cb90c30daa0bf440383cc828700c40a180670cd21bf42d2900b0366068c300808100f607440f981a71d1206ec74a41a78dfa1694805814300ce06cc2c9848b034d07ce03e807f10e642ec19441a78dfa169480581b3034e1b643718987100906ce03e807b00fe15d47228d411a96393c7238715036606ee338817b82f622320d9c8731332222a0a1c6fd0b4a402c033807d00f601fc12481f3028639146a581b31c8d050e124814303e506ce0db8d7b02f70f6443b41438dfa1694805823a80cf050c0dc80a100fa0204033871f0cc616344fb81b302f606ec44b8dcf112506ee0fa81ba82f71c7c33180a100fa020403f827d02f63ba417286ae83eb01f404081f5118a356400241f5810201ec6e988f1114d06ee03e88dd118e364445841b380ce198c4fb824703e9019e11f82190366223403e807f0376050c10c80a10b4a06cc04d808100ce16d4755890d03f24d9c28188090b361b842699260836702840d9424980fa090e03f8867217600c442541b3810201fc6bd81b283eb22140f9c07d00fe3f6404b4143810201fc0a1871f048607d40d480a103e5091e03e807f1ba622047ec8868848b01f444b88e70ed22312121c1430e3e08fe040807f03ea02840db8dd31af6234211dc1a903e508c657e86d90dc6496429b848f01a24a3210dc4b709290866040807f03eb239c6fd88e883e706dc03e807f1af622340ddcfd910ed06de040807f113106ce6fd889a8287074c36c814302061c4a0aed09721f606ea0a1c08100f601fc37f86fd037205746418143192105760dc8b4d0dfa1bfc050815d00760b3c05980d3092505760dc9069010201fc6698d610fce429c6b34143a1f6050a07ec0fd045e05720cfc1b70371047e08f80ae82bb244c07e81499ae223f40499001122d04e603d807f05b903f609c80fd2452374c46b413981fa23b446290350aa2371400240fda45203f2081c031001d03f601888650206244c01880fd1066169403e8081010a06a4015820f2002245c82981390d8234045db84d301a903f607e81338062219207ec07d00f604cc4248d9b1182071407e855682674bf4460808100fe356c48b8dfb122504a685d887a8207385443d40fd8852020403d807f1ff223f49958453114103c61688084815332ec65486971991018e1c290a312ca048c595404b86b205840258b5b07da018c4ec8c530d52021410e920d0f060ab4157828b178e11b2031c7c302c2012c10c821316b60fb41ac872718a61abc99786a90e2202a4031814d0a5a3b2c7638349012a1a0426a828d13de3b1423390db22e62b3a031c3590d522d6c1f683eb073a1a048fa404b86b21aa402583590e4e1a0c49786ae809727bc1ac87270d5e1aa43d2807710c60af2017c19f01f1009e37f866a803337ec4dc400b8016493c1be804b02ba153c27a84bf1fd20acc1dd89d5200e1742005c0f1121200c4927800b089e018c0a48101005e0064013813f087a11342148cb10dba03f482981b3107103f63918113046a03f412882770cc64724985801510de2d42078c0f10e220064031800b089e32c41b8874506964c92078c00b005e009c09f84f080c704a400c821b001600c40178027027e08d427a854f0946044c21491c90c8608c2013c01918a6002c226802f0a9e32c401380f11fd2018a078c0f1004e00bc005844d196207d403140f3a2d20bf2078c00b005e11340138cb10062113c21e924f029204041c78063827e16b2013ccb10016113400c802f087a493c2a78275004e013609f8234804f3c7c3428471009a3cec09f8224803304a400c842b1e0600bc92781730016153c65885070ba604fc3668e3f0d0a150c3e89093004e3c7c7c2901b1efd009e2e192d48033002c01881030cc600bc9278173089e10f42a78cb109ea04fc11d823f094603cc09981131e3e009c42382c303f20f7400c80f0804f08d41f789e103e6009c7bb836500c508fe927821e8477493c10f854f1fd207d60058cb1072606a46854103827e040c017803100161134214924f046a07d48e48239831a45ca0fad30b0275040e017924f00161134018854f09ea040c57d89af06c60e04089811d09462892081c1031832434460a41038dda15040b286ea805f04a465884f50dba1b8c22f87090e16242401782630496312c17d402f801610f4227854f08be1c2c48486e309ea1c24226812919621b7443e802f020607d4488400b8476493c2a7823910ba08fc7dc8ce70486002c2354243854211ca11fc34b047721749278fb9043d08e6927885d1f72087c1a58ce70e222174658854f05fa34ac2394231a2e604ea115cc1b180e089e8488b4483f300bc423921e8253) (q (ReplayFast.packedGroup 6 0x40f497a80110cd246e44bb89b7003226bc1a582f70562239433689fb0259006600884990062009c81e892d0032264c057880f0c0e003c9b5838522fe1054022822d06d22242008c031015e009c81e92f5006202bc013903d13264dac0088943130a264c214842d242a26ba008c9850062009c0a6903d125a006416880890022010406280e9236a3794055801f05923a8c24d8ea91d7e0b4c75b40278032264c4db91b912ee00c4013803b1372014c4c280a30dfa16944a289af0c264a8a029c5b1007626e401880af00f6009c042816706ca26dc4a191b912ee006423a913107aa02cc4a2861300c500ee03d89b7004e250c0428167003211d401d85b116163c044d7403b806202bc03d89b7004e02140b385292176063c00c84752662028a013d1b912ee006423a8027263a028c40e85a51cb60ac4029816d08120542013c01908ea0f8403d8027137226bc16891b9003211d44c989b7006202bc4c28585014610b42d2803b00a618840b64053803211d4018867f015d00ee2f781bd08ea0ac4329805302ce0adc30884a704b61fcc34f4027935e46e44bb8353003211d44c989b70d0e26142d880a11442161c68d40198032009c4dc91b918a625da013c03b056200644db8d5d2522009c4d7403ba37225dc00c899300f600ec1288a3500fa26bc1a5847d05ea26142c28083238d01f68dc89771cb6006201dc019007646e472d8976807746e44bb8019135e0d2c4db8993006202bc9518985070a46f481e401980f626dc01880af1286006401d852905ae01f201dc9b7006200ec04086130cba196c2f58bd30259020601880af0102077a01dc031015e01ec128807d04a200ea00cc943136e006412880a70a520b7a053c251010300c4057807b00fb02140d5401980f626dc03e80850a52020400c8031015e26dc4a1807b010a14a47fc89af0cc2112407e8942810326dc03d807d010a14a44c989a7237225dc4c28081018e03c407286f3014e12542d28d6b1372251447889ae814f46e44bb8021041e029a078c07b018e26dc042852900623944309807b237225dc4ec85851cd5031e04286a3059a034c47a4081936e01ec03e80850a5200c40408e551cd2184c1668c7d0b0a3a3a040c9b700f601f4042852901023bf403d807d010226dc04285290062184c03d91b912ee3d5c4ec85848103021435182cd018a435a03ec943006240f40a68041010201f400880ab197a031c01084911d4e0b4c75e407d806240f407884a900fa46143094081806201044a1808101e212b425480fd85be26dc01888b30c2503c6018814d207a3a9c065ce1f0c250206018814d207a004405580c5018e007c01082c909223ad203dd1b912ee084c01880af00f645ca03fc429076d01f60188385015d01ee01881131e0640f2033c3610d660146507918e8077059c01881ea802f044c00b402da0da489438b40279c4208d2011c1130255007647988e480272b3c4ee80891485003e09f8d65001e00c440b80fd1032004c409801d1fda0cc4417808100fe094412c882717a64ba4416401d801e004c09c88128027008c016801d004e00ec002801300fa01ec0e28113021500ee6e288c4805b004c390801d00fa020403f803b1bf64aec01688090126418c46885631ab222ea01dc07d010223346ac85811f9a22e2016c07d010201fc6b892bb118e20246ac86e11e7a22c2013c01d001e208403e80811ab2002c40f4023803a003c03e80811aca373c410401d8026003c0cf801d0046009c80088e70b3e040c99d40279af6359440d40238026003c011871f0ef1008e22f8012803b168c007819f0026455c00e800f0ef1007600790011aca20b2009c00f1aca20ca007c00f1226003c0a4800f0266003c0098849001e01f4040807f1226357447e931d258a235c2da89d08027003c03e807f01e204a2007c0fd219e004c042800f002601f4040807b00fe009c1f78249003a20d41ef8ef51ea63a240e9802310ee0cc47b583150195008e040807f0e3e216c4358d5d10e5003e03e824314ce003a00ec02300fa01fc1df400f801e072c00e807b00fe008c1f78e6280470f7c8ba401d801e004c36c914502ba164c3718e9e801f004c00786a3059a034c0169120801f01f403f8eef003a01fc03e8ef3001e239c38a86791dca055c404400f80fa01fc58280131dd606e436c85d51dda076407381d5004621c400784ad014e0144010864b09220624469402380fa01fc3788ee2803b01f403f84d5003a1c7c77591630d163b9418d817b1dc21a64778401d80261b6426a8b050372039c43884ad2026029a009c01d0046019c01d857515fa004c90e403b8026008c00e8067007604dc03d807f1906050c3b881d0828701fc03d8b05190608c209bc02307de019c00981a28077008c00e930100760fcc0ae801300ce01f403d8e4c8077008c00e9096802707c400e802300ce162c37186d9010201ec64885752162004c36b85d100f6020403f8e6901a6135c3018e951d1a20243128e9280470074033802307c204dc2c5803a826f0f842d884cf00fa01ec03f80c301a2068472281db102207fc24b92ab09fe232a01dc067004616c401d81db1dce121492c403b804600ec1e3856b237900ee21f81a5013a008e033807b010204dc03f8e69058615d401d8e89004600740a185b30fba09140db8e8f09b6) (ReplayFast.packedGroup 6 0x14e00c8d6f195201cc02981211b0901ce0de80191ade32a405f8cf501ea039c0f690891ae60c3c0f081291996040c6c38d55190e363a01cc0090e8644743a0805d003205846b78039195205a40b18d8519aa014c03980e7211235cc18781290a4e361a039c01919521c3c36c86dd0dbe076c296403982c2006436d86dd0dbe232c0a681bd007232140198ba3011a35dc24c839e8073058436e86df006f07540a6400980321b6c36e86df007235dc62f8e5900e201cc6898c85006a05846548d6f00c6232c0a680a1073d001e0038019001236040ec803705a61d146b140378032001c0048ded01160a4c3868903011d0026003803700121d1436d86d90dbe003400a8fed012a1b7c36d86d9002a006412c8c330d321a4c3428d8e801b00646c58d2d05a635a2004c0070e8a0064003870d006e0bdc047800d0011023e36d86d9012a43aa006c0191b1634b400686851bfd022e01b8019055d00de149823d000e006436087070db219dc7158e41116a04fc0d1819e801300241498c548013001c63680950db21b6c00c8c5118ca1a6461986df0e1a312448183a4800f00246368019000e022c00486230e1a37b46ea846d1b4e0a4c047400d806e1b6436f869702760c1c36d86dd0dea34cc12c874b18662f9c3cd92950d59001e00c80cb1bc20a2c04580090c461b6c36f8ded1baa213423684c10cda2f1c0038d2d006e34cc3a0874321261cf48938de31bb2408c6b480d7001a41b412f40cb801231b2047c2fd1a5a376401b8d331bc61efc8e9408b801200646c5405783ca032a004c057003200241498d6e80af015c00c800918a236043118d1327161d243c481d680af00640048c511b02038431186d90dba1c346bc846d08e2130429c80570526001c689938b006e1d043a18d432126447439e8d7d0f9e376420d8c8505fa408c0e8825f04ba023c0458649104609ba02bc0191ade002631181d300121a5434c8df11b9a11b400c8de103b200dc62f8d430e86377488e84d51bb2324c73084991f8500260e9862300ae0a4c0eb80191bc2188c3f187ab21261d2c0388c5f001207643e78d1c80af188c0e98d9f00ae1f8c3d590930e9636649be80090f9d076669182931b3d074e31189f90dda319434c80190db61b6438686df0c9e30cc3f1909318aa0a4c62481d3074a0bf462e8dd9224e31820cdc6430335074e624860b18b5074600c807b190a31ec1698c80804b05f401241cd87122fca0e2c019055106ee69f935283731af493441b7824231a20d9c629046906ae65a86291945069e4378b4483471b6471f419f93c236f20bdc399195d00660cf8297003205ec62a82911a2e00dc3118d991a7a367a0cfc6bd24d200620bdc0190d7a1ae414c863c82bf0ac4524401982be1b7c36d86d9003200548848238803300642058da6803304fc0af80190db21a1471f8dfe803304fc0af80190546390c62c40198db208d4360817b0ad6364c4f08019036505ee36c80d10a6a38fc6d4415f82f60a8c0af8da700f2093c376415f82be05ec15186d9046a00040d58da682f7057c36c817b06b2068c11a819f034e31640d9c001035718a46cc41a3834602540d3cd2d053a369a0d1c35902f6057c0cfc25118b20aaa0bdc35b0aba3fd42ae929882bf0a64238855d052e0d6414c83170e1e1b0438386d90dba1c3436f8c55051e007c014814f015a14b40af8cd902c600641f7810f1b25057e387815f1b5603443fe416d87b205520aec11d0709056e1b2838116ee428c089818f04a2380c11a924d177a1c44332824082af388472d8145046905265178143a2f6004209cc0f918fe025a09bd0a3169d02ee05d80f882671b4c90c40ef98a638840778acb069e09cc3a28366825b013c57788b681db03b40968e2124322da47e886d316d63dec5ab8b08825b00c45588363027e2dbc5278b6b025a433c042838116e21d7a096cab106c62c241a3913081db2d9c0768b6f025a38045b640ed82662da41d780050dc200c4558855b159a04dc0768b09212221bc38d8b6312761d7a076c6e101da056c8b6924b0a5e13f496f8bb7223d04de37083d5068e03b40ad83cd0796492c29786b503ee321c96f4133825a2db45b3855b107e4c2a096d3a9027e2dba095cfed15d1003e007901e8253003c1934103801e4e6a07ec00f211503c60078e6681d3003c3d940cb801e43da063c00f20bd02ce2d281a9041e4c743ec86671cb644ac13982c301360b8c30f40ab87560042053c227183501f6005807c8147002c5eb4081a5ee2f5a03ed17f17ad01ee03d82d705b2355203dcd0f05aa344a031c9d70716210202bc62303ad014e0bc8b80807705941c38421017a190c11a4027804e3da434c8f88804f1a4c34a8f6280330c5c3a283dc802301ec4d38027137200642c28985136e04b434f801108ea1f046b58dfb20da195c21482d5135e17ac7898942802326dc01389b9002200ec33d8d1e807701ec4d38027137200644c2801101461f042148d6b0016217402b4027803201ec4d389b7004e26bc2f7803b133a028c32e82b11b9e48ec0c783d507720f3c0b6403b804e26bc00891b912ee00c405785a109ee356c5618942804f004401385eb10a5009e00c89b70cbe46e44bb87270022477405188590cad006665880118032004401880af004e40f41c282510195006601880af004e)))) (q (q (ReplayFast.packedGroup 6 0x3645cf83d317ad001e09f9229001a2a14509803115d2001c00c8bff22f600441d5917b0022136c1b19071085200a45eb854f09c900a6093838304a201e45de806904a90066914813f00620334007c21700210036914813f0062033400883ab067d001e9148007027e304a004c0811425001e09f8009000e48a46038c5324524bca004c007245204fc6099229142600245eb812722f600441b1838304a20e9a004d17b088a0042003c031245204fc574400386ba17f42ff8459020d00060038001109a000c29c870f0d721c1c36c86dd0e1a1afc03c8533024205bc6648cb50e6a093c004400380020064383870d0d4e000c00080070db61af435c86d90dba00346fa807902de368c65f829b0c720632006c007001e0a84006400f8002001c42681770e1e1b6c38386d90dba1c346d3818d02de02b2006c00708ce0004007800d1bfd003e0008007109a119c0bb80190db61b6436e818d053605bc0dd80a919421e34659400d800e37546e38d2d053649ac6a6400380061ae435f85328007155400140098c4a08d2001c001109a001c89280190e1a1c1c353800908ce03ac0f88223000637fc6748d8b1bda37546e38da700be0c1c07184c1203a101487880571b71000e36c800700d61b6c01a4001800e0004150800700520064383870d0d5e119c000818b000604fc38786db0d7a1ae436c86dd0dbe094c0c68d8b1a5a003c06f800d0d120b6425980e51931003e003802900321c1c38686af00061b6c36c800103161af423386b904a606346c5829b1a9a0c0c6ea8dc70826010c09f915f1bda13040718d2d0dba1b7c81e82f719e21a24007849b1bc500a609f8001000e00a414d803280530484001c13f0002001c001829b005200ce6a48df50d7a1ae436c8dd10c7a06ca014c003000200a401986df000e1b746ba810102de0a6c00c8467006e371c6c58d2d1bda35346748d091baa011407183030452104c2608ae6806f000400180368067001c000829b027e1c3c35e86b90e0e1b643868735197e119c12981ab046900a6003818b0065000e00480390006001c36f86dd00ee00046ba8029029a232c024870d00320bf429c86b90db201d494c8c8703a23164109893880071c3400c803905fa002409f8001000e1c3c36d86bd0e0e1b6436e8735000624e414d8d9d24d243aa01cc6d9027e00240088001000e006436d86bd0dba1c3414d8039007600fc0298ca10c1602f46ce92690d09014e29c80010dbe009201fc53900021c3c383870d0dbe009439a4039800e1c3c35c87070dba1c3436f80390e6a35d40b781e8807714e400086df004a32ca01cc00700020a6c29c813f0d7a1ae436c86df0c7a08d401281aa800700646508ca905b2000a01bc00708ce001c0c2806b00321b6c35e86b90e0e1b6438686af04a600d60c6816b02c900ce0c08cbe8003001c00c8d6f0002369c01984671b3e36646cb80e30d3240743de90f10f4e1f2c7138499093e322407282d106720cf418283fc8067001c03c8da31b4e001c00c86db0db21b7436f86bf25da35d407f916d15f200ea004c079000d00066d380191ade367c00485d3000e1b6c36c86990066119c6cc8d97063a000414a8d170c1602546194033803235bc6cf86990012001c38786bb0e0e1b64386910d0bd203ac64387f9081e364c03280952319001e003800980322be2003c6b90d7e00fc0198175230600fc0198175031205f41d580530012001c01a81211bd2352467286971bee0e646378db4806b006465180a9193a31bc0bd4033807e00e400480070db21b7436f80351a8a00dc65d814d006606f40ea8d230a3a324a01bc037006a1b6c36c818d1bd900de00381b8806700646f086db0dba1b7c0a68063037a07541688033192500d600386bd24d2002402986970d3200fc00c80391bc2001c154870f0e0e1b7438686df1a9a37fc02e87411cb201c464c8035006e1cd202ec30300ba01cc6fc84c302522c6c0748db91a12079c8698ce880e71c3c383870d03e2326c26b8db900e61cd401a80710e921e9c18186db0db21b7c0b983f9066e0b443068cdb073233a2039c0190db61b6436e870d0dbe053403181d505f20c840cc817280a700640038fb10db21b7c7f6813a806700cc61f403f8032001c156403998aa00fc0398c410072060c239403f98ca00e462d805300e6310436e86df029a06f462e803f03aa30f2039c053036e14e403986ed22bd01ce0db818918a9014e004805318c9003e11480610dba1b7c0078ac1015e2b2408b80fd07d2450a007c6d9001e1bac008400f8246045400740538d3231b201cc03904a210a463280090db61b646368699012a30ec8718c328073001c0e24009803236046288de1000e34d401c80091ade05f436c80190db61af46c5926902c9002600c8d8118a2001c69a8de100721b6436e86df1952014c004852d0032360462880071a6a378401c8053001232a409f808a8013006464280090e86447454b870f0db61b740de81db0fc2338405c80dd05a235dc24c8d7d083a065408d92d31b0e01ec26180f120e635ca029c0191952360462880071a6a3784039805281171b6436f86dd0032001c69a81211b0a35bc0bc83ab19aa274c1cc83fa80e7048400c8d6f03123612029c019195200e436c86dd0dbe14b400c80090e8242a454b805d00a6335462681cb19e9) (q (ReplayFast.packedGroup 6 0x1ac0c780070b6e48ec38b83d50cda0f341ba80890a62176429c844113f62f245d68c3a80d700c4194836300d60e02044c03122e60ca2035c13f145e00c4194811d0022085c09f8031065228bc00f800f024a001c168890f184a499c0e1923b1b9e176c1f483e7032d011e15c871a803f1cbc09f80470292003c1d4801f001e01ac2d0808904c605fa044c13f008e28bc018832904a20574008406b808e0944397813f17e64b94517401f811204fc0238a2f00620ca4035818f02220044010801f0b421cea044c13f008e28bc01880a9065101ae397813f008e02240358a2f22f60854008406b827e01ac007802b008e28bc25a80d525560ca48bd8205002102265fd813f011e16845f9808900e2168c5e4842d184a003c27e85cd0b3a11d426a89fb0f8230ea047c5cd1b6d011e035800f035200ac1078201008e0352044c06b001e02cc044813f145e003c018834b225609cc72d8e21065234ac3a2917b01560a92044c00f00d6112408c406b827e01ac0448031011e0ca2044c20b027e01ac5f98b4f002240e4397406b827e3d245a7400f827e00c41948a9d00d601c412c800f026d01ae09f800f169e00c41948089012630ec03583650736450c7bd8285046a19b42fd86aa811304fc044800f169e01ac09f871b225e16cc7d29266811304fc007803106520224047c53110de2d3a044c09d088a04fc04e8a2f001e2d3c54e8c3b173e2f240448217184a35ac23a80a702a6023a04ec13f145e003c5a7803106520d9404e400f806204fc0518c25001e28bc194820b002221548b9927b17e502b609f8171141201c2007c13f01463094194813f22f6003a051c72f027e174c0428a2f014602a697b8bf2814704fc1b185d3010a28bc54e84f522ee00442a980a31876029c089812f027a0e0c128825900e21d4c43a8bc922262502053c13f0aa608dc920842921da2f22051c13f252626fc5e483d523da1c6c08980c924cd02768bb8010812b002c5f9408f827e30948488006810304fc54f867115390026004813a80b31994221805880fb19f4003407b89ee001a02fc05f25e101e62d881a507c901de0d280a10cd203cc04e40758b2a001a039c88f000d01c603891b9010201cc03c80712372085c5c6407180ea46e45c6807700e601c403cc07d002101c603a8079014e001c5128b4500e601c44f180c880f301d48dc8b8d00ef01ec115407580ea00c403c407580ea00440188afb00ee01f68bd8a2480ef00c457d8075002201dc42a83631e0a2fa203bc085183600c457d8075002201f40034075a3722e3410b8007183601dc725807517d102362be862b0e2d01f68ac807c80e300c40388afa80f301e45128afb028601e45128afb00e2058447f8afb1f323fa203cc07b171a01e49718b4480f301ec5c6850f00f1022e3308727005101ee109808b183601ec0428b44811700c410584fd00222bec0058be90246069c0d48def11aa00ac10787f08103084c5c6407d80162fa203dc3e30ba60ed4897822b0e36063c2d28baa80f300c41ef8c1b24760f7c1fc8007242e169427e85b30b2e306c5c68afb031e48ec00381a91e862d1203bd0330aa62894658800b15262f04112883f265501d62768c31206e15f40c7923b0e2e0f5432892ab25022bea039c03115f501c697b8be880d70f8c5a74017a14621bc12880168003000453840698002073a032c001128d018e00089fc80bf00045fb405d80020f6a02bc00124a1014e000850a8093000479b404580020ffa021c0011cad00fe0008bf88077000449b4039800228ea01bc00123d100a600087128033168c003400d80160012003c0070ab640d48dc800d001603b43718031159a217c559400d800e156c81a91b914a2001c8dc855b206a00345b98031276a2aca006c0070ab640d48dc838d16e20032004c6710651001e09f80290012001c6038251006e0d2c00c860b158a004401b803115d2439c0514019806e00645d78007180e00e421680a28073001c60391db182100de0188ae900322ebc0038c07150a09641bf83850d66044c3088429085a0cbc5eb403584b23fca019c4291f71001e00380ef1822304c0ab8029a3722dea003c00700622ba45428033166a00a4609815b182100ce0148c13006620a46084033800e03dc98640298002001c32f8e57006500660148b3500324b8c5bd401980522cd400c8c13000e304401a919f150900d61a9864d13f500a60038019182600a4603817100620d3c5108251025500a60008661263a395a00cc0070032301c98e8665251200a42218033108e3e54083403398222a1459a803115d20d948ce4029982219c40038019180e4a2498e8a85005217ac36985fd0bfe041c8a88b34805300644bd8c0680133fb4004401980322a140148b351e023042014c01902e2001a00cc03115d2001c00c934307ad00661588a49182100260188ae8800f00249d48006801b00c4559885f01d9001e003800d027e001c98683fc801b04fc5bd4009801a00240038031003246e45594019800e0d8c8dc917322fe044c08e80ed12d60ec40a54009800e00c4006813f15d2304c004836300fa2a12006c007237227aa004d27316f5001e0189229027e2ba40038c0725e6002c09f9229006200245744007806248a409f8007019a0042003d229027e001c5d7800d150a00c457483631426) (ReplayFast.packedGroup 6 0x3b9c364837725a1011632c915d031500de101800c8057003410186d5001a084c773401d801a16ac0c4800d0056084400e402b8b560f3c1e682c10daa1ff40b88006803b0034109817104fe013a006c00d003a014c02280b10e5500760828071001e17bc0068133027a00ac00e83cd0daa05f423a913e80570034099813d00560034099813d0e5600dc09683cf25560f3416082ed0daa0ddc0ed817d000e238c26980210412002c0a7412d801a04f402783c314e9013e0078133027a0f4436a86c90da605f40038475026231bc9b383230c820132006c12d001a0414038800f009e314c00e815708f646e407841578bde44fa027c00f025a013c05c80eb08f6041403885ef2402069a096c00d00a60114096404f801a1a440278053025b055c395404f820a01c40078671009e2324103400d831e06a40968207001a003a096c1ab03520d2c09680b9020a01c48de815f001d06ae09581a9820a01c40968031004e003c2f7800f0b6e0d8c4f281a78d6e13b4005806a825b063c022812d040e16dc005903701f904b6007847b1b9e003699c800c805700ac107804b025a001a0bfc031004d055e029802b041e103420486f70fed02c6100813d0056083c37b80d502f202c20a4d37902f904c62ac83ce825b05ac0b780d4820b052477f80ef0c46045400785f31db620c41198156816304f4099817e808b01142d8871f003a0414058813114021ce2058c0450e3e007408283e1025a02c41bb84d0825746e408141178256066408b82b50246025c29e9222834b03d492980f283470324929813a806708bc0188213006601020cbc22f042600cc0188197008100f6018822f007900ce1178031006600f60cb80268067065c11781a3007a00c4079800f02d211ec10980f30066004c252403d807a068e018822f0b66065c004c0090e2d067e128803126d610a45de8071085a01fa0cec153012906660658095207202aa0cbd173032b00c4109927b045e085c296418da146029a0c5c67101d5049604a81250369046e871800e8067024c0388033023501068dc80dd004e01042d485551be501063948dad0026085c70780408313012c00341858ae617420c1c573092506062b98494800f165c003417f8b32001a0bec59b000d05ee2ce800682f312240034177835e001a0bac48d000d05ce245800682e31714003416f8b9a001a0b5c5cf000d05a62e1800682b306c4003413d8352001a099c5a5000d03ee2d08006809713f4003403b81f604f2016c0310095009e013803b0275009e09980710d22009c007800902b201340cd930b02d200b408d41598d2200240998071001e41b423a85ef004e27947bd85b301b2056402885a3126905a633483ac804f003c099816b02d203e400380710ce241b423d80f30cd20e8476e804d0c3218fc993829b004d05ae3368717000e16cc007866d02d203e4099807120da11d423d80f30b52155430c83e1166105a6027800682b3002c348800901e604cc03880d70236003c0ac8711026601c4472906d25460ac423a82511a22202c69080f9069a136c96482f482b303cc06b800f026601c408d86910012056407c84db11ca4a8c75284a6826738840b4800f009a04cc5ab416981b205a409d8e210d6201320b4cc5325c6037201dcc530076037497180d882a7003c8cf80d882a3136c07940b587aa1c62027cc45001d00ee629803b01de01c4007804f05622394336819d01b9013e6298071011e17bc06e8663003a0f3c1e5818f06c20f7c90b86b70b6602d40a880071a3e013c0a982512712070a0a8c6ff247613b407c842b01ad00ee00e816902a2001c62980dd0dfe198c01d926501f105a600e86ff0cc600ec00780ef00e217bc23a80b1116e10946819367079a013436484030c6d05968b980f282c700c4079415d87c6029a03fc0f304b203d200ec00b003a198c03f937e82b70134899800e80ff314c1ea807f04a2003c077815282af0ddc213415380e20534951815280ff00c402791e3001e03bc03885ef02ae09441a78d370d521c2c9548611116e01fa0abc01d069e11f200ec34f0039054e1fe80ec829b0ff4078414b8d021a9200ec2b1001e03bc00e8070819b19a44c3834d010d003e00791b901990526710804c827f04fc94e4147827e0732038c13f00e1050e09f815a827b04fc0ab40bb827e02ea009c13f0025004609f8010808304fc0204137827e147a095c13f14d904a609f83a4824b04fc1aa4121827e144a08ec13f1049046e09f90ae823304fc0a34117827e13ba08ac13f1c7d044609f89d2820f04fc58b4103827e2e12080c13f173103f609f8ba681eb04fc53540f3827e2b3a078c13f16c103ae09f8bca81d304fc4ff40e5827e2872070c13f1461037e09f89c881bb04fc55f40d9827e2ab206bc13f15b9033609f8b96819704fc53c40c9827e2a7a05fc13f151d02f609f8a5a817304fc61340b3827e2c7a055c13f149502a609f8b50814f04fc59540a3827e27d204ec13f13cd025609f8a42811f04fc4ee4089827e2832035c13f17e9007e09f88bc801f04fc00f8007001e2d3c0359067145d01ae09f801f000e084c612800f21222d3a007c13f003e001c007806b042630940188329011200448ac80948113082c035c13f00620ca4517917b002201ac10b8c2480d704fc0188329145e007c007917b0022))) (q (q (ReplayFast.packedGroup 6 0x17cc338819b105218c434d869d0c5e018418180e309820fa40634023822245ca00ec031003a01c4007800d004e002c01185ef241e4a02011d1b9022100760778031003a003c005806b14fe03b200ec00d004e4bdc00e4015807a002600480f700120214001871100460054017803f0006003c332803902c613b47de818f006500e601f80030cbe06fa019c47b105222bc6fd402f802a002c01880d68047012c0b4813d000d0056004803f0006197c042800b002a03b442a820d00210056007800b041a004453f885500d5002600a8023012601c4004800b005e0d8c8dc837b017a04448c9402f802a008c0048093001601741b1807104b206541c14023802a0024005803300722764038802f00460224065825922f63fcc21b80108047013c1288259074e008a017c37b005e059201cc0090016005401986ff011600648b9837b0a5a04fc2db8e7b0e3500ce00a800906f6002c1b18033024204441ef88c300e24d0c23b815a806745cc0044015802a002c004811d22e500768dc80a2802b007400a800e805f03f409380e8803b0024005837b221214b200ac067070200260188009003a4f240058009003a02d40478b5b075614b401988db25860702004c13b001201042d989e5001d0026005808f003a03e4017804b001216cc00a852d00b607042ee818f00be0064003401581f200242d9804b002a177402f80190aba2d0c007807517be013200ac5b3009604ec29c85d516860134339871920821a7c1ea801506560eac3d2828711ee0564003402f81f2002c06b8feb22124402011c0310249006e8b980268027388415880528017153c00d800b1a4a214c13885bb0bfe01541b980ff0359002e00d854f09ea002c8b682b303f6004c781886d0e221c2c07d814b0309004e018800b09ea153c8b689d5178611c2005c07b009a004c03d800b0b66008a005c01b00f600c400e91170256002c07d85b700472b1c007400b80f6002c0388ce7121210a40898cd1036900768dc80dc802701ec00e800b0062006c658854f14a61c9c1ac81250046023c00981c702264ebc436402380f6008c038401d80f6002c0188071009a17b42a784f5007e128c0899173001e025406c806f22a1006e005807b003a3ee45ea842900e2006c02680310071006e27a854f005e12fc09789d5003a0e4458186e50b4e137c00d401d805e153c27a801d221212fa00ec54f003a1134234401d806201ec0058071009a00bc0898cb1003a068c0268071033606943398c74805f01ec005854f1a4a36340388429006200bc02680398bda18449858128805f153c81884f50a9e45b437284a300f6002c018886d01f6349403887051b1a10a47818cb100220df40ee8069021217ac00780390c2201fc094847b0f8202ec017407b80f6042a058c1f1030901ee3718b230dc615440c3402384b20e140118ff280a7014c0264073812a0ed40a94063813a049c053405d81be4bdc06540458266011402e8063216e003a031c5af008a1c4400180a7133203b202fc07b01f101762d8803101e61c4400180b301e2428c1b287111f6644f40b682d301e9011601885ab026616dc3888003012e040c1ec80f902720fec0aa90a305a602fa014c18111c604cc00340038052000c02286ff001e13b401f8073009a17ec02e806300bd01760148003008a010c00786ff001a021402e84ed237201cc02686e5020227942d986d506de037442a8fc1002101ce5ab83612341014e00781150afd000e01f805304a2003430d86d30005014e01886ff00a60174015405388c200fc0c9872b00a63c0c089838500e502b6105801080f7054409d403f807e00aa02dc0f92202035a01fc03f00ae016a039c073027500fe0188071007e014c03d93b524e604ea03dc6ff00ba01c402993b501b901ce93980dc80b716ac038800d00b614e403d813d005201cc38480ad0daa0dbc003817d11c6008499f820d119502b609e85ab079a0f4418f87fd02e217a203dc07b02c6014c006807100b601ec2d582590a720e147f981130a1a21b407e407b801e01c4029847b1aba01ec16b88ab094901ee45590e280a7003402991b9017901ce03d807302fa23840b88fc280af1c2400680ac80a7084c015404f885a3fca022c00d019600c406b8045276a01c2022c045009a00c406b934324990116021806b0dfe011402e925d01d9010e0068042808b001498b8029827a00a201bc18f1b2204f2014c02b0dfe04cc01480370bc6001a01bc02b006e003436a83d1202e0b143fe4037826605c40c4402b801a021200fc0d50fe207bc9aa8006803b02e405f8b5f01f10036007801d001a084c0159077027a06840c786ff00ae06441fa856b22c60c8c8de8183008a002c16883b5006e19c423d87691ab23db47ac8f3f0b7e16f4076801f066a1e7a022c00d04261bfc02b91b9020100ae005802b07960ac408280710dfe003402b801d027a0114007818f1f7a17bc32e88e508ea0f840c54045801e13b4524806a8057007409e800d042600ac27691b901d900de0c5925b01e100ae082836f004e01c45d4800e803b003437f8057020a01c400e802b079e4aac1e682b105860ddc00785ef008a16ac33480a103b608347f08739257a323a015c6ff001a015c109802b03fa462c1ea8ee707ea1b2436983230c82045438c402b801a084c10680370056) (ReplayFast.packedGroup 6 0xa400e802a8033014c25f805f22d9000e00180690055001e004917301f214f40b090e10a2204d427591b90082014c44e8019000d01ae018802722e6002407c806b0053002c0b09273146e485c29e802880d7002c0b0801b0e1245cc00480f9008614f428a90e10852011c8e585b308aa1c5a034c32d0662497451f404b80120212013c03122e646e401340299fd616cc02340158016006c385804b008e04f40b7816b00ae05f400a88cb06ee033401440478096014c00d870b000f011c20f8006804b00c48dc80250ce601540134025a37219cc005804300aa442442a803280030004647400d804a0032026c04d0019016e14b800c80a30a74006404f87fa010a00ec00d009e007400d404f808a0144027910900b201a4027803f0e16016a030c059016100161ef8061000a047c0214069808e14cc29780b10095016e242805e8027016c0094005800a036a033c0051555018e002857680c300143af405f800a36aa02ec005021d016e002909e80b300144694057800a27ca001c3af000501569d4800280a7156c0014051a05e000a027c721000501363778002808f1b8c00140458dc2000a021c00501d901060028aae807f001410f403d800a259a01dc00512dd00e6002891c806700144ba402f800a25b2016c00512e500ae0028ab8804f001455e4023800a2ada010c00512e1007e0028930803b1bc4001401b88be000a00ac0051dcd004e0028d04802300141ef85f6801f00141ef80ec801b1d8c0014009a19e000a002d2290007002c0188003000a00240ce400582fe000e00e80130022001405580270006029c007834b007601c400a8a4904a20ac417a847d010602cc01791c6800b009c006801b000a4bdc072401b803e0024001800f00ce4b9c00d401f801e3114001401385a2002400940158022029c00692e50139004e008800d00410046006837b002214b4437401180220d941da8013019605740204013801a004498383b50026003a008c00d076a00f41d4801c801b000c00e80150426003400f8097014e004498e8273005e008c2b385d70b6601f44e840238a7a008a008c01d015a01c400a800d003e029c00880b3085a007410980970a7a489a008c015001a007c053801d06962884128820b1736004200fc015002e005400e8213003e06f4105800f00e2000c348801d07f2004481c90a3000a051c01980fc803f0074001803b001d005600e821300560dec0018691002a00b41288e1f001e007c0088199022e050c02980a70246067a017c09709b602ca016c02b0059005601f8015005b007c0088b9b0319007e105801c802b00fc03882590156000c34880811ef5000e00e800318a6009c00a802b003e00b406580a7214609644ec8070805b007c0178015003a048c05640158062007400a802d005f00c400e800318a600248b9819c805b0eac2964027832e007200ac02d002a009c01e801e805b000c00e8c530011009e00e8003005a02b200fc01d0006314c004803101b2000c00e8c5300e50056001801d005a0e9c008401381be467c04e400380d6005405c8027000616dc276804706c202340074003804e0024009800300360944018801f0275009e0df80a900d600e40548013004e005c0df4027804e01c40548031027604a48514027802602a4018813b2042428a00ac01d002a02a401880270275004e075806b001e004c03892a3005e00c4094402f806203ac007806b002601c495182510232007409d90e700470ea40084013801e007401180131cb5008e064919f001202a200ec01d237200c401180dc8007015c001401d803a0034004401d8442007406081010e3219c4007401da372010c04980710062037400e8107005e088463f82b10236024c038825104b23d9405e4043806203b400e8107020600bc1f19091077a48cc025818f0b6605ec0038475003204cc0a681110b12128200ec01d001100be01891b901ba010c05e801d020e00bc8dc8043017a03b4553804f01e1010e8dc803101ba10a402880450086041c02690a280a300c48dc80dd05a203b405193070012041a027c429085a3e84038404d84a209642fa807080871bfc021803f0e12216a020d131001d00f612890a300c60e1201cd30701c100ce26d88e518ea1a7c15b860b148a129a017c11110dd009e0ca886e8043027497b80a6803f04dc99e401b803a003400d80c301a205dc0f186d50696007c00c8041004207c4248817a803f007400d8177018603440f186d5019e007c0be401b8036031400e8341058211f400682f5014a00841f5884301a602640cb80268037007400a8031003a006c017834b004f0074019884706ea1b54006804d0e121c440138039021a00f2026c6d505ee0bf42b483c9012200e4385803d9ada087201cc17d11c6001a017c03d0042006c36a800d008200e401380d5014a05d401782f4804f0074007802700e2013407382f4809b1b5415883c90291010600c827b01ce029201ec34b003900e600d86d5003a19a400c803302e605f41e4834b05ed00ce00c80490cd20ddc36a8847010e027c1a882fb02f200be1e4817c804f1b4c0138059016e211a013c6d30c5a0034554912a803700c4013800d003a314c00581370035009e0078027028201c42f78050804f003c00e83f9001a0b44026802700e2199c70f921508a205141b84027809a)) (q (ReplayFast.packedGroup 4 0xc4057804300660014003836322fe00b401c8009263a00bc01e8ce30029001e02e8e21000e0082002c003006202bc005801f00864bdc01c802d233e012c0b34001800600c405791b9007600049da801e8003000c0068005006202bc000801702cd00060058005001a16c401886690142002437f8049009a003c0ed801d00b2232c0008015061612e2007c00b0cd202842d8807900c601da006c0310006001400691b9001602bc021803b007a10b4004802f09b61d84010800f006a007a007c04509be014c036801b0e161c0438480190da21b54280926900ca261c02d809b05f9003600191b900650016004803e800700c4005800d000a000c091804e801b002c00280030246003a002c00b001a00940088161000600141ea800901f2044c0b0805300361c2c02f8037079a015c4e1400d801203e40b0871b0b6616dc0234003801245cc0068003004600c407c80250a7a00440b08012804b002c00740139fd60052006c1610026014c01280230006058400d8709001600c446f8067001a0724242802707460b3c02882f8804f00541e68061138500968b9803101f200940298ece804b002c29e804e8047058401f4007804a1c62001c0270062002c0359173000e000c0219273146d001e0118a3d066210040114003a2e6001c321800301f2) (ReplayFast.packedGroup 0 0x55221246e400580010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44089 : (runProg 6 (evenMask 217) (s44089,get4 s44089 0) p44089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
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
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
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
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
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
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h46 h54 h58 h61 h63 h64 h69 h80 h84 h91 h94 h99 h100 h104 h107 h116 h117 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s44089 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4022,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 Z787 80),Z5013,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z5823,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2547 121),(R Z6712 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4439,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z910,(R Z5288 u117 117),Z910,Z910⟩,⟨Z1893,Z6054,Z1893,Z1893⟩,⟨Z2857,(R (R Z6996 u28 28) u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z418 65),(R Z4695 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1132 7),Z5410,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6270,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3195 126),(R Z7510 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z586,Z4854,Z586,Z586⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5634 u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6514 u104 104),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3446,(R (R Z7754 u28 28) u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4091,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u80 Z808 80),(R Z5043 u117 117),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u65 Z1695 65),Z5845,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2612 u116 116),(R Z6844 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z293,Z4547,Z293,Z293⟩,⟨(R u84 Z1010 84),Z5327,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6114,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2908,(R Z7085 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z454,Z4741,Z454,Z454⟩,⟨(R u71 Z1171 71),Z5544,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2187,Z6380,Z2187,Z2187⟩,⟨(R u126 Z3302 126),(R Z7568 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z628,Z4884,Z628,Z628⟩,⟨(R u84 Z1431 84),Z5712,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2380 126),(R (R Z6552 u28 28) u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3545,(R Z7822 u99 99),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4239 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z845 65),(R Z5204 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1743,Z5958,Z1743,Z1743⟩,⟨(R Z2665 u99 99),Z6900,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 Z319 71),Z4583,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1051,Z5363,Z1051,Z1051⟩,⟨(R u7 Z1984 7),Z6158,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2953 121),(R Z7128 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z483,Z4781,Z483,Z483⟩,⟨Z1210,(R Z5573 u117 117),Z1210,Z1210⟩,⟨Z2261,(R Z6424 u99 99),Z2261,Z2261⟩,⟨Z3351,Z7639,Z3351,Z3351⟩⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),Z4927,(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5741,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2423 u43 43),(R Z6604 u99 99),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4303,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z888 u20 20),Z5261,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1789 u36 36) u43 43),Z6006,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R u126 Z2812 126),(R Z6972 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4655,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5391,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R Z2052 u36 36),Z6212,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z3046 121),Z7332,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z546,(R Z4822 u117 117),Z546,Z546⟩,⟨Z1235,Z5606,Z1235,Z1235⟩,⟨(R u100 Z2279 100),Z6472,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3388,(R Z7688 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),Z4973,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u63 Z1563 63),Z5772,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u80 Z2487 80),Z6664,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4031,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u80 Z795 80),(R Z5017 u117 117),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u80 Z1642 80),(R Z5828 u117 117),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2564,Z6719,Z2564,Z2564⟩⟩,⟨⟨Z267,Z4451,Z267,Z267⟩,⟨(R u84 Z944 84),Z5293,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1899,(R Z6062 u28 28),Z1899,Z1899⟩,⟨(R Z2874 u117 117),Z7003,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4703,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1141 7),Z5511,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2140,(R Z6286 u116 116),Z2140,Z2140⟩,⟨(R u126 Z3201 126),(R Z7522 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u80 Z591 80),Z4861,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1322,(R Z5639 u117 117),Z1322,Z1322⟩,⟨Z2326,Z6524,Z2326,Z2326⟩,⟨Z3489,(R (R Z7762 u28 28) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4103,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),Z5048,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R Z5853 u117 117),Z1712,Z1712⟩,⟨Z2623,Z6888,Z2623,Z2623⟩⟩,⟨⟨(R Z297 u69 69),Z4561,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5336 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1957,Z6126,Z1957,Z1957⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7090 u104 104),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨Z462,(R Z4747 u117 117),Z462,Z462⟩,⟨Z1177,Z5548,Z1177,Z1177⟩,⟨(R u107 Z2228 107),Z6390,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3306 126),(R (R Z7590 u28 28) u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z635,Z4889,Z635,Z635⟩,⟨(R u84 Z1435 84),Z5725,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2388 126),(R Z6566 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3551,(R Z7845 u104 104),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4247,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z853 65),(R Z5231 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1750 100),Z5974,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2677,(R Z6925 u99 99),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z327 71),Z4631,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5368,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u7 Z1992 7),Z6166,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),(R Z7133 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z487,Z4789,Z487,Z487⟩,⟨Z1217,Z5578,Z1217,Z1217⟩,⟨(R (R Z2267 u36 36) u43 43),Z6434,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨Z3357,(R Z7648 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u80 Z679 80),Z4935,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1490,(R Z5748 u117 117),Z1490,Z1490⟩,⟨(R u107 Z2432 107),Z6628,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4391,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z895,Z5265,Z895,Z895⟩,⟨(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116),Z6014,(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116)⟩,⟨(R u126 Z2818 126),Z6976,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4663,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1108,Z5395,Z1108,Z1108⟩,⟨(R Z2056 u36 36),(R Z6226 u116 116),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),Z7337,(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨Z561,Z4828,Z561,Z561⟩,⟨(R u57 Z1245 57),Z5612,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u100 Z2283 100),(R Z6486 u116 116),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3415,(R Z7696 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z725 7),Z4981,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 (R u27 Z1572 27) 63),Z5777,(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨(R Z2501 u104 104),(R Z6674 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4042,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u80 Z799 80),(R Z5032 u117 117),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1659,(R Z5833 u117 117),Z1659,Z1659⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6738 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z285,Z4514,Z285,Z285⟩,⟨(R u84 Z997 84),(R Z5299 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6080,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2878,Z7024,Z2878,Z2878⟩⟩,⟨⟨Z436,(R Z4714 u117 117),Z436,Z436⟩,⟨(R u7 Z1148 7),Z5516,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6356,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3207 126),Z7531,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z606,Z4865,Z606,Z606⟩,⟨Z1338,Z5644,Z1338,Z1338⟩,⟨Z2336,Z6532,Z2336,Z2336⟩,⟨Z3501,Z7775,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z4114,Z35,Z35⟩,⟨(R u1 Z823 1),Z5054,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1732,(R Z5858 u117 117),Z1732,Z1732⟩,⟨(R (R Z2635 u59 59) u179 179),Z6892,(R (R Z2635 u59 59) u179 179),(R (R Z2635 u59 59) u179 179)⟩⟩,⟨⟨(R u7 Z304 7),Z4567,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1023,Z5342,Z1023,Z1023⟩,⟨Z1969,Z6136,Z1969,Z1969⟩,⟨(R u57 Z2945 57),(R Z7108 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z472,Z4771,Z472,Z472⟩,⟨Z1197,(R Z5562 u117 117),Z1197,Z1197⟩,⟨(R u107 Z2238 107),Z6400,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3319,(R Z7594 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z644,Z4895,Z644,Z644⟩,⟨(R u84 Z1440 84),Z5732,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 Z2394 126),Z6580,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4286,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,Z5239,Z864,Z864⟩,⟨(R u100 Z1754 100),Z5986,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2731,Z6947,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z331 71),Z4639,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1076,Z5374,Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z6184,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z7169,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z491,Z4794,Z491,Z491⟩,⟨Z1222,Z5584,Z1222,Z1222⟩,⟨(R u107 Z2271 107),Z6446,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3375,(R Z7653 u99 99),Z3375,Z3375⟩⟩,⟨⟨Z685,Z4944,Z685,Z685⟩,⟨(R Z1498 u94 94),Z5763,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2451 u127 127),(R Z6638 u99 99),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3725⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4406 u117 117),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z902 84),Z5271,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116),Z6028,(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116)⟩,⟨(R u63 Z2827 63),(R Z6980 u116 116),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z387,Z4675,Z387,Z387⟩,⟨Z1118,Z5400,Z1118,Z1118⟩,⟨(R u57 Z2100 57),Z6244,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3116,(R Z7341 u116 116),Z3116,Z3116⟩⟩,⟨⟨Z575,Z4833,Z575,Z575⟩,⟨(R u121 Z1270 121),Z5625,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u100 Z2288 100),(R Z6496 u28 28),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3422,(R (R Z7725 u104 104) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4986,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5783 u117 117),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u57 Z2516 57),(R Z6686 u104 104),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4071,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 Z804 80),(R Z5038 u117 117),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u1 Z1672 1),Z5840,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2607 u116 116),(R Z6808 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z289,Z4531,Z289,Z289⟩,⟨(R u84 Z1002 84),Z5305,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1924,(R Z6094 u116 116),Z1924,Z1924⟩,⟨Z2897,(R Z7036 u116 116),Z2897,Z2897⟩⟩,⟨⟨Z446,Z4734,Z446,Z446⟩,⟨(R u71 Z1163 71),Z5534,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2177,(R Z6364 u28 28),Z2177,Z2177⟩,⟨(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R Z7539 u99 99),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z620,(R Z4879 u117 117),Z620,Z620⟩,⟨(R u27 Z1358 27),Z5650,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2345,(R (R Z6542 u28 28) u99 99),Z2345,Z2345⟩,⟨Z3517,Z7795,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4214,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z830 1),Z5200,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1738 u36 36),Z5866,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R Z2661 u116 116),(R Z6896 u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4575 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1044,Z5347,Z1044,Z1044⟩,⟨Z1975,Z6148,Z1975,Z1975⟩,⟨(R u121 Z2949 121),(R Z7118 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z478,Z4777,Z478,Z478⟩,⟨(R Z1205 u20 20),Z5567,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2242,(R Z6410 u28 28),Z2242,Z2242⟩,⟨Z3325,(R Z7603 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z650 u69 69),Z4901,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1461,Z5736,Z1461,Z1461⟩,⟨(R u63 Z2409 63),(R Z6594 u116 116),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4295,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z882,Z5244,Z882,Z882⟩,⟨Z1758,Z5996,Z1758,Z1758⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6956,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z335 7),Z4649,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1088,(R Z5378 u117 117),Z1088,Z1088⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6194 u28 28),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7252 u28 28) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u107 Z523 107),Z4813,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u84 Z1226 84),Z5602,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u107 Z2275 107),(R Z6456 u28 28),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3382,Z7677,Z3382,Z3382⟩⟩,⟨⟨(R u80 Z693 80),(R Z4948 u117 117),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u63 Z1557 63),Z5768,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R Z6650 u99 99),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,Z3752⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4414,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z906 84),Z5275,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1877,Z6040,Z1877,Z1877⟩,⟨(R u63 Z2836 63),Z6988,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4683,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1126 u94 94),Z5405,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2117 121),(R Z6256 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3121 u116 116),Z7492,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z582,Z4849,Z582,Z582⟩,⟨(R Z1282 u91 91),Z5629,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2310,(R Z6506 u99 99),Z2310,Z2310⟩,⟨Z3430,(R Z7737 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z748 71),Z5006,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1606,Z5818,Z1606,Z1606⟩,⟨Z2530,(R Z6702 u116 116),Z2530,Z2530⟩,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4026,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 Z788 80),Z5014,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1637,(R Z5824 u117 117),Z1637,Z1637⟩,⟨(R u121 Z2548 121),Z6713,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z247,Z4442,Z247,Z247⟩,⟨Z915,Z5289,Z915,Z915⟩,⟨Z1894,Z6056,Z1894,Z1894⟩,⟨Z2858,(R (R Z6999 u28 28) u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z421 65),Z4698,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1135 7),(R Z5412 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),Z6272,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3197 126),Z7513,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z588,Z4856,Z588,Z588⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5635,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6516 u104 104),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3447,(R Z7755 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4094,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u80 Z809 80),Z5044,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u65 Z1703 65),(R Z5847 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6884,Z2613,Z2613⟩⟩,⟨⟨(R Z294 u69 69),Z4557,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z1013 84),Z5330,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6118,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2913,Z7087,Z2913,Z2913⟩⟩,⟨⟨Z456,Z4744,Z456,Z456⟩,⟨(R u71 Z1172 71),Z5545,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2188,(R Z6382 u104 104),Z2188,Z2188⟩,⟨(R u126 Z3303 126),(R Z7578 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z629,(R Z4885 u117 117),Z629,Z629⟩,⟨Z1432,(R Z5713 u117 117),Z1432,Z1432⟩,⟨(R u126 Z2382 126),(R Z6554 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3546,(R (R Z7832 u99 99) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4243,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z847 65),Z5206,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1744,Z5960,Z1744,Z1744⟩,⟨Z2667,Z6919,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z320 71),Z4622,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1054,Z5365,Z1054,Z1054⟩,⟨(R u7 Z1986 7),Z6160,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2954 121),(R (R Z7130 u28 28) u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z484,Z4782,Z484,Z484⟩,⟨Z1212,Z5574,Z1212,Z1212⟩,⟨(R (R Z2263 u36 36) u43 43),Z6428,(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,⟨Z3352,(R Z7641 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),Z4930,(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1484,Z5744,Z1484,Z1484⟩,⟨(R u107 Z2428 107),(R Z6612 u104 104),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4306,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z891 84),Z5262,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1790 u36 36) u43 43),Z6008,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R u126 Z2813 126),Z6973,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4657 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1103,Z5392,Z1103,Z1103⟩,⟨(R Z2053 u36 36),(R Z6216 u104 104),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7333 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z548,Z4823,Z548,Z548⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5609,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2280,(R Z6474 u104 104),Z2280,Z2280⟩,⟨Z3390,(R (R Z7692 u28 28) u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),(R Z4975 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z5774,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R u80 Z2490 80),(R Z6666 u116 116),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4034 u117 117),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u80 Z796 80),Z5018,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u80 Z1649 80),Z5829,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2576,Z6720,Z2576,Z2576⟩⟩,⟨⟨Z268,(R Z4455 u117 117),Z268,Z268⟩,⟨(R u84 Z947 84),(R Z5294 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1902,(R Z6064 u28 28),Z1902,Z1902⟩,⟨(R (R Z2875 u117 117) u127 127),Z7010,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4710 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1143 7),Z5513,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2145,(R Z6288 u116 116),Z2145,Z2145⟩,⟨(R u126 Z3202 126),(R Z7527 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z592,Z4862,Z592,Z592⟩,⟨Z1328,Z5640,Z1328,Z1328⟩,⟨Z2330,(R Z6526 u116 116),Z2330,Z2330⟩,⟨Z3491,(R Z7765 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4106 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),Z5049,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1717,Z5854,Z1717,Z1717⟩,⟨Z2626,Z6889,Z2626,Z2626⟩⟩,⟨⟨(R Z298 u69 69),Z4562,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5337,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1959,(R Z6130 u28 28),Z1959,Z1959⟩,⟨(R Z2928 u104 104),Z7092,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z467,Z4748,Z467,Z467⟩,⟨Z1182,Z5549,Z1182,Z1182⟩,⟨(R u107 Z2234 107),Z6392,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3315 u127 127),(R Z7591 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z637,(R Z4890 u117 117),Z637,Z637⟩,⟨(R u84 Z1437 84),Z5726,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2390 126),(R Z6568 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3613,(R (R Z7848 u104 104) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4263,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z854 65),Z5233,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1751 100),Z5976,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6926,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4634 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5369 u117 117),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u7 Z1993 7),Z6168,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2958 121),(R (R Z7135 u28 28) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z488,Z4791,Z488,Z488⟩,⟨(R u84 Z1219 84),Z5579,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2268 u36 36),Z6440,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3359,(R (R Z7650 u28 28) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u80 Z680 80),Z4939,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1495 u94 94),Z5750,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u107 Z2434 107),(R Z6632 u99 99),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3691⟩⟩,⟨⟨⟨Z141,Z4399,Z141,Z141⟩,⟨Z897,Z5266,Z897,Z897⟩,⟨(R (R u100 (R Z1866 u99 99) 100) u104 104),Z6020,(R (R u100 (R Z1866 u99 99) 100) u104 104),(R (R u100 (R Z1866 u99 99) 100) u104 104)⟩,⟨(R Z2821 u117 117),(R Z6977 u104 104),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4666,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1109,Z5397,Z1109,Z1109⟩,⟨Z2083,(R Z6228 u116 116),Z2083,Z2083⟩,⟨(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),(R Z7338 u104 104),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u140 140),Z4830,(R (R (R Z572 u16 16) u28 28) u140 140),(R (R (R Z572 u16 16) u28 28) u140 140)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5613 u117 117),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2284,(R Z6488 u116 116),Z2284,Z2284⟩,⟨Z3417,Z7699,Z3417,Z3417⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4983,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1581,(R Z5779 u117 117),Z1581,Z1581⟩,⟨Z2507,(R Z6680 u104 104),Z2507,Z2507⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4055,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u80 Z800 80),Z5034,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u1 Z1663 1),Z5835,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6754 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z286,Z4523,Z286,Z286⟩,⟨(R u84 Z998 84),Z5301,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z6082 u104 104),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2884,(R Z7025 u116 116),Z2884,Z2884⟩⟩,⟨⟨Z440,(R Z4715 u117 117),Z440,Z440⟩,⟨(R u7 Z1149 7),(R Z5517 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6358,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7532 u99 99),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z609,Z4866,Z609,Z609⟩,⟨(R Z1339 u94 94),Z5645,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2339,(R Z6534 u28 28),Z2339,Z2339⟩,⟨Z3503,(R Z7776 u99 99),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4115,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z825 1),Z5195,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1734 u36 36),Z5860,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2652,Z6893,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z306 7),Z4570,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1027,Z5344,Z1027,Z1027⟩,⟨(R Z1971 u104 104),Z6138,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2946 57),Z7110,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z473,Z4773,Z473,Z473⟩,⟨Z1198,Z5563,Z1198,Z1198⟩,⟨(R u107 (R Z2239 u99 99) 107),Z6404,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨Z3321,(R (R Z7595 u28 28) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R Z646 u69 69),Z4896,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1443 u91 91),Z5733,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨Z2401,(R Z6584 u104 104),Z2401,Z2401⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4290,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z869,Z5240,Z869,Z869⟩,⟨Z1755,Z5988,Z1755,Z1755⟩,⟨Z2735,Z6950,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z332 71),Z4641,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1077,Z5375,Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z6188,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),(R Z7217 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z492,(R Z4795 u117 117),Z492,Z492⟩,⟨Z1223,Z5598,Z1223,Z1223⟩,⟨(R u107 Z2272 107),Z6448,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3376,Z7654,Z3376,Z3376⟩⟩,⟨⟨Z687,Z4945,Z687,Z687⟩,⟨Z1499,(R Z5764 u117 117),Z1499,Z1499⟩,⟨Z2454,(R Z6644 u99 99),Z2454,Z2454⟩,Z3727⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4407 u117 117),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z903 84),Z5272,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z6030,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u63 Z2830 63),Z6981,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4678 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1121,Z5401,Z1121,Z1121⟩,⟨(R u57 Z2102 57),Z6248,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3118 u116 116),Z7342,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u80 Z577 80),(R Z4834 u117 117),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u121 Z1271 121),Z5626,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2295,Z6498,Z2295,Z2295⟩,⟨Z3424,(R Z7728 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z742 71),(R Z4987 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1603 u127 127),(R Z5784 u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2518 57),(R Z6688 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4079,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z805 80),Z5039,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u1 Z1674 1),Z5841,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2608 u116 116),(R Z6839 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z290,(R Z4539 u117 117),Z290,Z290⟩,⟨(R u84 Z1004 84),(R Z5307 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1925,Z6100,Z1925,Z1925⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7043 u28 28),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z450,Z4735,Z450,Z450⟩,⟨(R u71 Z1165 71),Z5537,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2183,Z6368,Z2183,Z2183⟩,⟨(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R Z7541 u104 104),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z621,Z4880,Z621,Z621⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z5709,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩,⟨Z2346,(R (R Z6544 u28 28) u99 99),Z2346,Z2346⟩,⟨Z3519,(R Z7796 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4215,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z833 u145 145),Z5201,(R Z833 u145 145),(R Z833 u145 145)⟩,⟨(R u100 Z1739 100),(R Z5869 u117 117),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6897,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4579,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1046,(R Z5348 u117 117),Z1046,Z1046⟩,⟨(R Z1976 u104 104),(R Z6150 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2950 121),Z7120,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z479,Z4778,Z479,Z479⟩,⟨(R Z1207 u20 20),(R Z5568 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2254,(R Z6412 u28 28),Z2254,Z2254⟩,⟨Z3326,(R Z7612 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R Z651 u69 69),Z4921,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5738,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2411 63),(R Z6596 u116 116),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3647⟩⟩,⟨⟨⟨Z88,(R Z4298 u117 117),Z88,Z88⟩,⟨Z884,Z5245,Z884,Z884⟩,⟨Z1763,Z5998,Z1763,Z1763⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6957 u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z337 7),Z4650,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5379,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2044,(R Z6196 u28 28),Z2044,Z2044⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7253 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u107 Z526 107),Z4816,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u84 Z1227 84),Z5603,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u107 (R u100 Z2276 100) 107),Z6460,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,⟨Z3384,(R Z7679 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R Z703 u94 94),Z4949,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u27 Z1558 27),Z5769,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R Z6652 u99 99),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4415,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z907,Z5285,Z907,Z907⟩,⟨Z1879,Z6046,Z1879,Z1879⟩,⟨(R u63 Z2839 63),(R Z6990 u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u1 Z404 1),Z4686,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1127 u94 94),Z5406,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2119 121),Z6260,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3123 u116 116),Z7504,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u80 Z583 80),Z4851,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1288,Z5630,Z1288,Z1288⟩,⟨Z2313,(R Z6508 u99 99),Z2313,Z2313⟩,⟨Z3441,(R (R Z7739 u28 28) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z749 71),Z5007,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5819 u117 117),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2535 121),(R Z6704 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4027,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 Z790 80),Z5015,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u80 Z1638 80),Z5825,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2556 u117 117),Z6717,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z263,Z4443,Z263,Z263⟩,⟨Z917,Z5290,Z917,Z917⟩,⟨Z1897,Z6058,Z1897,Z1897⟩,⟨(R (R Z2872 u117 117) u127 127),Z7001,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4699,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1137 7),(R Z5413 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),(R Z6276 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3198 126),Z7518,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u80 Z589 80),Z4857,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5636,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2323,Z6518,Z2323,Z2323⟩,⟨Z3449,(R Z7758 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4098,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u80 Z810 80),Z5045,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u65 Z1704 65),(R Z5848 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,Z6885,Z2619,Z2619⟩⟩,⟨⟨(R Z295 u69 69),Z4558,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z1017 84),Z5333,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6120,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7088 u99 99),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨Z457,Z4745,Z457,Z457⟩,⟨(R u71 Z1174 71),Z5546,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2221 107),(R Z6384 u104 104),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3304 126),(R Z7588 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z631,Z4886,Z631,Z631⟩,⟨Z1433,Z5714,Z1433,Z1433⟩,⟨(R u126 Z2384 126),(R Z6560 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3547,(R Z7842 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4245,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z849 65),Z5224,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,Z5964,Z1746,Z1746⟩,⟨Z2668,Z6920,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z321 71),Z4623,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1060,Z5366,Z1060,Z1060⟩,⟨(R u7 Z1987 7),(R Z6162 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),(R Z7131 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z485,Z4786,Z485,Z485⟩,⟨(R u84 Z1213 84),Z5575,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2264 u36 36) u43 43),(R Z6430 u104 104),(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨Z3353,(R Z7643 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4931,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1485,Z5745,Z1485,Z1485⟩,⟨Z2429,Z6620,Z2429,Z2429⟩,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4307,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z892 84),Z5263,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1791 u43 43),(R Z6010 u104 104),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 Z2815 126),Z6974,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4658 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1105,(R Z5393 u117 117),Z1105,Z1105⟩,⟨Z2054,Z6218,Z2054,Z2054⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7334,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z550,Z4824,Z550,Z550⟩,⟨(R u57 Z1242 57),Z5610,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2281,(R Z6476 u104 104),Z2281,Z2281⟩,⟨Z3412,(R Z7693 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z722 7),Z4976,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u63 Z1569 63),(R Z5775 u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u80 Z2493 80),(R Z6668 u116 116),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4038,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u80 Z797 80),Z5019,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u80 Z1652 80),Z5830,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6721 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z269,Z4459,Z269,Z269⟩,⟨(R u84 Z950 84),Z5295,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1908,Z6068,Z1908,Z1908⟩,⟨(R Z2876 u127 127),(R Z7016 u99 99),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4711 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1145 7),Z5514,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2151,Z6292,Z2151,Z2151⟩,⟨(R u126 Z3204 126),(R (R Z7529 u28 28) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z596,Z4863,Z596,Z596⟩,⟨(R Z1336 u94 94),Z5641,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2332,(R Z6528 u116 116),Z2332,Z2332⟩,⟨Z3498,(R (R Z7768 u28 28) u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4107 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z819 1),(R Z5051 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1729,Z5855,Z1729,Z1729⟩,⟨Z2632,Z6890,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z302 7),Z4563,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5338,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1960,(R Z6132 u28 28),Z1960,Z1960⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7097 u28 28),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z469,Z4749,Z469,Z469⟩,⟨Z1184,Z5560,Z1184,Z1184⟩,⟨(R u107 (R Z2236 u99 99) 107),(R Z6394 u116 116),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨Z3317,(R (R Z7592 u28 28) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z638,Z4891,Z638,Z638⟩,⟨(R u84 Z1438 84),Z5727,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2391 126),Z6572,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3632,(R Z7851 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4269,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z856 65),Z5236,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1752 100),Z5980,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6929,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4635 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5370,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u7 Z1995 7),Z6172,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2959 121),(R Z7136 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z489,Z4792,Z489,Z489⟩,⟨(R u84 Z1220 84),(R Z5581 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2269 107),(R Z6442 u116 116),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3372,(R Z7651 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u80 Z682 80),Z4941,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1496 u94 94),Z5761,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u107 Z2438 107),(R (R Z6634 u99 99) u104 104),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3694⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4403,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z899,Z5269,Z899,Z899⟩,⟨(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116),(R Z6022 u116 116),(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116)⟩,⟨Z2825,Z6978,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z366 71),Z4667,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1112,Z5398,Z1112,Z1112⟩,⟨(R u57 Z2089 57),Z6232,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),Z7339,(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨(R u80 Z573 80),Z4831,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u57 Z1253 57),Z5614,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u100 Z2285 100),Z6492,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3418,Z7722,Z3418,Z3418⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4984,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1582,Z5780,Z1582,Z1582⟩,⟨(R u57 Z2509 57),(R (R Z6682 u104 104) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4058,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u80 Z801 80),Z5036,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u1 Z1666 1),Z5838,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2596,Z6767,Z2596,Z2596⟩⟩,⟨⟨Z287,Z4526,Z287,Z287⟩,⟨(R u84 Z999 84),(R Z5303 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6084 u104 104),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2885,Z7026,Z2885,Z2885⟩⟩,⟨⟨Z443,Z4722,Z443,Z443⟩,⟨(R u71 Z1158 71),Z5518,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6360,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u63 Z3231 63),(R Z7537 u116 116),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z615,Z4876,Z615,Z615⟩,⟨(R Z1340 u94 94),(R Z5647 u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2342,(R Z6536 u28 28),Z2342,Z2342⟩,⟨Z3505,(R Z7779 u99 99),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4199,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z827 1),Z5197,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1735 u36 36),(R Z5863 u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2657,(R Z6894 u99 99),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z309 7),Z4571,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1032,Z5345,Z1032,Z1032⟩,⟨(R Z1972 u104 104),(R Z6142 u99 99),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2947 57),Z7112,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z476,Z4774,Z476,Z476⟩,⟨Z1202,Z5564,Z1202,Z1202⟩,⟨(R u107 (R Z2240 u99 99) 107),Z6406,(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨Z3322,(R Z7596 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z647 u69 69),(R Z4898 u117 117),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1447,(R Z5734 u117 117),Z1447,Z1447⟩,⟨Z2403,Z6586,Z2403,Z2403⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4291,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z873,Z5241,Z873,Z873⟩,⟨Z1756,(R Z5990 u28 28),Z1756,Z1756⟩,⟨Z2738,Z6953,Z2738,Z2738⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4642,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1079,Z5376,Z1079,Z1079⟩,⟨(R u71 Z2019 71),Z6190,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),(R Z7225 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z493,Z4796,Z493,Z493⟩,⟨Z1224,Z5600,Z1224,Z1224⟩,⟨(R u107 (R u100 Z2273 100) 107),Z6450,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,⟨Z3378,Z7659,Z3378,Z3378⟩⟩,⟨⟨(R u80 Z689 80),Z4946,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1553,Z5765,Z1553,Z1553⟩,⟨Z2459,(R (R Z6646 u99 99) u116 116),Z2459,Z2459⟩,Z3729⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4409,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z904 84),(R Z5273 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1871,Z6032,Z1871,Z1871⟩,⟨Z2832,Z6983,Z2832,Z2832⟩⟩,⟨⟨(R u1 Z392 1),(R Z4679 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1123 u94 94),Z5403,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6250,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3119 u116 116),Z7364,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u80 Z578 80),Z4835,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u121 Z1279 121),Z5627,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2306,Z6500,Z2306,Z2306⟩,⟨Z3425,Z7729,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z745 71),Z4989,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5786,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u57 Z2524 57),(R Z6694 u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4082,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u80 Z806 80),Z5040,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u65 Z1692 65),(R Z5843 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2610 u116 116),(R (R Z6841 u28 28) u99 99),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z291,Z4543,Z291,Z291⟩,⟨(R u84 Z1007 84),(R Z5308 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1928,Z6102,Z1928,Z1928⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7083,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z452,Z4738,Z452,Z452⟩,⟨(R u71 Z1167 71),(R Z5538 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2185,(R Z6374 u99 99),Z2185,Z2185⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z7545,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z623,Z4881,Z623,Z623⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z5710,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩,⟨Z2347,(R Z6548 u28 28),Z2347,Z2347⟩,⟨Z3521,(R Z7817 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4223,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z840 65),Z5202,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1740 100),Z5954,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6898,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4581,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1047,Z5349,Z1047,Z1047⟩,⟨Z1977,(R Z6152 u104 104),Z1977,Z1977⟩,⟨(R u121 Z2951 121),Z7122,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z481,Z4779,Z481,Z481⟩,⟨(R Z1208 u20 20),Z5569,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2255,Z6416,Z2255,Z2255⟩,⟨Z3327,(R Z7621 u116 116),Z3327,Z3327⟩⟩,⟨⟨Z652,Z4924,Z652,Z652⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5739 u117 117),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2415 63),Z6598,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4299 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z885 u20 20),Z5258,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1787 u36 36) u43 43),(R Z6002 u99 99),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6961 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z338 7),Z4651,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5380,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2046,Z6200,Z2046,Z2046⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7255 u28 28) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u107 Z532 107),Z4819,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1228,(R Z5604 u117 117),Z1228,Z1228⟩,⟨(R u107 (R u100 Z2277 100) 107),Z6464,(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,⟨Z3385,(R (R Z7680 u104 104) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z705,Z4950,Z705,Z705⟩,⟨(R u27 Z1559 27),(R Z5770 u117 117),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R Z6654 u104 104),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4430,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z908,Z5286,Z908,Z908⟩,⟨Z1885,Z6048,Z1885,Z1885⟩,⟨(R u63 Z2840 63),(R Z6992 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u1 Z405 1),Z4687,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1128 u94 94),(R Z5408 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6264,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7506,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u80 Z584 80),Z4852,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1296,Z5632,Z1296,Z1296⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6510,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3443,(R Z7740 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z751 71),(R Z5008 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z5820,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2541 121),Z6708,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4030,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u80 Z794 80),Z5016,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u80 Z1640 80),Z5826,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2560,Z6718,Z2560,Z2560⟩⟩,⟨⟨Z265,Z4447,Z265,Z265⟩,⟨(R Z940 u20 20),Z5292,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1898,Z6060,Z1898,Z1898⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7002 u99 99),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4702,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1139 7),Z5415,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z6284,Z2136,Z2136⟩,⟨(R u126 Z3200 126),(R Z7520 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u80 Z590 80),Z4860,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1316,Z5638,Z1316,Z1316⟩,⟨Z2325,Z6522,Z2325,Z2325⟩,⟨Z3488,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4099,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z811,(R Z5047 u117 117),Z811,Z811⟩,⟨(R Z1706 u99 99),Z5850,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2620,Z6887,Z2620,Z2620⟩⟩,⟨⟨(R Z296 u69 69),Z4559,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5334,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6124,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R Z2926 u116 116),Z7089,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z459,Z4746,Z459,Z459⟩,⟨(R u71 Z1175 71),(R Z5547 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2222 107),Z6386,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3305 126),(R Z7589 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z632,Z4887,Z632,Z632⟩,⟨(R u84 Z1434 84),Z5715,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2386 126),(R (R Z6562 u28 28) u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3550,(R (R Z7844 u104 104) u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4246,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z851 65),Z5227,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1749 100),Z5968,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2671,Z6923,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z322 71),Z4627,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1070 u69 69),Z5367,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1990 7),(R Z6164 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),(R (R Z7132 u28 28) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z486,Z4788,Z486,Z486⟩,⟨(R u84 Z1215 84),(R Z5577 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2266 u36 36) u43 43),(R Z6432 u104 104),(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,⟨Z3355,(R (R Z7647 u28 28) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R Z4933 u117 117),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1487,(R Z5747 u117 117),Z1487,Z1487⟩,⟨Z2431,(R Z6622 u116 116),Z2431,Z2431⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4371,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z894 84),(R Z5264 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1859 100),(R Z6012 u104 104),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u126 Z2816 126),(R Z6975 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4659 u117 117),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1106,Z5394,Z1106,Z1106⟩,⟨(R Z2055 u36 36),Z6224,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3071,(R Z7336 u99 99),Z3071,Z3071⟩⟩,⟨⟨Z555,Z4827,Z555,Z555⟩,⟨(R u57 Z1244 57),Z5611,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u100 Z2282 100),Z6484,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3413,(R (R Z7695 u28 28) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z723 7),Z4977,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u63 (R u27 Z1571 27) 63),Z5776,(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨(R u80 Z2499 80),Z6672,(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4041,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u80 Z798 80),Z5030,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1654 u94 94),(R Z5832 u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6725,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z270,Z4462,Z270,Z270⟩,⟨(R Z969 u91 91),Z5296,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1919 u69 69),(R Z6076 u99 99),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7022 u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4713 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1146 7),Z5515,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6354,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3205 126),(R Z7530 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z599,(R Z4864 u117 117),Z599,Z599⟩,⟨(R Z1337 u94 94),(R Z5643 u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2334,Z6530,Z2334,Z2334⟩,⟨Z3500,(R Z7769 u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4111,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z821 1),(R Z5052 u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1730,(R Z5857 u117 117),Z1730,Z1730⟩,⟨(R (R Z2634 u59 59) u179 179),(R Z6891 u28 28),(R (R Z2634 u59 59) u179 179),(R (R Z2634 u59 59) u179 179)⟩⟩,⟨⟨(R u7 Z303 7),Z4566,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5341,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1968,Z6134,Z1968,Z1968⟩,⟨(R (R Z2930 u104 104) u116 116),Z7107,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨Z470,Z4768,Z470,Z470⟩,⟨Z1196,Z5561,Z1196,Z1196⟩,⟨(R u107 (R Z2237 u99 99) 107),(R Z6396 u116 116),(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨Z3318,(R Z7593 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z641,Z4892,Z641,Z641⟩,⟨Z1439,Z5730,Z1439,Z1439⟩,⟨(R u126 Z2393 126),(R Z6576 u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3633,(R Z7852 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4274,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z859,Z5237,Z859,Z859⟩,⟨(R u100 Z1753 100),Z5984,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6931,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z330 71),Z4638,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5371,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u7 Z1996 7),Z6180,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2960 121),Z7141,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z490,Z4793,Z490,Z490⟩,⟨(R u84 Z1221 84),(R Z5582 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 (R u100 Z2270 100) 107),(R Z6444 u116 116),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,⟨Z3373,Z7652,Z3373,Z3373⟩⟩,⟨⟨Z683,Z4942,Z683,Z683⟩,⟨(R Z1497 u94 94),Z5762,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u107 Z2440 107),(R (R Z6636 u99 99) u104 104),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3696⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4405 u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z901 84),Z5270,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R u100 (R Z1868 u99 99) 100) u116 116),(R Z6024 u116 116),(R (R u100 (R Z1868 u99 99) 100) u116 116),(R (R u100 (R Z1868 u99 99) 100) u116 116)⟩,⟨Z2826,Z6979,Z2826,Z2826⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4674,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1114,(R Z5399 u117 117),Z1114,Z1114⟩,⟨(R u57 Z2093 57),Z6240,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3104,Z7340,Z3104,Z3104⟩⟩,⟨⟨Z574,Z4832,Z574,Z574⟩,⟨(R u121 Z1268 121),Z5615,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u100 Z2286 100),(R Z6494 u28 28),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3420,(R Z7723 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4985,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R (R Z1601 u91 91) u127 127),Z5781,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u57 Z2512 57),(R (R Z6684 u104 104) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4059,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u80 Z803 80),Z5037,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u1 Z1668 1),(R Z5839 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2605,Z6795,Z2605,Z2605⟩⟩,⟨⟨Z288,Z4527,Z288,Z288⟩,⟨(R u84 Z1001 84),Z5304,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6092,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2888,(R (R Z7029 u104 104) u116 116),Z2888,Z2888⟩⟩,⟨⟨Z444,Z4723,Z444,Z444⟩,⟨(R u71 Z1161 71),Z5519,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2171,(R Z6362 u28 28),Z2171,Z2171⟩,⟨(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z7538,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z618,Z4877,Z618,Z618⟩,⟨(R u27 Z1352 27),(R Z5648 u117 117),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2344,(R Z6538 u28 28),Z2344,Z2344⟩,⟨Z3506,(R (R Z7780 u99 99) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4210,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z828 1),Z5198,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1736 u36 36),(R Z5864 u117 117),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6895,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4574 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1038,Z5346,Z1038,Z1038⟩,⟨(R Z1974 u104 104),(R Z6144 u99 99),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R Z7113 u104 104),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨Z477,Z4776,Z477,Z477⟩,⟨(R Z1203 u20 20),Z5566,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6408,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3323,Z7597,Z3323,Z3323⟩⟩,⟨⟨(R Z649 u69 69),(R Z4899 u117 117),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1459,Z5735,Z1459,Z1459⟩,⟨(R u63 Z2404 63),Z6592,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4294,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z881,(R Z5243 u117 117),Z881,Z881⟩,⟨Z1757,(R Z5992 u28 28),Z1757,Z1757⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6955,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z334,Z4643,Z334,Z334⟩,⟨Z1082,Z5377,Z1082,Z1082⟩,⟨(R u71 Z2023 71),Z6192,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2964 121),(R Z7248 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4797,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u84 Z1225 84),Z5601,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u107 Z2274 107),Z6452,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3380,(R Z7673 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u80 Z691 80),Z4947,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u27 Z1554 27),Z5766,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R Z6648 u99 99) u116 116),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3732⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4411,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z905 84),Z5274,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1876,Z6036,Z1876,Z1876⟩,⟨(R u63 Z2834 63),Z6986,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u1 Z396 1),Z4682,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1124 u94 94),(R Z5404 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2115 121),Z6252,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3120,(R Z7491 u28 28),Z3120,Z3120⟩⟩,⟨⟨Z581,Z4836,Z581,Z581⟩,⟨(R u121 Z1280 121),(R Z5628 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2308,Z6502,Z2308,Z2308⟩,⟨Z3427,(R Z7735 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z746 71),Z5005,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5817,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u57 Z2525 57),Z6698,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4083,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u80 Z807 80),Z5042,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u65 Z1694 65),Z5844,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,(R (R Z6843 u28 28) u104 104),Z2611,Z2611⟩⟩,⟨⟨Z292,Z4546,Z292,Z292⟩,⟨(R u84 Z1008 84),Z5310,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1937,Z6104,Z1937,Z1937⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7084,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z453,Z4740,Z453,Z453⟩,⟨(R u71 Z1169 71),Z5540,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2186,(R Z6376 u99 99),Z2186,Z2186⟩,⟨(R u126 Z3301 126),(R Z7558 u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z625,Z4883,Z625,Z625⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z5711,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩,⟨(R u126 Z2377 126),(R (R Z6550 u28 28) u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3524,(R (R Z7821 u99 99) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4226,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z843 65),Z5203,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1741 100),Z5956,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6899 u116 116),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4582,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1049,Z5350,Z1049,Z1049⟩,⟨(R u7 Z1981 7),Z6154,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2952 121),(R Z7123 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z482,(R Z4780 u117 117),Z482,Z482⟩,⟨(R u84 Z1209 84),Z5570,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2258,(R Z6422 u99 99),Z2258,Z2258⟩,⟨Z3328,Z7622,Z3328,Z3328⟩⟩,⟨⟨Z657,Z4926,Z657,Z657⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5740,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2417 63),Z6600,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4302,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z887 u20 20),Z5260,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1788 u36 36),(R Z6004 u99 99),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 Z2809 126),Z6965,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4654,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5390,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z2051 u36 36),(R Z6208 u99 99),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7322 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z540 u91 91),Z4820,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1232,Z5605,Z1232,Z1232⟩,⟨(R u107 Z2278 107),(R Z6468 u99 99),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3386,(R Z7687 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),Z4972,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u63 (R u27 Z1560 27) 63),Z5771,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨(R u80 Z2484 80),(R Z6656 u104 104),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4437,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z909,Z5287,Z909,Z909⟩,⟨Z1888,Z6052,Z1888,Z1888⟩,⟨Z2848,(R Z6995 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z415 65),(R Z4694 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1129,Z5409,Z1129,Z1129⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6268 u99 99),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7508,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u80 Z585 80),Z4853,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5633,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6512,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3445,(R (R Z7753 u28 28) u99 99),Z3445,Z3445⟩⟩,⟨⟨(R u80 Z785 80),Z5010,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),Z5821,(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2542 121),(R Z6710 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4010⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44089 ok44089)
