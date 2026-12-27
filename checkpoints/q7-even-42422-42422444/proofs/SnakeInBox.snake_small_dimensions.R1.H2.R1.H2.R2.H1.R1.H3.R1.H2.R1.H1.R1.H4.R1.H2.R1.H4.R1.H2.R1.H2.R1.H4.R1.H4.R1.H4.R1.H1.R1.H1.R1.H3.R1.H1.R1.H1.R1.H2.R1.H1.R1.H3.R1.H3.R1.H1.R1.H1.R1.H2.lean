import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s26211 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117012563684425818) (lf 90117) (lf 90117)) (node (lf 125905692565667) (lf 9150593972437638709312) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758980237) (lf 138003608223786) (lf 13758980237) (lf 13758980237)) (node (lf 974943) (lf 108863999754266) (lf 974943) (lf 974943))) (node (node (lf 106507) (lf 9150666010240467468316) (lf 106507) (lf 106507)) (node (lf 401455) (lf 1035944469642133588) (lf 401455) (lf 401455)) (node (lf 1126021967399051474) (lf 630578717441228808) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3309867) (lf 7969885249331675054128) (lf 3309867) (lf 3309867))) (node (node (lf 12013723795) (lf 125356405981236) (lf 12013723795) (lf 12013723795)) (node (lf 1107986675685277846) (lf 134699302060040) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 61029942616103) (lf 792708308187611144) (lf 61029942616103) (lf 61029942616103)) (lf 11543863340)) (node (node (lf 85232590957989897410068490) (lf 8043645209526441345082) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412128323) (lf 137999715434522) (lf 46734412128323) (lf 46734412128323)) (node (lf 17248952559) (lf 101164465848332) (lf 17248952559) (lf 17248952559)) (lf 105562176553024))) (node (node (node (lf 1138823) (lf 1080990363735162982) (lf 1138823) (lf 1138823)) (node (lf 12282290339) (lf 1026937269984591944) (lf 12282290339) (lf 12282290339)) (node (lf 16174915729) (lf 1130534360165761072) (lf 16174915729) (lf 16174915729)) (node (lf 3318163) (lf 972878685319921696) (lf 3318163) (lf 3318163))) (node (node (lf 6346382602072256233604) (lf 954857684640268332) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11216124826914795126800) (lf 136354743648356) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6510338127) (lf 666607518621007880) (lf 6510338127) (lf 6510338127)) (node (lf 3227975) (lf 122058139566174) (lf 3227975) (lf 3227975))) (node (node (lf 14295474325) (lf 8412553067204515938358) (lf 14295474325) (lf 14295474325)) (node (lf 1515701) (lf 138001058463756) (lf 1515701) (lf 1515701)) (node (lf 1108016365720617126) (lf 891787499989942280) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 12080021515)) (node (node (lf 1302559) (lf 9150503897146556252218) (lf 1302559) (lf 1302559)) (node (lf 1026937276495052932) (lf 137999447048224) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2056439) (lf 8781370836397368541204) (lf 2056439) (lf 2056439)) (lf 116553870278663))) (node (node (node (lf 2483134469) (lf 7527109337371195686940) (lf 2483134469) (lf 2483134469)) (node (lf 101166882275492) (lf 1080987063388209224) (lf 101166882275492) (lf 101166882275492)) (node (lf 48933972254741) (lf 1103500669115629636) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293455) (lf 972867686445547556) (lf 3293455) (lf 3293455))) (node (node (lf 1302667) (lf 8855473077860397006892) (lf 1302667) (lf 1302667)) (node (lf 3959857203) (lf 1117019159479009382) (lf 3959857203) (lf 3959857203)) (node (lf 15101321377) (lf 972852292208508936) (lf 15101321377) (lf 15101321377)) (node (lf 3252619) (lf 999917871512141912) (lf 3252619) (lf 3252619))) (node (node (lf 819742003734659206) (lf 1008906378532159542) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362526767) (lf 137998641741844) (lf 4362526767) (lf 4362526767)) (node (lf 60480320978986) (lf 828743704692031500) (lf 60480320978986) (lf 60480320978986)) (lf 100064618414134)) (node (node (lf 53330676293661) (lf 9150611983537613340730) (lf 53330676293661) (lf 53330676293661)) (node (lf 57730333745223) (lf 138001058660388) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121147495) (lf 909808495569223700) (lf 8121147495) (lf 8121147495)) (lf 112157300195339))) (node (node (node (lf 73735) (lf 9150503880653881835548) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 131955086458956) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287332425) (lf 138002266128458) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277083) (lf 8781559997477323096102) (lf 3277083) (lf 3277083))) (node (node (lf 1187981) (lf 8412580087702768582708) (lf 1187981) (lf 1187981)) (node (lf 101716973625493) (lf 134699301552136) (lf 101716973625493) (lf 101716973625493)) (node (lf 15504007331) (lf 828753600028393480) (lf 15504007331) (lf 15504007331)) (lf 10470121500)) (node (node (lf 14563942537) (lf 126456051843126) (lf 14563942537) (lf 14563942537)) (node (lf 1597507) (lf 1130494776001740822) (lf 1597507) (lf 1597507)) (node (lf 7449960551) (lf 6493974566855176880140) (lf 7449960551) (lf 7449960551)) (lf 102263910105146)) (node (node (lf 1335331) (lf 9150503900445091135552) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 1103490771497566246) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9445854497302812229816) (lf 7969885235038023893014) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 15033491552)))) (node (node (node (node (lf 155655) (lf 1080987065200279648) (lf 155655) (lf 155655)) (node (lf 15369412773) (lf 8855473088855513284672) (lf 15369412773) (lf 15369412773)) (node (lf 13758931085) (lf 134702523875376) (lf 13758931085) (lf 13758931085)) (node (lf 17249018081) (lf 972886377069330458) (lf 17249018081) (lf 17249018081))) (node (node (lf 1155211) (lf 819749695013699628) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 9150666041026793046100) (lf 7449468971) (lf 7449468971)) (node (lf 14832853205) (lf 7453115184498247565320) (lf 14832853205) (lf 14832853205)) (node (lf 3260721) (lf 891820490707484740) (lf 3260721) (lf 3260721))) (node (node (lf 46732801122323) (lf 136351522422836) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115288719541) (lf 1103463281961631756) (lf 106115288719541) (lf 106115288719541)) (node (lf 61029808136231) (lf 999900281473581064) (lf 61029808136231) (lf 61029808136231)) (lf 1035922481624170540)) (node (node (lf 15944730714125) (lf 8855301948771138011194) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 16845832218) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153054011731837104) (lf 891789699013197836) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 12886007872))) (node (node (node (lf 1335435) (lf 136348770959466) (lf 1335435) (lf 1335435)) (node (lf 15503646887) (lf 1117009263874179144) (lf 15503646887) (lf 15503646887)) (node (lf 16107798672) (lf 134703731900490) (lf 16107798672) (lf 16107798672)) (node (lf 3227913) (lf 7969885240535582031904) (lf 3227913) (lf 3227913))) (node (node (lf 7527046286980775231620) (lf 116559775957036) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953460911) (lf 16643981418) (lf 12953460911) (lf 12953460911)) (node (lf 123160269373598) (lf 675614713715015688) (lf 123160269373598) (lf 123160269373598)) (node (lf 3162443) (lf 7969885260326791331908) (lf 3162443) (lf 3162443))) (node (node (lf 99516339626117) (lf 864791188845625398) (lf 99516339626117) (lf 99516339626117)) (node (lf 16711688377) (lf 1130514566540247052) (lf 16711688377) (lf 16711688377)) (node (lf 57731273498697) (lf 909801898499457032) (lf 57731273498697) (lf 57731273498697)) (lf 1026919677798285323)) (node (node (lf 6375612447) (lf 8486457139288823463994) (lf 6375612447) (lf 6375612447)) (node (lf 56629748359235) (lf 1130511269347491872) (lf 56629748359235) (lf 56629748359235)) (node (lf 2056419) (lf 81370840121364) (lf 2056419) (lf 2056419)) (lf 119856096297032))) (node (node (node (lf 4630814725) (lf 864776895194464284) (lf 4630814725) (lf 4630814725)) (node (lf 101166882259080) (lf 1117018059967332424) (lf 101166882259080) (lf 101166882259080)) (node (lf 48384216432660) (lf 138001863475268) (lf 48384216432660) (lf 48384216432660)) (node (lf 3227925) (lf 828759099599880230) (lf 3227925) (lf 3227925))) (node (node (lf 1433759) (lf 9150666019036560490540) (lf 1433759) (lf 1433759)) (node (lf 12550840499) (lf 1130480481410842632) (lf 12550840499) (lf 12550840499)) (node (lf 17248821465) (lf 7231844327605877866504) (lf 17248821465) (lf 17248821465)) (lf 116557292929035)) (node (node (lf 10805764233) (lf 1080963973643829302) (lf 10805764233) (lf 10805764233)) (node (lf 11732417493144888000542) (lf 138001058529300) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 16175177933) (lf 7969660049559096819724) (lf 16175177933) (lf 16175177933)) (lf 954863185889493046)) (node (node (lf 10805829789) (lf 1080966172667363386) (lf 10805829789) (lf 10805829789)) (node (lf 48933166948361) (lf 1130514568150859812) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798647) (lf 792716001010728982) (lf 7986798647) (lf 7986798647)) (lf 14228185172))) (node (node (node (lf 1122439) (lf 119857237147676) (lf 1122439) (lf 1122439)) (node (lf 26391299260428) (lf 8855473095452583051340) (lf 26391299260428) (lf 26391299260428)) (node (lf 1549291054346960968) (lf 1103512765085892696) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3244321) (lf 972874282441244714) (lf 3244321) (lf 3244321))) (node (node (lf 1450129) (lf 12080185396) (lf 1450129) (lf 1450129)) (node (lf 1098977826827436180) (lf 134702523547656) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 57181383442500) (lf 7969741112153366380552) (lf 57181383442500) (lf 57181383442500)) (lf 1026906486276390940)) (node (node (lf 972865490509791368) (lf 8412724203990356328502) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 13356277955) (lf 1103489670912180246) (lf 13356277955) (lf 13356277955)) (node (lf 16108085478) (lf 720652913172807692) (lf 16108085478) (lf 16108085478)) (lf 981886982408585274)) (node (node (lf 3422904355) (lf 8486457142587358347328) (lf 3422904355) (lf 3422904355)) (node (lf 981896882577490058) (lf 134701315325990) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056379) (lf 999881587628425238) (lf 2056379) (lf 2056379)) (lf 1138794)))) (node (node (node (node (lf 548883) (lf 1035953267949748324) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 9150666030031676768320) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707854107422429315212) (lf 1130512369932877872) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248821441) (lf 7305649331493499338784) (lf 17248821441) (lf 17248821441))) (node (node (lf 42334217707533) (lf 7084387488397454164012) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702695) (lf 136354072559706) (lf 11879702695) (lf 11879702695)) (node (lf 15101305037) (lf 666607513386516488) (lf 15101305037) (lf 15101305037)) (node (lf 3277119) (lf 972886383511928902) (lf 3277119) (lf 3277119))) (node (node (lf 10182981059645553156100) (lf 9150611980239078457396) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12953526455) (lf 137998104739852) (lf 12953526455) (lf 12953526455)) (node (lf 135805726941383) (lf 7453367386077380771848) (lf 135805726941383) (lf 135805726941383)) (lf 1116987274648551468)) (node (node (lf 88521223348365) (lf 1008908577555415098) (lf 88521223348365) (lf 88521223348365)) (node (lf 125908377182403) (lf 138001997414426) (lf 125908377182403) (lf 125908377182403)) (node (lf 811059) (lf 675621314945531924) (lf 811059) (lf 811059)) (lf 1008911878976176192))) (node (node (node (lf 1597603) (lf 9150395794262824747036) (lf 1597603) (lf 1597603)) (node (lf 11208532105) (lf 15435874376) (lf 11208532105) (lf 11208532105)) (node (lf 12470404363979179180050) (lf 16443179112) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3178765) (lf 101166075953188) (lf 3178765) (lf 3178765))) (node (node (lf 385055) (lf 131952938975276) (lf 385055) (lf 385055)) (node (lf 16174686381) (lf 9150612001129799385178) (lf 16174686381) (lf 16174686381)) (node (lf 1843297) (lf 7969669054559328321544) (lf 1843297) (lf 1843297)) (node (lf 3342667) (lf 972885278631592004) (lf 3342667) (lf 3342667))) (node (node (lf 7822230220957683957892) (lf 8412580088802280210486) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959840795) (lf 137998105378828) (lf 3959840795) (lf 3959840795)) (node (lf 66528037642341) (lf 1071931485487693832) (lf 66528037642341) (lf 66528037642341)) (lf 98965375500340)) (node (node (lf 253975) (lf 126456320278586) (lf 253975) (lf 253975)) (node (lf 12027736546106338197510) (lf 1103500666699710496) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1859763) (lf 8781442893991406600212) (lf 1859763) (lf 1859763)) (lf 126453166161992))) (node (node (node (lf 13221568645) (lf 954848888547246108) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 131948912394312) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311307415701) (lf 1103500669249847366) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211543) (lf 972878685722574886) (lf 3211543) (lf 3211543))) (node (node (lf 2214731789) (lf 8486322028001467220020) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 1130485978969063432) (lf 12282388643) (lf 12282388643)) (node (lf 1859683) (lf 738665108498317320) (lf 1859683) (lf 1859683)) (lf 810733704162213916)) (node (node (lf 14564139159) (lf 8486421108292781178934) (lf 14564139159) (lf 14564139159)) (node (lf 106115288670369) (lf 1103500665894404116) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906480301) (lf 7305586270103599759372) (lf 15906480301) (lf 15906480301)) (lf 1008906381418037302)) (node (node (lf 10805813393) (lf 12885491776) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 134701181108260) (lf 1663051) (lf 1663051)) (node (lf 2039929) (lf 828753600967917590) (lf 2039929) (lf 2039929)) (lf 1026937272601968724))) (node (node (node (lf 1122313) (lf 136349911810076) (lf 1122313) (lf 1122313)) (node (lf 96768634421388) (lf 125358553464916) (lf 96768634421388) (lf 96768634421388)) (node (lf 16711950553) (lf 134706147213416) (lf 16711950553) (lf 16711950553)) (node (lf 3211559) (lf 12348882986) (lf 3211559) (lf 3211559))) (node (node (lf 3422724115) (lf 1080962874132201524) (lf 3422724115) (lf 3422724115)) (node (lf 3691405335) (lf 1103490769484300296) (lf 3691405335) (lf 3691405335)) (node (lf 125909316706469) (lf 101164196904968) (lf 125909316706469) (lf 125909316706469)) (lf 1080949681804935196)) (node (node (lf 972878685320413320) (lf 1026920777712959542) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 13624729795) (lf 1130514567211335702) (lf 13624729795) (lf 13624729795)) (node (lf 131957436235950) (lf 792710503452721164) (lf 131957436235950) (lf 131957436235950)) (lf 1035930178205564986)) (node (node (lf 15235063971) (lf 125357211287616) (lf 15235063971) (lf 15235063971)) (node (lf 119860392116362) (lf 138000520839210) (lf 119860392116362) (lf 119860392116362)) (node (lf 2105589) (lf 891800691847462938) (lf 2105589) (lf 2105589)) (lf 16644137080)))) (node (node (node (node (lf 1138821) (lf 1080989264223535204) (lf 1138821) (lf 1138821)) (node (lf 10847144907794593103878) (lf 1035940071326974024) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989319) (lf 1103503966308384816) (lf 6375989319) (lf 6375989319)) (node (lf 3227907) (lf 747685506053357600) (lf 3227907) (lf 3227907))) (node (node (lf 81000834017446539126980612) (lf 864785691287486508) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 131956428636256) (lf 1450033) (lf 1450033)) (node (lf 14832738461) (lf 7305577260705321746440) (lf 14832738461) (lf 14832738461)) (node (lf 3260741) (lf 111063023288394) (lf 3260741) (lf 3260741))) (node (node (lf 99516339626131) (lf 837769591081353270) (lf 99516339626131) (lf 99516339626131)) (node (lf 16711622839) (lf 1130494775330652172) (lf 16711622839) (lf 16711622839)) (node (lf 1108016365720846534) (lf 8781532959386884407304) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 837768496066019380)) (node (node (lf 120957017759892) (lf 1116994970222919738) (lf 120957017759892) (lf 120957017759892)) (node (lf 125908377182341) (lf 16845176858) (lf 125908377182341) (lf 125908377182341)) (node (lf 2056437) (lf 1071938082556821524) (lf 2056437) (lf 2056437)) (lf 1080969471201902599))) (node (node (node (lf 1409359877) (lf 8412535038512355262492) (lf 1409359877) (lf 1409359877)) (node (lf 12416589989) (lf 1026940568519524424) (lf 12416589989) (lf 12416589989)) (node (lf 14698569923) (lf 1103490773510832196) (lf 14698569923) (lf 14698569923)) (node (lf 3162383) (lf 909828290805055524) (lf 3162383) (lf 3162383))) (node (node (lf 1187979) (lf 8486529189186280128556) (lf 1187979) (lf 1187979)) (node (lf 16174686353) (lf 9150621013826612281444) (lf 16174686353) (lf 16174686353)) (node (lf 6510280736) (lf 74769609474056) (lf 6510280736) (lf 6510280736)) (node (lf 3318163) (lf 8191327255104513048646) (lf 3318163) (lf 3318163))) (node (node (lf 10671546515) (lf 918834384642572342) (lf 10671546515) (lf 10671546515)) (node (lf 16778748082) (lf 1130491477332590612) (lf 16778748082) (lf 16778748082)) (node (lf 61030076801099) (lf 6051198665889813790732) (lf 61030076801099) (lf 61030076801099)) (lf 1116991671687872523)) (node (node (lf 14966595743) (lf 981886980462428218) (lf 14966595743) (lf 14966595743)) (node (lf 126457193447558) (lf 1130534359092019232) (lf 126457193447558) (lf 126457193447558)) (node (lf 2007269) (lf 882786897804951572) (lf 2007269) (lf 2007269)) (lf 13691347020))) (node (node (node (lf 11074183301) (lf 1035913683047874588) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 8486457149184428113996) (lf 1417261) (lf 1417261)) (node (lf 9002984002601856041108) (lf 138001997692998) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326231) (lf 7305793449980110340134) (lf 3326231) (lf 3326231))) (node (node (lf 3288604689) (lf 102266661453876) (lf 3288604689) (lf 3288604689)) (node (lf 29140480991253) (lf 1103472077786349576) (lf 29140480991253) (lf 29140480991253)) (node (lf 15504023779) (lf 7453223270889304653832) (lf 15504023779) (lf 15504023779)) (lf 85771235688476)) (node (node (lf 12416360585) (lf 8486457137089800208438) (lf 12416360585) (lf 12416360585)) (node (lf 140750441873584) (lf 1130534358286712852) (lf 140750441873584) (lf 140750441873584)) (node (lf 62129856929871) (lf 891789696731136012) (lf 62129856929871) (lf 62129856929871)) (lf 1116992772475125814)) (node (node (lf 123708011454621) (lf 1080969471201968192) (lf 123708011454621) (lf 123708011454621)) (node (lf 58829040083011) (lf 134702523793446) (lf 58829040083011) (lf 58829040083011)) (node (lf 8121139288) (lf 8781442895090918227990) (lf 8121139288) (lf 8121139288)) (lf 1117009265149542484))) (node (node (node (lf 1188989884648439812) (lf 9150611967044938924060) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1062946280693858444) (lf 8486511196778003169364) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232909840411) (lf 630578716367486984) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326247) (lf 891813893100847152) (lf 3326247) (lf 3326247))) (node (node (lf 5570256915) (lf 8265096207105371308084) (lf 5570256915) (lf 5570256915)) (node (lf 101717107859607) (lf 1103500665089097736) (lf 101717107859607) (lf 101717107859607)) (node (lf 1099008066820014244) (lf 1071931485487185928) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 837764098019508268)) (node (node (lf 50031738707987) (lf 864793387868880954) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235375299) (lf 137998776467478) (lf 15235375299) (lf 15235375299)) (node (lf 7584202856) (lf 7305703363693911605260) (lf 7584202856) (lf 7584202856)) (lf 102263910383674)) (node (node (lf 55528894341157) (lf 136352327729216) (lf 55528894341157) (lf 55528894341157)) (node (lf 5167988748) (lf 138001863180330) (lf 5167988748) (lf 5167988748)) (node (lf 2007261) (lf 101166210138138) (lf 2007261) (lf 2007261)) (lf 1035947770391609434))))) (node (node (node (node (node (lf 155653) (lf 1026943869671735392) (lf 155653) (lf 155653)) (node (lf 12148121765) (lf 1026926275271098432) (lf 12148121765) (lf 12148121765)) (node (lf 112713566560397) (lf 16442523690) (lf 112713566560397) (lf 112713566560397)) (node (lf 909407) (lf 111063023042586) (lf 909407) (lf 909407))) (node (node (lf 221195) (lf 6715425585324827770924) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 8855473099850629562452) (lf 7449485359) (lf 7449485359)) (node (lf 1126021967399051466) (lf 6493884492663606050824) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3178801) (lf 891809490222497840) (lf 3178801) (lf 3178801))) (node (node (lf 14161207443) (lf 126455917625396) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 137997836943368) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65427989127207) (lf 882806691161735176) (lf 65427989127207) (lf 65427989127207)) (lf 981879286095626284)) (node (node (lf 1286173) (lf 8412580091001303466042) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 137999849668634) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175194289) (lf 7305793435686459179020) (lf 16175194289) (lf 16175194289)) (lf 105562444988480))) (node (node (node (lf 1204359) (lf 1117019160485757030) (lf 1204359) (lf 1204359)) (node (lf 15503515811) (lf 1035944469373550664) (lf 15503515811) (lf 15503515811)) (node (lf 16175079569) (lf 134703329247300) (lf 16175079569) (lf 16175079569)) (node (lf 3326211) (lf 101165808025632) (lf 3326211) (lf 3326211))) (node (node (lf 7526974222789667537028) (lf 11543314476) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 91882494649641645491191824) (lf 131956831289446) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6376087631) (lf 675614712641273864) (lf 6376087631) (lf 6376087631)) (node (lf 3260743) (lf 1071978769453793374) (lf 3260743) (lf 3260743))) (node (node (lf 12147925125) (lf 8486340043499488362550) (lf 12147925125) (lf 12147925125)) (node (lf 16711622837) (lf 1103489670241091596) (lf 16711622837) (lf 16711622837)) (node (lf 9076870067985174806694) (lf 8781541966586139164680) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 12080734260)) (node (node (lf 2214846491) (lf 116560715481146) (lf 2214846491) (lf 2214846491)) (node (lf 8412670172895966150788) (lf 1130500274231050272) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2023651) (lf 828753600833699860) (lf 2023651) (lf 2023651)) (lf 116557292929096))) (node (node (node (lf 4630618117) (lf 8043618171436002656284) (lf 4630618117) (lf 4630618117)) (node (lf 96768164659336) (lf 1035953265466703944) (lf 96768164659336) (lf 96768164659336)) (node (lf 48384216547396) (lf 1103503967650562116) (lf 48384216547396) (lf 48384216547396)) (node (lf 3326223) (lf 101166210170918) (lf 3326223) (lf 3326223))) (node (node (lf 1433739) (lf 9150620983040286703660) (lf 1433739) (lf 1433739)) (node (lf 3557187619) (lf 9150666050922397696102) (lf 3557187619) (lf 3557187619)) (node (lf 141302345490593) (lf 999873890375385096) (lf 141302345490593) (lf 141302345490593)) (lf 3187075)) (node (node (lf 10805764245) (lf 1026920777310076982) (lf 10805764245) (lf 10805764245)) (node (lf 532535) (lf 1103478675661520916) (lf 532535) (lf 532535)) (node (lf 60480320782378) (lf 7231790286609372577804) (lf 60480320782378) (lf 60480320782378)) (lf 100064886849590)) (node (node (lf 10625612834976808796176) (lf 1035930175990972474) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933166964745) (lf 1103489671851704356) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121147447) (lf 972858890352525332) (lf 8121147447) (lf 8121147447)) (lf 1080976068271767563))) (node (node (node (lf 188423) (lf 116558702215196) (lf 188423) (lf 188423)) (node (lf 26391299309604) (lf 136353133035596) (lf 26391299309604) (lf 26391299309604)) (node (lf 66526963769429) (lf 1130534361910591562) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293467) (lf 972868785957175334) (lf 3293467) (lf 3293467))) (node (node (lf 11879456905) (lf 864790091615698996) (lf 11879456905) (lf 11879456905)) (node (lf 1098979476296319140) (lf 137997836435464) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1035953273856082082) (lf 7231871349203642138632) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 981870490002604060)) (node (node (lf 14564139169) (lf 131953610063926) (lf 14564139169) (lf 14564139169)) (node (lf 4765294659) (lf 137998775959574) (lf 4765294659) (lf 4765294659)) (node (lf 7449960527) (lf 828750301761896460) (lf 7449960527) (lf 7449960527)) (lf 918836587893719098)) (node (node (lf 2617548835) (lf 116561118134336) (lf 2617548835) (lf 2617548835)) (node (lf 99740291179273090748661770) (lf 1130512369261789222) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1121531563521802424) (lf 8191246163922941165590) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 15033524320)))) (node (node (node (node (lf 286731) (lf 1117015861950873696) (lf 286731) (lf 286731)) (node (lf 15369281669) (lf 9150620994035402981440) (lf 15369281669) (lf 15369281669)) (node (lf 14832738445) (lf 138001058758704) (lf 14832738445) (lf 14832738445)) (node (lf 17249018049) (lf 1071965570347876378) (lf 17249018049) (lf 17249018049))) (node (node (lf 1663115) (lf 100067101294636) (lf 1663115) (lf 1663115)) (node (lf 385063) (lf 125358956118106) (lf 385063) (lf 385063)) (node (lf 14832853197) (lf 7969624018563054534664) (lf 14832853197) (lf 14832853197)) (node (lf 3309873) (lf 972885284000301124) (lf 3309873) (lf 3309873))) (node (node (lf 46732801187861) (lf 9150566944242804670516) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639157) (lf 1130484879725854732) (lf 12416639157) (lf 12416639157)) (node (lf 131407143526599) (lf 101164197412872) (lf 131407143526599) (lf 131407143526599)) (lf 94565113888779)) (node (node (lf 18143888187405) (lf 9150449853951027707962) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926090784102505085681668) (lf 134703328296986) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 974931) (lf 8781541968785162420236) (lf 974931) (lf 974931)) (lf 12885426187))) (node (node (node (lf 1597579) (lf 1117024658312331376) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 14630469704) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16107962512) (lf 138002266783818) (lf 16107962512) (lf 16107962512)) (node (lf 3260681) (lf 891800694129475616) (lf 3260681) (lf 3260681))) (node (node (lf 253969) (lf 8486457131592242069548) (lf 253969) (lf 253969)) (node (lf 16174686383) (lf 136355548954736) (lf 16174686383) (lf 16174686383)) (node (lf 123160269373598) (lf 7231799291609604079624) (lf 123160269373598) (lf 123160269373598)) (node (lf 3195211) (lf 891820485338775620) (lf 3195211) (lf 3195211))) (node (node (lf 117108525670533) (lf 7822284278442500816950) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711688377) (lf 1103503963892465676) (lf 16711688377) (lf 16711688377)) (node (lf 66528037642343) (lf 8191327221019652587528) (lf 66528037642343) (lf 66528037642343)) (lf 1026919680415924276)) (node (node (lf 2080595991) (lf 9150539925943575281722) (lf 2080595991) (lf 2080595991)) (node (lf 12027628456416746422278) (lf 1103490771094913056) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2056403) (lf 828759098391920660) (lf 2056403) (lf 2056403)) (lf 123154362794056))) (node (node (node (lf 9463472261) (lf 105563585773596) (lf 9463472261) (lf 9463472261)) (node (lf 32438747504683) (lf 126450951569480) (lf 32438747504683) (lf 32438747504683)) (node (lf 119311307530437) (lf 1103512763743715396) (lf 119311307530437) (lf 119311307530437)) (node (lf 3277077) (lf 882806693175001126) (lf 3277077) (lf 3277077))) (node (node (lf 783713206245867654) (lf 6863008549512073887796) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 12148170915) (lf 1103463281693196296) (lf 12148170915) (lf 12148170915)) (node (lf 15101272225) (lf 7305631303900850290696) (lf 15101272225) (lf 15101272225)) (lf 1105931)) (node (node (lf 12416458903) (lf 1116992771199664182) (lf 12416458903) (lf 12416458903)) (node (lf 1581121) (lf 1103489670777962516) (lf 1581121) (lf 1581121)) (node (lf 16175177901) (lf 8191020978444014092300) (lf 16175177901) (lf 16175177901)) (lf 12214919222)) (node (node (lf 106113677910173) (lf 1116994970223198266) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729259970569) (lf 1103500666968145956) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712130791) (lf 999881586956779542) (lf 16712130791) (lf 16712130791)) (lf 14227767307))) (node (node (node (lf 1237127) (lf 123155772080156) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 9150621000632472748108) (lf 97318390243469) (lf 97318390243469)) (node (lf 136904298930389) (lf 134705073422430) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277089) (lf 108863999754282) (lf 3277089) (lf 3277089))) (node (node (lf 1204243) (lf 1008905279020531764) (lf 1204243) (lf 1204243)) (node (lf 1098979476296204436) (lf 138001058430984) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 57181383442468) (lf 747672311913824264) (lf 57181383442468) (lf 57181383442468)) (lf 1035913685262712860)) (node (node (lf 972878685320429716) (lf 8855446061760190873654) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 13624713411) (lf 1130511268676403222) (lf 13624713411) (lf 13624713411)) (node (lf 131957436235950) (lf 7969732107153134878732) (lf 131957436235950) (lf 131957436235950)) (lf 981886982677020730)) (node (node (lf 6644129827) (lf 9150539929242110165056) (lf 6644129827) (lf 6644129827)) (node (lf 112163810721930) (lf 137999850209318) (lf 112163810721930) (lf 112163810721930)) (node (lf 2105595) (lf 1071939182069088278) (lf 2105595) (lf 2105595)) (lf 16107233392)))) (node (node (node (node (lf 548899) (lf 125351439925259) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 954875276826345544) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 1130514568956166192) (lf 5302214727) (lf 5302214727)) (node (lf 3162371) (lf 738678306798600224) (lf 3162371) (lf 3162371))) (node (node (lf 42334217805837) (lf 837764093523214380) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040468655) (lf 125359358771296) (lf 16040468655) (lf 16040468655)) (node (lf 15101304989) (lf 5903624711100845686792) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 999907981276201030) (lf 3350935) (lf 3350935))) (node (node (lf 10537312403) (lf 8855473082258443518004) (lf 10537312403) (lf 10537312403)) (node (lf 12953526455) (lf 1103469879031496716) (lf 12953526455) (lf 12953526455)) (node (lf 135805726941351) (lf 7969876220142187741192) (lf 135805726941351) (lf 135805726941351)) (lf 1116987274916986924)) (node (node (lf 121506840682645) (lf 1026922976333332538) (lf 121506840682645) (lf 121506840682645)) (node (lf 125908377247941) (lf 138002265882650) (lf 125908377247941) (lf 125908377247941)) (node (lf 679987) (lf 81366679240724) (lf 679987) (lf 679987)) (lf 1026926277485690944))) (node (node (node (lf 7158066364012550996100) (lf 6863008536317934354460) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589991) (lf 868424) (lf 12416589991) (lf 12416589991)) (node (lf 14698586323) (lf 16845832296) (lf 14698586323) (lf 14698586323)) (node (lf 3195149) (lf 972867685371428900) (lf 3195149) (lf 3195149))) (node (node (lf 647199) (lf 136350985551916) (lf 647199) (lf 647199)) (node (lf 132504104607917) (lf 8855473106447699329120) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332690018337) (lf 8191029983444245594120) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342675) (lf 999906876395864132) (lf 3342675) (lf 3342675))) (node (node (lf 1237015) (lf 8486367065097252634678) (lf 1237015) (lf 1237015)) (node (lf 3959775259) (lf 1130534357749841932) (lf 3959775259) (lf 3959775259)) (node (lf 62129454227529) (lf 5534689831825006821388) (lf 62129454227529) (lf 62129454227529)) (lf 1080962874132037643)) (node (node (lf 6375596055) (lf 12483117114) (lf 6375596055) (lf 6375596055)) (node (lf 13356253318) (lf 1130525562998865952) (lf 13356253318) (lf 13356253318)) (node (lf 1728691) (lf 972878684514615316) (lf 1728691) (lf 1728691)) (lf 9329000520))) (node (node (node (lf 10000375941) (lf 10469572636) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 136347495776328) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510330671253) (lf 1103503967784779846) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227927) (lf 999900283486847014) (lf 3227927) (lf 3227927))) (node (node (lf 3288473613) (lf 819754095341912116) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 137997836304392) (lf 12282388627) (lf 12282388627)) (node (lf 6913040483) (lf 6493992579054663139336) (lf 6913040483) (lf 6913040483)) (lf 819740903148535836)) (node (node (lf 10805747849) (lf 116560447045686) (lf 10805747849) (lf 10805747849)) (node (lf 141300197695665) (lf 1130525562193559572) (lf 141300197695665) (lf 141300197695665)) (node (lf 1957999) (lf 675616916899020812) (lf 1957999) (lf 1957999)) (lf 1035927979182309430)) (node (node (lf 12953329821) (lf 1008911876090298432) (lf 12953329821) (lf 12953329821)) (node (lf 50033081294923) (lf 1130534359360454692) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528440295513) (lf 7305658333195195957270) (lf 66528440295513) (lf 66528440295513)) (lf 1035944471856726100))) (node (node (node (lf 1188959098322862084) (lf 9150566931048665137180) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 129754184655012) (lf 14227947604) (lf 129754184655012) (lf 129754184655012)) (node (lf 136354476007636) (lf 138004682096744) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227943) (lf 130854232637482) (lf 3227943) (lf 3227943))) (node (node (lf 5570207763) (lf 1116991671688036404) (lf 5570207763) (lf 5570207763)) (node (lf 3691307031) (lf 1130512367248523272) (lf 3691307031) (lf 3691307031)) (node (lf 1099008066820260036) (lf 891787497708011528) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1116978478823964700)) (node (node (lf 50029725442067) (lf 8855464076158700388406) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161600707) (lf 1103500666028621846) (lf 14161600707) (lf 14161600707)) (node (lf 16040902830) (lf 101164465340428) (lf 16040902830) (lf 16040902830)) (lf 102261695397895)) (node (node (lf 1017911383462019235) (lf 126456722931776) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1679437) (lf 16443179050) (lf 1679437) (lf 1679437)) (node (lf 2105581) (lf 909815090625380378) (lf 2105581) (lf 2105581)) (lf 1008926172627337306)))) (node (node (node (node (lf 1204357) (lf 1117018060974129252) (lf 1204357) (lf 1204357)) (node (lf 10847144912192639614982) (lf 1117004865827602504) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449731143) (lf 1130525564072607792) (lf 7449731143) (lf 7449731143)) (node (lf 3252619) (lf 7305703374689027883040) (lf 3252619) (lf 3252619))) (node (node (lf 95118293082253) (lf 105564659515436) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416622125) (lf 136354475212896) (lf 35737416622125) (lf 35737416622125)) (node (lf 1826911) (lf 7453151213295266594824) (lf 1826911) (lf 1826911)) (node (lf 3342661) (lf 999917876880851032) (lf 3342661) (lf 3342661))) (node (node (lf 117108525670547) (lf 7822257256844736544822) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622839) (lf 137998104870924) (lf 16711622839) (lf 16711622839)) (node (lf 1108016365720846502) (lf 7453376393276635529224) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 864790093830291508)) (node (node (lf 120957017759884) (lf 7822338323837052616762) (lf 120957017759884) (lf 120957017759884)) (node (lf 1026937276964839618) (lf 138004682096666) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2007267) (lf 720657307058569236) (lf 2007267) (lf 2007267)) (lf 1080969473014235200))) (node (node (node (lf 2483101701) (lf 8486322014807327686684) (lf 2483101701) (lf 2483101701)) (node (lf 11879620745) (lf 1035947767908483144) (lf 11879620745) (lf 11879620745)) (node (lf 14698569875) (lf 1130512371275055172) (lf 14698569875) (lf 14698569875)) (node (lf 3211535) (lf 101166076461092) (lf 3211535) (lf 3211535))) (node (node (lf 1187975) (lf 1026915280154820652) (lf 1187975) (lf 1187975)) (node (lf 8855301943827497320592) (lf 1080989262411546724) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101321437) (lf 792708304429334536) (lf 15101321437) (lf 15101321437)) (node (lf 3342687) (lf 972886378143219782) (lf 3342687) (lf 3342687))) (node (node (lf 12282159251) (lf 954863182198407222) (lf 12282159251) (lf 12282159251)) (node (lf 4362559543) (lf 1103472078591655956) (lf 4362559543) (lf 4362559543)) (node (lf 61030076604459) (lf 6124985642184786214924) (lf 61030076604459) (lf 61030076604459)) (lf 1116991672963498036)) (node (node (lf 14966579351) (lf 8855419042361449857082) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964805) (lf 1130494776941264932) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007253) (lf 7969885233938512265236) (lf 2007253) (lf 2007253)) (lf 981896878281670732))) (node (node (node (lf 13221666949) (lf 85769021095964) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 9150539935839179931724) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002017000365523092) (lf 1103512763877933126) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162395) (lf 7453376409769309945894) (lf 3162395) (lf 3162395))) (node (node (lf 9731940489) (lf 837768493851426868) (lf 9731940489) (lf 9731940489)) (node (lf 3557179428) (lf 1130493675550572552) (lf 3557179428) (lf 3557179428)) (node (lf 15369789635) (lf 738665112659066888) (lf 15369789635) (lf 15369789635)) (lf 954848892238331932)) (node (node (lf 14563844233) (lf 9150539923744552026166) (lf 14563844233) (lf 14563844233)) (node (lf 140750441873568) (lf 137998775828502) (lf 140750441873568) (lf 140750441873568)) (node (lf 62129856929839) (lf 909804095509053452) (lf 62129856929839) (lf 62129856929839)) (lf 864793387331960839)) (node (node (lf 12953329809) (lf 1116998268757803072) (lf 12953329809) (lf 12953329809)) (node (lf 58829979623499) (lf 138001058676774) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121024600) (lf 101165136936982) (lf 8121024600) (lf 8121024600)) (lf 14630838362))) (node (node (node (lf 1188989885118226438) (lf 8855473069064303984668) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1433647) (lf 1008922871877861460) (lf 1433647) (lf 1433647)) (node (lf 50033349713947) (lf 5903588682303826657288) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162411) (lf 972878686393663536) (lf 3162411) (lf 3162411))) (node (node (lf 10134659219) (lf 9150539922645040398388) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 1130522262853320712) (lf 135802102669463) (lf 135802102669463)) (node (lf 1892455) (lf 7231916385199915925512) (lf 1892455) (lf 1892455)) (lf 864785695783780396)) (node (node (lf 85231410240267290920763402) (lf 7527136375461634375738) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8338874188302428700867) (lf 1130534358420930582) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129789796400) (lf 7969786150348663422988) (lf 62129789796400) (lf 62129789796400)) (lf 1080966174479351866)) (node (node (lf 10773348923200854310916) (lf 8855419045659984740416) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 42336164282380) (lf 134703462531114) (lf 42336164282380) (lf 42336164282380)) (node (lf 1941725) (lf 96760244813850) (lf 1941725) (lf 1941725)) (lf 119856096428122))))) (node (node (node (node (node (lf 286725) (lf 1035951068926492768) (lf 286725) (lf 286725)) (node (lf 15369347237) (lf 9150611986836148224064) (lf 15369347237) (lf 15369347237)) (node (lf 14832738501) (lf 16845176874) (lf 14832738501) (lf 14832738501)) (node (lf 7919747166) (lf 12348882970) (lf 7919747166) (lf 7919747166))) (node (node (lf 352267) (lf 9150395803058917769260) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 1080980466318524500) (lf 3154468903) (lf 3154468903)) (node (lf 1126020867820241098) (lf 7231754255613330292744) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3211569) (lf 972874283515314224) (lf 3211569) (lf 3211569))) (node (node (lf 945853788350218387) (lf 12080463924) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1107986675685179542) (lf 1103512759717183496) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 57731273252903) (lf 891813890416492552) (lf 57731273252903) (lf 57731273252903)) (lf 1008900883859898412)) (node (node (lf 18143888236565) (lf 8486367067296275890234) (lf 18143888236565) (lf 18143888236565)) (node (lf 55530505183301) (lf 16844668954) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175177905) (lf 7453376395475658784780) (lf 16175177905) (lf 16175177905)) (lf 918839886428602432))) (node (node (node (lf 1597575) (lf 1117019160754192486) (lf 1597575) (lf 1597575)) (node (lf 12282355879) (lf 116555346772040) (lf 12282355879) (lf 12282355879)) (node (lf 16107962572) (lf 134703463465030) (lf 16107962572) (lf 16107962572)) (node (lf 3178761) (lf 7305793446681575456800) (lf 3178761) (lf 3178761))) (node (node (lf 7527046280383705464964) (lf 1008900880974020652) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124835161333678096) (lf 136354877866086) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12913153249393756454942) (lf 5903633718300100444168) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293511) (lf 130854232637544) (lf 3293511) (lf 3293511))) (node (node (lf 14295408773) (lf 837769593363054646) (lf 14295408773) (lf 14295408773)) (node (lf 16711622837) (lf 1103490769752735756) (lf 16711622837) (lf 16711622837)) (node (lf 62129454243941) (lf 7969903241739952013320) (lf 62129454243941) (lf 62129454243941)) (lf 981883684142137396)) (node (node (lf 2214846487) (lf 8265096210403906191418) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276964839556) (lf 134702523744288) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2023635) (lf 747678908983590932) (lf 2023635) (lf 2023635)) (lf 116557561364552))) (node (node (node (lf 2483200005) (lf 837755299711893532) (lf 2483200005) (lf 2483200005)) (node (lf 101166211170440) (lf 125351439925320) (lf 101166211170440) (lf 101166211170440)) (node (lf 48384216547348) (lf 1130525565414785092) (lf 48384216547348) (lf 48384216547348)) (node (lf 3178773) (lf 891803990382428198) (lf 3178773) (lf 3178773))) (node (node (lf 1302663) (lf 1080958476085968940) (lf 1302663) (lf 1302663)) (node (lf 3557187603) (lf 1117024657037197418) (lf 3557187603) (lf 3557187603)) (node (lf 15101305049) (lf 6125039683181291503624) (lf 15101305049) (lf 15101305049)) (lf 3219847)) (node (node (lf 10134659209) (lf 1035927976699035702) (lf 10134659209) (lf 10134659209)) (node (lf 532511) (lf 1130500273425743892) (lf 532511) (lf 532511)) (node (lf 58830449360938) (lf 7305577262904345001996) (lf 58830449360938) (lf 58830449360938)) (lf 918834388870463542)) (node (node (lf 10625756950164884652048) (lf 8855473085556978401338) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57729259986953) (lf 1103490771363348516) (lf 57729259986953) (lf 57729259986953)) (node (lf 974951) (lf 999880488116797460) (lf 974951) (lf 974951)) (lf 1080976070084001868))) (node (node (node (lf 319495) (lf 8486457122796149047324) (lf 319495) (lf 319495)) (node (lf 26391299309580) (lf 8486511192379956658252) (lf 26391299309580) (lf 26391299309580)) (node (lf 66526426865737) (lf 1103503968992739416) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178785) (lf 101166881308714) (lf 3178785) (lf 3178785))) (node (node (lf 1187977) (lf 9150449850652492824628) (lf 1187977) (lf 1187977)) (node (lf 1098979476296319124) (lf 1103478674856214536) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1876069) (lf 7305658325498614562824) (lf 1876069) (lf 1876069)) (lf 1008892087766876188)) (node (node (lf 14564139145) (lf 136351656640566) (lf 14564139145) (lf 14564139145)) (node (lf 5033730115) (lf 1130500273559961622) (lf 5033730115) (lf 5033730115)) (node (lf 110620845065368920025317422) (lf 7305631306099873546252) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 12482723851)) (node (node (lf 2885984291) (lf 8265096213702441074752) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385788735498) (lf 1130514568285077542) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1153058410180837560) (lf 891795196571336726) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 15301959780)))) (node (node (node (node (lf 548875) (lf 1117015862219309152) (lf 548875) (lf 548875)) (node (lf 125906229502117) (lf 1080969471202246720) (lf 125906229502117) (lf 125906229502117)) (node (lf 15906480269) (lf 1103489672657010736) (lf 15906480269) (lf 15906480269)) (node (lf 17248952545) (lf 1071967769371164698) (lf 17248952545) (lf 17248952545))) (node (node (lf 1155085) (lf 8486322023603420708908) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 126458467762266) (lf 7449468967) (lf 7449468967)) (node (lf 14832853149) (lf 8190984947447971807240) (lf 14832853149) (lf 14832853149)) (node (lf 3211583) (lf 107764488405060) (lf 3211583) (lf 3211583))) (node (node (lf 10182981046450943836164) (lf 9150593965840568942644) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12416639157) (lf 1130485979237498892) (lf 12416639157) (lf 12416639157)) (node (lf 131407143526567) (lf 1071957875511640072) (lf 131407143526567) (lf 131407143526567)) (lf 94567328989228)) (node (node (lf 15944663597068) (lf 954865381221662778) (lf 15944663597068) (lf 15944663597068)) (node (lf 117111747289283) (lf 138001863180314) (lf 117111747289283) (lf 117111747289283)) (node (lf 974899) (lf 909804097522712588) (lf 974899) (lf 974899)) (lf 12886040640))) (node (node (node (lf 1335443) (lf 6715389547731715719196) (lf 1335443) (lf 1335443)) (node (lf 11879637157) (lf 15033172040) (lf 11879637157) (lf 11879637157)) (node (lf 1728595) (lf 134704671424600) (lf 1728595) (lf 1728595)) (node (lf 3293449) (lf 972865487422292000) (lf 3293449) (lf 3293449))) (node (node (lf 385041) (lf 123156845821996) (lf 385041) (lf 385041)) (node (lf 12953460909) (lf 8486529214475047567450) (lf 12953460909) (lf 12953460909)) (node (lf 15034212510) (lf 7305586267904576503816) (lf 15034212510) (lf 15034212510)) (node (lf 3260747) (lf 8781541999571487998020) (lf 3260747) (lf 3260747))) (node (node (lf 117110136348821) (lf 105565330604086) (lf 117110136348821) (lf 117110136348821)) (node (lf 2039993) (lf 1130525561656688652) (lf 2039993) (lf 2039993)) (node (lf 62129454243913) (lf 972852293282758664) (lf 62129454243913) (lf 62129454243913)) (lf 1035926879670681652)) (node (node (lf 253979) (lf 119859250413626) (lf 253979) (lf 253979)) (node (lf 98531217785703672605851654) (lf 1130512368859136032) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056371) (lf 7453277320681902964756) (lf 2056371) (lf 2056371)) (lf 123154631229512))) (node (node (node (lf 10000343173) (lf 8043645193033766928412) (lf 10000343173) (lf 10000343173)) (node (lf 58827831877675) (lf 1080990361923141704) (lf 58827831877675) (lf 58827831877675)) (node (lf 117112149942421) (lf 1130534361507938372) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326229) (lf 891813892429758502) (lf 3326229) (lf 3326229))) (node (node (lf 1187857) (lf 819754093060210740) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 1130484879457419272) (lf 12148170899) (lf 12148170899)) (node (lf 17248821409) (lf 8191075019440519381000) (lf 17248821409) (lf 17248821409)) (lf 126452897726475)) (node (node (lf 12416376969) (lf 7822338321638029361206) (lf 12416376969) (lf 12416376969)) (node (lf 4362477601) (lf 1130512368053829652) (lf 4362477601) (lf 4362477601)) (node (lf 15906676941) (lf 666609717644263436) (lf 15906676941) (lf 15906676941)) (lf 12214951990)) (node (node (lf 12953329823) (lf 9150666026733141884986) (lf 12953329823) (lf 12953329823)) (node (lf 57730333745161) (lf 1103503965503078436) (lf 57730333745161) (lf 57730333745161)) (node (lf 16712130743) (lf 7305631311597431685142) (lf 16712130743) (lf 16712130743)) (lf 14228217940))) (node (node (node (lf 1368199) (lf 125354795368476) (lf 1368199) (lf 1368199)) (node (lf 130304007577741) (lf 119860995244116) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101272277) (lf 138003608305758) (lf 15101272277) (lf 15101272277)) (node (lf 3195173) (lf 111063023042602) (lf 3195173) (lf 3195173))) (node (node (lf 1543675923) (lf 1026919677798449204) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 1103489669972656136) (lf 1499191) (lf 1499191)) (node (lf 55531914428452) (lf 8781397851398063046664) (lf 55531914428452) (lf 55531914428452)) (lf 1035913685531148316)) (node (node (lf 972878684649324680) (lf 9150593966940080570422) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 14161584323) (lf 1103490770423824406) (lf 14161584323) (lf 14161584323)) (node (lf 131957436235950) (lf 828753600296828940) (lf 131957436235950) (lf 131957436235950)) (lf 1008908580441292858)) (node (node (lf 11208532131) (lf 119859653066816) (lf 11208532131) (lf 11208532131)) (node (lf 119860459298954) (lf 1103512761730449446) (lf 119860459298954) (lf 119860459298954)) (node (lf 2056429) (lf 87963749056538) (lf 2056429) (lf 2056429)) (lf 16644104312)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353654567012) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724199971) (lf 13690830920) (lf 30239724199971) (lf 30239724199971)) (node (lf 6375989323) (lf 1103500667773452336) (lf 6375989323) (lf 6375989323)) (node (lf 3187075) (lf 828753601639006240) (lf 3187075) (lf 3187075))) (node (node (lf 80999653353768227677749252) (lf 8043618180232095678508) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 126458870415456) (lf 16040452263) (lf 16040452263)) (node (lf 14832804045) (lf 6124985639985762959368) (lf 14832804045) (lf 14832804045)) (node (lf 3195205) (lf 108864000032838) (lf 3195205) (lf 3195205))) (node (node (lf 12147925139) (lf 9150666023434607001652) (lf 12147925139) (lf 12147925139)) (node (lf 136902151184567) (lf 1130491476795719692) (lf 136902151184567) (lf 136902151184567)) (node (lf 131407143297191) (lf 8191237149027105013768) (lf 131407143297191) (lf 131407143297191)) (lf 819754097288069172)) (node (node (lf 121506840682637) (lf 1035930175722291258) (lf 121506840682637) (lf 121506840682637)) (node (lf 117111747289221) (lf 138003608223770) (lf 117111747289221) (lf 117111747289221)) (node (lf 64877763379250) (lf 101165002080276) (lf 64877763379250) (lf 64877763379250)) (lf 1035933476740448320))) (node (node (node (lf 1089541) (lf 819740898920677404) (lf 1089541) (lf 1089541)) (node (lf 11879637129) (lf 16107044936) (lf 11879637129) (lf 11879637129)) (node (lf 14295916739) (lf 134706147819630) (lf 14295916739) (lf 14295916739)) (node (lf 3244301) (lf 1071946878649974820) (lf 3244301) (lf 3244301))) (node (node (lf 647215) (lf 8486511174787770613804) (lf 647215) (lf 647215)) (node (lf 12953460881) (lf 1035953265735155812) (lf 12953460881) (lf 12953460881)) (node (lf 6510329944) (lf 675614717875765256) (lf 6510329944) (lf 6510329944)) (node (lf 3277145) (lf 909835983359918150) (lf 3277145) (lf 3277145))) (node (node (lf 10256632915856606773254) (lf 864791191127326774) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 32438948806682) (lf 1130485979774369812) (lf 32438948806682) (lf 32438948806682)) (node (lf 66527500738633) (lf 666609712409772044) (lf 66527500738633) (lf 66527500738633)) (lf 1080962875944468532)) (node (node (lf 778271) (lf 136351925076026) (lf 778271) (lf 778271)) (node (lf 126457193447558) (lf 134700912672800) (lf 126457193447558) (lf 126457193447558)) (node (lf 9224480056518695862450) (lf 7305793440084505690132) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 131950724382792))) (node (node (node (lf 11074117765) (lf 1008892084880998428) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267570048622602) (lf 1117024657037197384) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 9003002018649834406084) (lf 1130525565549002822) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3277079) (lf 101166210678822) (lf 3277079) (lf 3277079))) (node (node (lf 2214731785) (lf 8855256909476329340980) (lf 2214731785) (lf 2214731785)) (node (lf 6863008549520194945170) (lf 1103469878763061256) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7181475939) (lf 7231862342004387381256) (lf 7181475939) (lf 7181475939)) (lf 837755301926486044)) (node (node (lf 12416458901) (lf 8265096208204882935862) (lf 12416458901) (lf 12416458901)) (node (lf 141300197695649) (lf 134700107366420) (lf 141300197695649) (lf 141300197695649)) (node (lf 62129856929895) (lf 76968632729612) (lf 62129856929895) (lf 62129856929895)) (lf 100064887128118)) (node (node (lf 15100813469) (lf 1026926274868215872) (lf 15100813469) (lf 15100813469)) (node (lf 58829174317131) (lf 137999849701414) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528373178456) (lf 747680008495218710) (lf 66528373178456) (lf 66528373178456)) (lf 116557561544788))) (node (node (node (lf 9740205138888510980100) (lf 8486511165991677591580) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129754184654988) (lf 131955623329876) (lf 129754184654988) (lf 129754184654988)) (node (lf 1794139) (lf 5460866824533992112136) (lf 1794139) (lf 1794139)) (node (lf 3260711) (lf 1071965570347876394) (lf 3260711) (lf 3260711))) (node (node (lf 1812127763) (lf 9150503893848021368884) (lf 1812127763) (lf 1812127763)) (node (lf 531454995955236886) (lf 1103492968507588616) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 1099008066820260004) (lf 909801896485928968) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 810742500255236140)) (node (node (lf 50031738724379) (lf 1035927976967716918) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235342531) (lf 1130525562327777302) (lf 15235342531) (lf 15235342531)) (node (lf 1974385) (lf 909804095509184524) (lf 1974385) (lf 1974385)) (lf 102263641948218)) (node (node (lf 1351717) (lf 12885770304) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 16845832234) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105565) (lf 972865486348091418) (lf 2105565) (lf 2105565)) (lf 1026940570868416602)))) (node (node (node (node (lf 1335429) (lf 1117018061242564708) (lf 1335429) (lf 1335429)) (node (lf 10847144912193109417990) (lf 14227767368) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7449862223) (lf 134701986414640) (lf 7449862223) (lf 7449862223)) (node (lf 3260675) (lf 792721502327144480) (lf 3260675) (lf 3260675))) (node (node (lf 95118293049477) (lf 864785693569187884) (lf 95118293049477) (lf 95118293049477)) (node (lf 62126769446957) (lf 126459138850916) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332690034767) (lf 7969660047360073564168) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162439) (lf 118759604682840) (lf 3162439) (lf 3162439))) (node (node (lf 117110136283283) (lf 102266795671606) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526453) (lf 1130500272888872972) (lf 12953526453) (lf 12953526453)) (node (lf 1071983720075411622) (lf 7969885227341442498568) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 98965106786356)) (node (node (lf 120956816359564) (lf 8043699252721969889338) (lf 120956816359564) (lf 120956816359564)) (node (lf 954875284410613892) (lf 1130493677161185312) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2007251) (lf 828750302298767380) (lf 2007251) (lf 2007251)) (lf 1116998270033264704))) (node (node (node (lf 4630585349) (lf 819740901202378780) (lf 4630585349) (lf 4630585349)) (node (lf 12416491657) (lf 1026943867054456904) (lf 12416491657) (lf 12416491657)) (node (lf 1744981) (lf 1103492972534120516) (lf 1744981) (lf 1744981)) (node (lf 3244303) (lf 7969885242734605287460) (lf 3244303) (lf 3244303))) (node (node (lf 1302673) (lf 9150611975841031946284) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 1117018059967381604) (lf 1466419) (lf 1466419)) (node (lf 15101321433) (lf 891787497707880456) (lf 15101321433) (lf 15101321433)) (node (lf 3211631) (lf 999907975907491910) (lf 3211631) (lf 3211631))) (node (node (lf 12282224791) (lf 12214403126) (lf 12282224791) (lf 12282224791)) (node (lf 4362559535) (lf 1130493676355878932) (lf 4362559535) (lf 4362559535)) (node (lf 58830516477995) (lf 666609713483513868) (lf 58830516477995) (lf 58830516477995)) (lf 837769595577647158)) (node (node (lf 122056529404054) (lf 8412724206189379584058) (lf 122056529404054) (lf 122056529404054)) (node (lf 57729259987013) (lf 137999715483684) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007221) (lf 8191246162823429537812) (lf 2007221) (lf 2007221)) (lf 1008918476045942860))) (node (node (node (lf 13221798021) (lf 1080949679992668188) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 123158993305676) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002018649834291348) (lf 1130534361642156102) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195163) (lf 7969885243834116915238) (lf 3195163) (lf 3195163))) (node (node (lf 10805715085) (lf 864790089333997620) (lf 10805715085) (lf 10805715085)) (node (lf 3557179412) (lf 1103473177297993736) (lf 3557179412) (lf 3557179412)) (node (lf 15369789603) (lf 747672307753074696) (lf 15369789603) (lf 15369789603)) (lf 10470088732)) (node (node (lf 14564139157) (lf 123157516910646) (lf 14564139157) (lf 14564139157)) (node (lf 140750441808032) (lf 1130491477466808342) (lf 140750441808032) (lf 140750441808032)) (node (lf 7584211047) (lf 1071933684510310412) (lf 7584211047) (lf 7584211047)) (lf 864793392365174842)) (node (node (lf 15101075617) (lf 7822338327135587500096) (lf 15101075617) (lf 15101075617)) (node (lf 58829979639883) (lf 1103489671985922086) (lf 58829979639883) (lf 58829979639883)) (node (lf 1153058410315284696) (lf 7305793441184017317910) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 14630469643))) (node (node (node (lf 1187977) (lf 9150620974244193681436) (lf 1187977) (lf 1187977)) (node (lf 3288719403) (lf 8486529211176512684116) (lf 3288719403) (lf 3288719403)) (node (lf 50033282596890) (lf 6051162634893771505672) (lf 50033282596890) (lf 50033282596890)) (node (lf 3195179) (lf 101166881767472) (lf 3195179) (lf 3195179))) (node (node (lf 12013707411) (lf 119858847760436) (lf 12013707411) (lf 12013707411)) (node (lf 828762948696850582) (lf 1103503963624030216) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 57731273482279) (lf 7453277314084833198088) (lf 57731273482279) (lf 57731273482279)) (lf 94567328710700)) (node (node (lf 85232590831888008332066826) (lf 7822284280641524072506) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 134700912082970) (lf 1613893) (lf 1613893)) (node (lf 7584202800) (lf 891813890684928012) (lf 7584202800) (lf 7584202800)) (lf 1116994970222805003)) (node (node (lf 12148056227) (lf 9150566950839874437184) (lf 12148056227) (lf 12148056227)) (node (lf 5167939596) (lf 138001997414442) (lf 5167939596) (lf 5167939596)) (node (lf 1153058959936815324) (lf 130849266024474) (lf 1153058959936815324) (lf 1153058959936815324)) (lf 1080983766665396314))))) (node (node (node (node (node (lf 548869) (lf 123154631311456) (lf 548869) (lf 548869)) (node (lf 12148056197) (lf 1035933474525855808) (lf 12148056197) (lf 12148056197)) (node (lf 15906480325) (lf 138004682096682) (lf 15906480325) (lf 15906480325)) (node (lf 17249018097) (lf 891820483057057818) (lf 17249018097) (lf 17249018097))) (node (node (lf 614411) (lf 7084369473998944649260) (lf 614411) (lf 614411)) (node (lf 385067) (lf 1117009263874359380) (lf 385067) (lf 385067)) (node (lf 15101305051) (lf 7305541231908302716936) (lf 15101305051) (lf 15101305051)) (node (lf 3244337) (lf 8781623053369664536624) (lf 3244337) (lf 3244337))) (node (node (lf 1220629) (lf 131953475846196) (lf 1220629) (lf 1220629)) (node (lf 1107986125593821334) (lf 1130534357481406472) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 56631493189671) (lf 972878683709308936) (lf 56631493189671) (lf 56631493189671)) (lf 1026915282369413164)) (node (node (lf 18143888236557) (lf 864793390150582330) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042054213) (lf 138000520839194) (lf 55531042054213) (lf 55531042054213)) (node (lf 17248952497) (lf 7969885229540465754124) (lf 17248952497) (lf 17248952497)) (lf 954868683447631936))) (node (node (node (lf 1204363) (lf 131950724382826) (lf 1204363) (lf 1204363)) (node (lf 15503581351) (lf 1080980466318344264) (lf 15503581351) (lf 15503581351)) (node (lf 15034056848) (lf 138001998348358) (lf 15034056848) (lf 15034056848)) (node (lf 3211529) (lf 882793494874718240) (lf 3211529) (lf 3211529))) (node (node (lf 7527046286980976582794) (lf 1035922479140896812) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702701) (lf 16107044970) (lf 11879702701) (lf 11879702701)) (node (lf 15034212570) (lf 6124994647185017716744) (lf 15034212570) (lf 15034212570)) (node (lf 3342663) (lf 7453376426261984362564) (lf 3342663) (lf 3342663))) (node (node (lf 14295670933) (lf 9150422830154240180278) (lf 14295670933) (lf 14295670933)) (node (lf 1581241) (lf 1130512367516958732) (lf 1581241) (lf 1581241)) (node (lf 66527500755045) (lf 8191264170624869285896) (lf 66527500755045) (lf 66527500755045)) (lf 1008905281906409524)) (node (node (lf 270367) (lf 8412670162993851039802) (lf 270367) (lf 270367)) (node (lf 1630279) (lf 1103489671583268896) (lf 1630279) (lf 1630279)) (node (lf 2023603) (lf 792714901499232276) (lf 2023603) (lf 2023603)) (lf 1105992))) (node (node (node (lf 4630683653) (lf 9150422815860589019164) (lf 4630683653) (lf 4630683653)) (node (lf 101166882275464) (lf 1080989262411497544) (lf 101166882275464) (lf 101166882275464)) (node (lf 46734747664404) (lf 134703328591940) (lf 46734747664404) (lf 46734747664404)) (node (lf 3195157) (lf 1071947978161602598) (lf 3195157) (lf 3195157))) (node (node (lf 1433735) (lf 1116987273641803820) (lf 1433735) (lf 1433735)) (node (lf 12282405043) (lf 1103458883646619656) (lf 12282405043) (lf 12282405043)) (node (lf 15101304993) (lf 6493974564656153624584) (lf 15101304993) (lf 15101304993)) (lf 112159246352395)) (node (node (lf 14563860629) (lf 100062672257078) (lf 14563860629) (lf 14563860629)) (node (lf 483383) (lf 134702523645972) (lf 483383) (lf 483383)) (node (lf 16175177957) (lf 7453151215494289850380) (lf 16175177957) (lf 16175177957)) (lf 954863185621057590)) (node (node (lf 10625756967207516225552) (lf 9150620990736868098106) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 57730333745221) (lf 1130512369127571492) (lf 57730333745221) (lf 57730333745221)) (node (lf 974903) (lf 1071938082557460500) (lf 974903) (lf 974903)) (lf 1117004867103031372))) (node (node (node (lf 581639) (lf 8855392004271011168284) (lf 581639) (lf 581639)) (node (lf 24741830492172) (lf 9150611993433217990732) (lf 24741830492172) (lf 24741830492172)) (node (lf 66526963769417) (lf 134704670769240) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211553) (lf 909823886718533674) (lf 3211553) (lf 3211553))) (node (node (lf 1319057) (lf 954862082686779444) (lf 1319057) (lf 1319057)) (node (lf 9002839869819446395028) (lf 1130500272620437512) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 57731139018789) (lf 7453232278088559411208) (lf 57731139018789) (lf 57731139018789)) (lf 1026906486007955484)) (node (node (lf 828750302433935496) (lf 8486484158687564480566) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 5033746499) (lf 134702523662358) (lf 5033746499) (lf 5033746499)) (node (lf 132507192058031) (lf 7453205258689818394636) (lf 132507192058031) (lf 132507192058031)) (lf 12483387450)) (node (node (lf 2886000675) (lf 8412670166292385923136) (lf 2886000675) (lf 2886000675)) (node (lf 120410282221763) (lf 1130525563401519142) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056411) (lf 972859989864153110) (lf 2056411) (lf 2056411)) (lf 15436144742)))) (node (node (node (node (lf 286739) (lf 1035953267681312868) (lf 286739) (lf 286739)) (node (lf 125905692565637) (lf 1116998268758081600) (lf 125905692565637) (lf 125905692565637)) (node (lf 130305886822541) (lf 1103490772168654896) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248952513) (lf 1071978764487606298) (lf 17248952513) (lf 17248952513))) (node (node (lf 24740957921293) (lf 819749697295401004) (lf 24740957921293) (lf 24740957921293)) (node (lf 909359) (lf 131956025983066) (lf 909359) (lf 909359)) (node (lf 15101305045) (lf 630578721601978376) (lf 15101305045) (lf 15101305045)) (node (lf 3244351) (lf 909835988728627270) (lf 3244351) (lf 3244351))) (node (node (lf 10182981059645083369476) (lf 8486529193584326639668) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 136901614297269) (lf 134699569856524) (lf 136901614297269) (lf 136901614297269)) (node (lf 127008828350631) (lf 7305793433487435923464) (lf 127008828350631) (lf 127008828350631)) (lf 1080958477897957420)) (node (node (lf 17594132365324) (lf 12482838586) (lf 17594132365324) (lf 17594132365324)) (node (lf 125907840311491) (lf 134703462531098) (lf 125907840311491) (lf 125907840311491)) (node (lf 811091) (lf 972854492306014220) (lf 811091) (lf 811091)) (lf 981890281211904064))) (node (node (node (lf 1597587) (lf 774704902646890524) (lf 1597587) (lf 1597587)) (node (lf 12416508069) (lf 15301640264) (lf 12416508069) (lf 12416508069)) (node (lf 6107603027) (lf 138003608961118) (lf 6107603027) (lf 6107603027)) (node (lf 3326217) (lf 828753601907441700) (lf 3326217) (lf 3326217))) (node (node (lf 647185) (lf 125355869110316) (lf 647185) (lf 647185)) (node (lf 11879686289) (lf 1026940568922259546) (lf 11879686289) (lf 11879686289)) (node (lf 14967062686) (lf 7453160220494521352200) (lf 14967062686) (lf 14967062686)) (node (lf 3293515) (lf 8191327254005001420868) (lf 3293515) (lf 3293515))) (node (node (lf 117110136283269) (lf 8043645207327418089526) (lf 117110136283269) (lf 117110136283269)) (node (lf 1531963) (lf 134699570495500) (lf 1531963) (lf 1531963)) (node (lf 66527500755017) (lf 999873891047030792) (lf 66527500755017) (lf 66527500755017)) (lf 98963160465419)) (node (node (lf 6375596059) (lf 123157785346106) (lf 6375596059) (lf 6375596059)) (node (lf 12027736546106405347334) (lf 1130514567882424352) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1859795) (lf 792714905257377812) (lf 1859795) (lf 1859795)) (lf 125353654517832))) (node (node (node (lf 11074084997) (lf 9150449837458353291292) (lf 11074084997) (lf 11074084997)) (node (lf 58827831894059) (lf 1117019159478976584) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510599237829) (lf 1130514570432561222) (lf 121510599237829) (lf 121510599237829)) (node (lf 3162391) (lf 909828290939273254) (lf 3162391) (lf 3162391))) (node (node (lf 1140957193) (lf 100067638165556) (lf 1140957193) (lf 1140957193)) (node (lf 12550856883) (lf 1103464381204840456) (lf 12550856883) (lf 12550856883)) (node (lf 9445746397716005191840) (lf 720650714149552136) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 774704907143184412)) (node (node (lf 14563860617) (lf 112162400469046) (lf 14563860617) (lf 14563860617)) (node (lf 4362469408) (lf 1130514567077117972) (lf 4362469408) (lf 4362469408)) (node (lf 15906676909) (lf 8781316788803793485836) (lf 15906676909) (lf 15906676909)) (lf 981884783653765174)) (node (node (lf 15100813471) (lf 954868679756546112) (lf 15100813471) (lf 15100813471)) (node (lf 468422744657674248) (lf 1130525563267301412) (lf 468422744657674248) (lf 468422744657674248)) (node (lf 16577781943) (lf 720658410730946582) (lf 16577781943) (lf 16577781943)) (lf 981901276328181844))) (node (node (node (lf 1630343) (lf 131951865233436) (lf 1630343) (lf 1630343)) (node (lf 130303739076749) (lf 123159530176596) (lf 130303739076749) (lf 130303739076749)) (node (lf 16711885013) (lf 1130534363252768862) (lf 16711885013) (lf 16711885013)) (node (lf 3162407) (lf 118759604551722) (lf 3162407) (lf 3162407))) (node (node (lf 1812111379) (lf 1035926877187407924) (lf 1812111379) (lf 1812111379)) (node (lf 3691405351) (lf 1130511267736879112) (lf 3691405351) (lf 3691405351)) (node (lf 57181383196708) (lf 792708304429465608) (lf 57181383196708) (lf 57181383196708)) (lf 85771235967004)) (node (node (lf 972878685320429704) (lf 8486529194683838267446) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 15235326147) (lf 1130512368188047382) (lf 15235326147) (lf 15235326147)) (node (lf 16108085422) (lf 7305658327697637818380) (lf 16108085422) (lf 16108085422)) (lf 1026922978950807610)) (node (node (lf 12013838499) (lf 123158187999296) (lf 12013838499) (lf 12013838499)) (node (lf 981896882577490058) (lf 1130534359494672422) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056413) (lf 101165807435802) (lf 2056413) (lf 2056413)) (lf 16643981323)))) (node (node (node (node (lf 1106053) (lf 1080989262411497483) (lf 1106053) (lf 1106053)) (node (lf 10846928735012479320070) (lf 1026932871938015304) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449731147) (lf 1130522265537675312) (lf 7449731147) (lf 7449731147)) (node (lf 3195139) (lf 7305658338692754096160) (lf 3195139) (lf 3195139))) (node (node (lf 81000833945388945089052676) (lf 837764095804915756) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130853696299174) (lf 15033253984) (lf 130853696299174) (lf 130853696299174)) (node (lf 14832803997) (lf 7231790284410349322248) (lf 14832803997) (lf 14832803997)) (node (lf 3227973) (lf 1071965575314260038) (lf 3227973) (lf 3227973))) (node (node (lf 14295408787) (lf 7084387493895012302902) (lf 14295408787) (lf 14295408787)) (node (lf 1515703) (lf 1130493675819008012) (lf 1515703) (lf 1515703)) (node (lf 135805189808295) (lf 882780300735184904) (lf 135805189808295) (lf 135805189808295)) (lf 819754097556504628)) (node (node (lf 87971467526284) (lf 1080966172667084858) (lf 87971467526284) (lf 87971467526284)) (node (lf 125907840311429) (lf 16442523674) (lf 125907840311429) (lf 125907840311429)) (node (lf 2023669) (lf 909808493555564564) (lf 2023669) (lf 2023669)) (lf 105562445267008))) (node (node (node (lf 872488965) (lf 100066027552796) (lf 872488965) (lf 872488965)) (node (lf 12416508041) (lf 16643981384) (lf 12416508041) (lf 12416508041)) (node (lf 14295916691) (lf 138004682702958) (lf 14295916691) (lf 14295916691)) (node (lf 3260685) (lf 7969786163542802956324) (lf 3260685) (lf 3260685))) (node (node (lf 81605370723245044590002182) (lf 9150593961442522431532) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174817457) (lf 8855473108646722584676) (lf 16174817457) (lf 16174817457)) (node (lf 6510329888) (lf 720650709317664776) (lf 6510329888) (lf 6510329888)) (node (lf 3211615) (lf 8781560015069509140550) (lf 3211615) (lf 3211615))) (node (node (lf 1252017190627065862) (lf 9150449851752004452406) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 2048187) (lf 137998641610772) (lf 2048187) (lf 2048187)) (node (lf 66528037642313) (lf 5903624713299868942348) (lf 66528037642313) (lf 66528037642313)) (lf 1116991672695062580)) (node (node (lf 10805829783) (lf 8486484160886587736122) (lf 10805829783) (lf 10805829783)) (node (lf 15436669062) (lf 137999447556128) (lf 15436669062) (lf 15436669062)) (node (lf 2040053) (lf 7969876226739257507860) (lf 2040053) (lf 2040053)) (lf 136348770959432))) (node (node (node (lf 13221601413) (lf 1026906483658915868) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 116561923440716) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9003002018649834406036) (lf 134703462809670) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293463) (lf 1071957877524906022) (lf 3293463) (lf 3293463))) (node (node (lf 3288473609) (lf 7084387492795500675124) (lf 3288473609) (lf 3288473609)) (node (lf 1482805) (lf 1130491476527284232) (lf 1482805) (lf 1482805)) (node (lf 7181492323) (lf 7305649318299359805448) (lf 7181492323) (lf 7181492323)) (lf 864776899690758172)) (node (node (lf 14563942549) (lf 8412670160794827784246) (lf 14563942549) (lf 14563942549)) (node (lf 106115221553312) (lf 137998642249748) (lf 106115221553312) (lf 106115221553312)) (node (lf 7584211051) (lf 101164465209356) (lf 7584211051) (lf 7584211051)) (lf 1080963975456096310)) (node (node (lf 106113677893777) (lf 1035933474257174592) (lf 106113677893777) (lf 106113677893777)) (node (lf 50032947060803) (lf 1130500274633703462) (lf 50032947060803) (lf 50032947060803)) (node (lf 8121139304) (lf 792716001010860054) (lf 8121139304) (lf 8121139304)) (lf 1080980468130512980))) (node (node (node (lf 9740205138888510980100) (lf 8486529180390187106332) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129753983254668) (lf 136353669906516) (lf 129753983254668) (lf 129753983254668)) (node (lf 52232909905947) (lf 5534653800828964536328) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309863) (lf 882806693846089776) (lf 3309863) (lf 3309863))) (node (node (lf 3422773267) (lf 116560312827956) (lf 3422773267) (lf 3422773267)) (node (lf 101717107957911) (lf 1130514566271811592) (lf 101717107957911) (lf 101717107957911)) (node (lf 1099004218327990436) (lf 999873890375516168) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 837764092583575559)) (node (node (lf 50031738740763) (lf 8855473083357955145782) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161633475) (lf 134700241584150) (lf 14161633475) (lf 14161633475)) (node (lf 62129856913457) (lf 972854491231895564) (lf 62129856913457) (lf 62129856913457)) (lf 102261695397899)) (node (node (lf 29140078338083) (lf 131954281152576) (lf 29140078338083) (lf 29140078338083)) (node (lf 5167988804) (lf 134703328297002) (lf 5167988804) (lf 5167988804)) (node (lf 2007277) (lf 87967909806106) (lf 2007277) (lf 2007277)) (lf 1026940571136852058)))) (node (node (node (node (lf 1597573) (lf 126453166194790) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 1008922871206674504) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16175079629) (lf 138000521297968) (lf 16175079629) (lf 16175079629)) (node (lf 3293443) (lf 891813892027105312) (lf 3293443) (lf 3293443))) (node (node (lf 112711552966797) (lf 9150449846254446313516) (lf 112711552966797) (lf 112711552966797)) (node (lf 11215908654132681342992) (lf 131956697071716) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510338139) (lf 8191020976244990836744) (lf 6510338139) (lf 6510338139)) (node (lf 3211591) (lf 1071975470918910040) (lf 3211591) (lf 3211591))) (node (node (lf 12147990677) (lf 8043618185729653817398) (lf 12147990677) (lf 12147990677)) (node (lf 12953526453) (lf 134702523580428) (lf 12953526453) (lf 12953526453)) (node (lf 1108012517094375590) (lf 8191246156226359771144) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 98965375221812)) (node (node (lf 990879889489035404) (lf 918836585679126586) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1026932878448541828) (lf 1130494776672829472) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2007219) (lf 7453205263087864905748) (lf 2007219) (lf 2007219)) (lf 112159514787912))) (node (node (node (lf 1409392645) (lf 837755297430192156) (lf 1409392645) (lf 1409392645)) (node (lf 12416589961) (lf 1035951066443415624) (lf 12416589961) (lf 12416589961)) (node (lf 48933972369429) (lf 1130514570298343492) (lf 48933972369429) (lf 48933972369429)) (node (lf 3260687) (lf 891802893152731172) (lf 3260687) (lf 3260687))) (node (node (lf 1433745) (lf 1035922479409578028) (lf 1433745) (lf 1433745)) (node (lf 3691421747) (lf 9150666049822886068324) (lf 3691421747) (lf 3691421747)) (node (lf 17248821471) (lf 909801896485797896) (lf 17248821471) (lf 17248821471)) (node (lf 3285391) (lf 1071965570348154950) (lf 3285391) (lf 3285391))) (node (node (lf 100615985488019) (lf 981884780365283382) (lf 100615985488019) (lf 100615985488019)) (node (lf 532539) (lf 1130494775867523092) (lf 532539) (lf 532539)) (node (lf 60480320979018) (lf 6493920523659648335884) (lf 60480320979018) (lf 60480320979018)) (lf 864791193341919286)) (node (node (lf 1318945) (lf 1026922976736215098) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 1130500274499485732) (lf 40136939708425) (lf 40136939708425)) (node (lf 991351) (lf 891794097059708948) (lf 991351) (lf 991351)) (lf 1026932871938015243))) (node (node (node (lf 1105927) (lf 1116978477548503068) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 125358016593996) (lf 24741897609229) (lf 24741897609229)) (node (lf 1777753) (lf 1130525565817438282) (lf 1777753) (lf 1777753)) (node (lf 3244315) (lf 891803992664358950) (lf 3244315) (lf 3244315))) (node (node (lf 11879456909) (lf 105565196386356) (lf 11879456909) (lf 11879456909)) (node (lf 3557064724) (lf 1130494775062216712) (lf 3557064724) (lf 3557064724)) (node (lf 15504007363) (lf 6494001586253917896712) (lf 15504007363) (lf 15504007363)) (lf 10469212171)) (node (node (lf 12416458889) (lf 125356540198966) (lf 12416458889) (lf 12416458889)) (node (lf 1153027619828400288) (lf 1130493676490096662) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7584211023) (lf 720652909012058124) (lf 7584211023) (lf 7584211023)) (lf 102263641669690)) (node (node (lf 8265006124671624773776) (lf 112163071557696) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 58829979607107) (lf 1130511269750145062) (lf 58829979607107) (lf 58829979607107)) (node (lf 1153058410315284664) (lf 882787997316579350) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 14630871130))) (node (node (node (lf 1138699) (lf 1116978477548781596) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 9150611997831264501844) (lf 3288719399) (lf 3288719399)) (node (lf 9224371956933029675210) (lf 6124949611188743929864) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244331) (lf 1071957878195994672) (lf 3244331) (lf 3244331))) (node (node (lf 14161191059) (lf 123157382692916) (lf 14161191059) (lf 14161191059)) (node (lf 1107986675685277862) (lf 1130525561388253192) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 61029942616135) (lf 7969786148149640167432) (lf 61029942616135) (lf 61029942616135)) (lf 954857688331354156)) (node (node (lf 85232590957989897477251082) (lf 105565599039546) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 42336097181763) (lf 137999446966298) (lf 42336097181763) (lf 42336097181763)) (node (lf 7584153648) (lf 972878683977744396) (lf 7584153648) (lf 7584153648)) (lf 1116994971498381370)) (node (node (lf 15369281699) (lf 8412724209487914467392) (lf 15369281699) (lf 15369281699)) (node (lf 13758980293) (lf 138002265882666) (lf 13758980293) (lf 13758980293)) (node (lf 974959) (lf 972874282441244698) (lf 974959) (lf 974959)) (lf 1117012563415990362))))))
set_option maxRecDepth 524288 in
private def p26211 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ae43314f879f0e02da7e8c63b016d3f2e1998bf09f8f3eb40e14f13868e25da778c33302f53bae7d58634970303d409a4a0786660942501c08504a1272e03080d5034a070c09a8f5b0cd124d604480df04d63e4246dc681002a187e35c861e91a702dc7898074918b160c2b748bf8c8202da44ec2c105b91dde1a585e9126a1dda33dc67b1dd60a7a2b5c5e911890a5e11288ba842715ac14b889d04262e0a44ec5eb0bd222fc4698897067e2274188835891a717b446948bf8bda22fc469c273045e2e22462c935130d22fe2f489cb112d084e2b585eb042625c42f488bf130e0d0c7e58924917f16b42d0893511770c5c17f488f80ca3c6c5c2456b852e234c19f88d3111e0ab449a82a7056216b42d0856b04520bfc46d8b988ad715ac7cf8b9a911f234c2cc85ad0b5216842f6833f068e227444782b70622231417f822d04522e6427a88bf0a4a22ea4e5c347111d24d61a3833f1269236e2d48599047217b427a89cb0466168444e8a0305620a9c506852511b6281a4e5c2ad06520adc46288bb0a62231a469c5e9112e0ac415689c911a6261a46dc56f0a35234e2cc85a90bda17a41a18925171208e418c8b9909ea272c29889be852f0a5c46985990b5a16a42f685e9171208e45c084f5137e07e446d8ef10616261c3bbc34312490a5e5c48b87052e2e0412d8b84852f234c5c38fc7045e08f456980d717062e1c14085e90eee1dcc5c2829703ce3f3e12b867f0cfa1b0436286730d0a3c6c7b9834309f63f3615285750ad13f1e14085e911a61ddc3b98b8504b63f1c5c08ad3045e035c5c18b9903ce095c33f867d0d821b1433986851e363dcc1a184fb0a020a945cd85750ad525c6193835891a72e1412c824b068e0cfc4698b891f8e08bc11c8ad317062e645c3806101ae3c6c12e867716221ae404480550c5a03840528409171a238e1e5803d00ed234e5c08b890b3216a42f684f511c624d44b881f911a5238e188830b11c607e45014fcb862e2e227e4c5270bad3f1e11f823d170e096c5c048d386220c744694f4981ba3d227e2c4090149191e32386c50c4d3f0e5c2853b17253b467688ad29f8316a42d08fbf8a3e15ca7dec27d04fe2f527ddc06315c630145fe83c500f53e9620c84151f493c3e06d8f84967302f40608f0e966f2ce459b8b0b030a2c4259bc18b030e2cda59ccb3916fe062458a4fb981b22c527d7c2c105b53e6e7d78f9b16353ede7d0803700e53ed62f38bff1de62ff27d9c0651e3608742848bfc9f631b043394faf84c209745de4fad8cd23eae36086289f5306140e14f9980ca3e627d3c5e7082e106c7d2cbe51de62f8a7d1c0631ead3e862f3808b1de60fb42008b269f3f281c2ae8a089f3b19f47ae82a09f37096c58b4f99807201ca7cbcbe50a12313a319c6c50c653c5e78b82a09f2b179c06c8ecd173d3e4e0708f9180aa02827c7cf811f093e36362867c9eb33d643394f8b80ca3dca7c4c1a3030e02dc04b8f878c721b0c3184f858112012c0504f838bd2155c4e14f818bde05240a281989eff17bc025804d0339188620b841b189d185633786770c2a188431286a51e9d186e30d8f7d8c7a02da7bdc0b70c7218f430a861b0c4a1a847a7cf4f00ed3de605b83ad0c7a3dde36086a09eeb19dc35c86a49ee7079c10c4f258112179c7924f7181ea3d567aa86749edf0d9c1d84f6d8bce105c20d8f6b98263bcc6084f699d9a2e8a7b3c5e7095d3d9607380ca9ec73bcc62a4f6197223bcc5c94f5f80e6000c09a4f539ea602da7aec6c50d093d5e7ab80b69eb71b043294a09941a15845044f598d8218f27abc63f1eab07c409a4f538c820a8c7a8c6210d153d3e00383ac9e9b14ec5b84f4b810602145c24f49811206447874f478d86193a59ec08903060614050805316793d16031803b01aa3d0e0398f41816e3c4e78986248cc31afc3304f3f83ca02142048401189a318c024836500293cf6776829e9e7706ac09a4f398d8619ba79bc6c50cb91a76361869c9e6b19940e24f119e22061c0448b329e6702dc31e8f318c36194c09b4f2f8caa1afc33a4f2d826a01cc795c64f0d861892794c6c50c8d3c9e1f983e09e4b10041f64f23895e31ba790c6210ced3c7e33b8f1d816e18843204f1b83ce085a78cc29f1e2f02dc78ac6831e271b0c31c4f11830606140c38b5916663c3e02980a09e1b179c20c84151e1731747798c629e1308247784f078b7e175a782c5a90b42146a781c10702d13c062de82c705c93bfe2db86070bbd17762db86070bb93bf62db831b0bc53bee0f7803283a3074409081989df30c842dd82c9024e0b9277bc5b70bb90cde2f483369d9316a42cd8ec89deb006c017839c9de7022c1b883f09de316f418e82e28bcb18242f24eef85423bb63378eeb8d861a0a19cc5e906713ba635181f18d7e19520f7c1ef03e216d2773c06f07653b960dc84a89dc7182c2f24ee18b96178a76fc49f096d3b7623a8ecd1da13b6e05d80c503bd3b662db85e49daf130421543e981160fa276ac4cd098e17f2769c4bf097617f2768caf708f22bfa767c5bd041213e24d9c5e913653b2e045836b1d950ed6037836907693b360dc84c109553b2e1ff83e89d9312642fe4ec787b6150a762c5c30bb1163621a84370065156e2ec858d05b515662ac855b016d3b0e4e8846713dd257649e846712b9) (q (ReplayFast.packedGroup 6 0x2f5a7f1c0c9118a1a3a7efc68f039606dc1a480611fbe2ecc06a901718360d3480a81e718013f7e7db80c90d1e15cc27d81cb036e06840308fdf16fe03547b08fe19e962e140f386549ec3179c20a84191ec13f7e7db80c90d1e15cc27d856f039606dc0d080610bce020c7ef8fe11fca195420a84191fc53f9606b858317453f860f38ba09fbf020c7db80c90d1e15cc27d856f034201842f385a90b42035428f83a71de63f7c00281e71f6a10547a14fdf8aea195410c84150cde1b0c2c186831fea304a78ac0b7069a3c541524fb785160a1c5ea468f8d1e3c7e147828b17dd1a3e34781cb036e0d2478f8bef177231bc6038b9b010606840308f0d016e18ec362867d0cba02f406085e70666079c12882591e2205ec0bf800308f2318c1f683f31f123e467928b329e3f1a3c1a485e70c062f9c5ca8c0106663c7c20b841b1ec73d8c62f4f1f9802079c5ca80830342030403085e7016e18ec31e86c50d8219f435082570a76317c77983f118aa0d841b5850916f33fb4622488f88f2304a177c2ef0b2915662f385e90ab11dde29d89b88d1f072c0db83490bce17a406a80cf16fe2ecc5dc8b151e4a2e842accbaf066614ec23c89b88397072c2ac8b628cab3c7c10c455983960d245ba8fdf16c215645ad80830342032403082850caa2dec2b9856f09f6086433b86b90c8202dc06b858316c919560e583490c062dd21a4c1cb03762d840dc8b5d0b5a168418380c906920d343bb8b3f16ca3f842ac8b5b01060a2c06a81a100c2195433b86b90c8218b405b83dd08363edc5b84655851608642808b788693072c0dd8b610ab22d6c041828b03722d7406a81a1019201842f38349043213ec2b98b7b0a122dbc7798b71082e02dc31d86c50cfa2d8c199853b04ad15660f38b62869301840e581bb16b62d840dc8b5d01aa0d24041828b0b5a168418381a1019217ac33b866f0d721b0c32086830caa3f741ae82a50ad615d42ac856f16f519560dd81cb03722d7406a8b5b01062d8414581a100c219dc35c8641016e19cc360867f01922d8c0f3833304ae158c7f04349851606847f586730d821a3c1a4821b86662d8a0e5c5ad0b4204cc10d81cb1fca0bcc183888f202219541798133203203d4179828b019201847c88333203a087427d8573203f180c603501d83423d527f4c2f31fd1406e2f3841708363f8a80cc5e9037a30bc60d8351201e245a808c21b03963f9417981330b5a1684183888f00c2035c80c90110cab0bcc32a888ea023020c14585e70bd23004199891f2022249280cc06105160bcc06b8eed1f22180c7ea4eed819215cc2b784fb0aea3bb410e488f85160324806888f0cde1b0c3418603173615bc2ba9017170e035c15250178192231280ac27f019215cc2b784fb0aea0864776ceed05493f960e581330b5a16841838fe4a023068406485e72022087433b86b90c8202dc1ee856318be31bc7798fc0a023032427d85610ae631ba807c33318011956179828b034201840dc865517013d7e12c82508cab195435f86751ebd40365ca81b916fd3f96179833f1f2317a448e41cb826616b42d085e917060c1c0e58bd506663cc61a1891c967f0d0c7f241cb83962f52497c5e70bd224bc1a3898083972e0c2f4833312fe032410d8b9f050e2cfc5f7856f0aea06e45f38fa503963cc45eb835117b53cc65c18083034202f4060806101ae3d4c12c825d04b62c647c88bba967f086c5cf81b911af180c5f342e180c2403210dc1a105c2086c06a8fe884370b8410d81a100c22e0c5c086530d821a3c5ea828705e30ccc1a442e1837e04cc0de821b034201841798b83010603d417890111632403c0c18185167e2ce412c8bd5050e0ccc1708935177607941288f310cfd0b865c18bd506662cfc5ed85eb0bda17a41ae827305c20b7446b50139f561a1a807cb8301aa06848075011970603540d08187201f40241998bd4a01303d4041864f02f53ef620480a29f4f018403d464f8bce19743628667038a12c4253421b8686035409981a100c2402410d8b8301062e0432786550d861afc312863f1f4e02dc7de8bbb201b00ec0394fbd81aa01840398037163224d47de8bd69f4f03242f385ad0b5216847d38bef0ae60c1c7f2877707ba2f94779851ea01715cc6105009a012086e03081a120162e0432786c30c4a195435f867501aa068406480611e5a01cc142828d000a086c27d8573180d402e06a81a11e5a0a145c250098bde06fc0cd818301aa04cc0d080611706020c07a8b810caa194c35f86c10c7e197c0bd817d20123c945f25009810606842d685a1060e1ddc19e83dd016d401e7928bfea00b23145f8500380c23d0a800c0c90826105c62a8c6f1fff14542b94ffd98de3fee29d8c5e9ff301844714fa58bce3e927fbc28f180d3fd61a682a49fe73d145de4ff197a608bc61b4fef81920314115857303da2f4a7f6c3bf07593fae78d8b629fd30a2c7964f5f9e362e82796c0611ebe1ae433b8217001e00147964f5f80c218b432b8f5e9fcf10747864f599eb208727f2c5e70bd20cfc48f4fe3975e3bcc5d64fe1918a2dea7efc5e7082a10645b88ef316dd3f761798b649fb703d40d5808506660bcc0bd8b811eb6197a7ecc777130d3f5e32082510d031ae43404fd597360ccc6034fd387e2304a34bc6c10d2d1a9e34986a68cc7) (ReplayFast.packedGroup 6 0x18405b863b0d8a19f42f385e9139606ec4488c5e93970ccc7a581a100c202dc31d86c50cfa179c2f481bd139622445b849cb86663d2c0d08061016e18ec36286ab0cfa197407a817b03063e944e58b15175e3f1629d825501260f8a4e5c07b039606844e54fc3866601ec0e581a118de06e40dd8bb916f6272c80481831f493ef619985e70bd2180c631847913593eee1098fc317350f9629d83e49f4b02f40608fbc9f3f11e47bdc60318c53c662d483a716b616ac1bd801f1e96224c0d08061107e2dac05b863d0d82194c31c86c30cca02f40608c070c522e845db84090146060c786c1eb16f32e140d0806116f12ede5d08b850342018458d81870c0630045bcc1bb16c62e04804833b03852dae1438ff696b7224c41f8f4b0342030403085e707da0ffc79283f316b6301c5fc828f16d602da5adc893107e3d2c0d08061050e02dc5ad8b6b0c0631325b5c6390d8618940308a0c96b73d2c44981a100c20a1c05b86390d8618945ad81b9141a31125adcf4b112606840308287016e18e4361862516b628345d44b5b850e224c7a5806116b606ec5ca8c45176e2cb25adc28711263d2c03081bd16f22dac5868b5b176f00f47c44b7983963d2c44981a100c20a1c05b86390d86189403d89cb16432e34506c03d13f70efc03a49cb866640240c382331641224e41f83a70342106c20c83491736301c6378f25037206ec599833317722dec0c39008907f405c03d41e987e22ffa03dc1cb00f62fc45c380c90bde17a419981e91eda30847ff8c1f18220f1420c84131836304c0dc8f251746066c58e8187107d07a60e5807b17e20a1c5c383331e96068406480610bce17a405b863b0d8a19f40f48c111de6304c7ff8c21112314ec4dc817984ae17fc23d8178910f0a1c1998011002606041ef825683d33d2c03d8bf1050e068403080b70c7a1b0435080c10bce307c1e281e9075a0d841b38fd283d3032427d84ff201501ee0e58f4b0342032406080610bce01ec0f485730ade13ec28a8575050222440db81b9110e02dc31e86c10d42224c4c48f6f18c20ec41b083f093130f1434748939e960a040d08061016e18ec362865d172231545fe8b6f066603d40c08f1708f209747d08c4e910f17b42f385e9110e2e4462a8bfd18b210541998c4f1f423c94765825d04ea30ec1e58892910f17b42f48419082640346008c6d18be0ccc1e28f25165a09d44434891850203240f485ed039615cc28a84fb00f63d2c0d085e916fe2e845db8bad06660f143478413175e3c9413a8b15110f0974449468f80c23dea0f4c1e9050201ec7a581a100c217ac2f488910c4202dc443863d16fe2e841ae86c10666261c350853b0d1d188620b8620910f06e403d81cb050207a44488f4b0342018405b86390d861a0c3018c01185e08bc4438bce9123072c7a581a100c22ee460381b918de3c3405b86390d861a0c7f8888784b60a7a0f4c28100f63d2c0d080c100c2179c0f48b9b17723f540db81b916f631bc07a8f0d016e18ec31e86c50d821974350818108f2318c77983f118ba0d841b5868587560efc62641e980c201ec1408f4b034207a4342853b0c4202dc31e86c10d421a3e31080c100c2179c30185610d1e06e45d78ef307e22eb41b0836b075a0efc5d4468f818201842f38c5f1de60fc462a836106d62de2310c5e72036107431041e99e96084c0f48685974218a60dc81eb8c0630020f4c1a10bce0ccc2ff860303d207ac33e86c50c7602dc80d8621883606e47b1455f9de6317a0f5c5eb0bda17a412a829d0b1227220f4c5e70bd226e420b847b016e18ec362867d04ae05e60f581e90b2901ee1a6807b019215bc2f581bf06ba05e431082811e96068403085e70bda17a42af8b9b180e3f544178981130e09d478c83dd1e4a318a2afcf4b034201842af8f188c430a74064856f039617a431089870ad63f541148f9e8c4303242b781cb0aae301c12d8ff082f317ac0df80c900f615bc1ae85e70bd218841a689fb131228341268c07170a180c0bc8175068e30040dd89cb16c51886064807b0ade0a042f581bf06ba0684030834d1e9617a47a98989141a158c7ea407b8bd617b403d85888693188462e841318c50a8e31c80b680f70a8c342825d04b2072c06485730a2a15d47a581a100c218a403d8c5906922cc42098f2518c118a6342827d0aea18a436086871fe901ee05e80c100c201ec7fc8073078a30ec01a8fc5164d1a160e580c90ae61454347857500e230040dd828116c63fd48098fba854717b40e580c90ae614542ba8f4b0342018444382751e4a0a8c5fe8bff08260a0478b42a38bda072c44382751e4a03242b985150aea3d2c0d0806104fa0a8c1a68b911726104c7a942a384fa17ac2f681cb110e09d479280c90ae614542ba81bf1e96068403085e70bd20d741a683331ea60a8c4c089870d0e1a141ee86c10d8a318462786290cfa0f14128800500ed221e0e580c90ae606fc2f585e906ba0d3444883470452221a417c34d06662242347c1bf039603242f785e70bda1a3c20e841508323d847868fb50ae614546278c591e4a3b2c7d0819b04ea30ec0c3825d079620ba347c5751e96068403082811e290d26602827d1e29072e0d080c900c20d240e581b70d1e15bc2ba8fb71fbe2e0c5cf8be71f4a020c06a80b70c721b0c3418fe31fea))) (q (ReplayFast.packedGroup 6 0x2b47a5836708f231bc29d81e1045a2f3a2d5c6531e4a2c322accc01163611e480343d780f6035c06485e70bd215bc1eb85831f9626b21ebc07b01ae03242b781730372033c1e9c583163a306c792888e8767160c5f8417380f603540678b151e4a2ebc5d08173177214ec2f385e907660ccc1b289b917520f5c204899e876701ec06a80cf162a3c945d781cb174205cc5dc853b01ae2e8c0568f4b0ab20ccc5d981bb16ba03d40f0822d17390786030803b03ca236c12b417380f603540648fe50add01ee0e580c90bce078403d8b911de63ffc7dd407b83c201ec0e58f4b034203240308173076606dc0dc8621168202dc31d86c50cba19f435583d31ffe179c1e98ef311262d345a78b7a87a72dbc5a78bfc876705cc0f081cb1e96068406480610bce17a459c81bb0c4220fc2d583b31de60f4c314865d0d8a18ec05b864f066626e48048563177118a6199817e87a703240e581e10c423d2c0d080610c520f4c05b45ab907e2ce40dd817303c2072c7a581a100c2179c2f48183167a16ac3218ef30c9e03d419989b90302158c32f8bb913f61b040c383d50c322ccc4ce8f3f1fe1190e5d68349030e3e822d5c183167a20fc06481cb03c22ce431081bb02e601ec7a581a1017a01842f380b70c761b1432e867d0d56190c2d58ef3169b2d345a7c0f5066606025a6cb71110e0f922d5c3330b552cf641f80c90396078459c8621037618a45ad4b3983962ce406481e10c412ce641f81cb00f607845a081731e96068403080b70c761b1433e865d1e96068459c817f0666224a59cc1a1017a224c32185e70bd20ccc2d589b91de62cd63018ffa8c872ee4788833304b20604007825084ab190c05b417383c201ec0e58f4b0342032403085e702e606e431089cb168202dc31d86c50cfa20fc12a8ef307c624d458bc60318bd24d619981798a7605e2329cb7508f22dc21f1cc6f08f227ea12ac233184d05ce0f081cb034203242f38b17037605cc31083e30ca60ecc7798fff0666193c80482548c9f2dec20b8b70876706ec0f08f4b03422eb432783b28ca72ff47ff86288c430a1c5fe8fff16d50f8e0b98b17037607840e58f4b0342032403085e7016e18ec362865d0cfa0ecc7798fff07a60f8c0bd800f01ea095c7a68b7a87c72c5c0b9833307a718f436086530c721b0c3328b7917410ece5b78bfd01ea3bc20b9c3e3107e05cc12ac621177105ce0f08629016a05cc0ba818300f63d2c05e80c500c206140c38255082e3e845a78b29189e24d459c8bc904b200ec0f282510cfe1b0430c801506c20eca12ac187016a05cc0ba85e913f63c4459983dd07a60964135899f04aa2f4c79f867f0d821862314cfb5082e301a1f1cb1703762cf45b58b1703762cf40ba818303c201ec7a581a1017a030403085e7016e18ec31e86c50d82197433e86ab0ca62d6c2d58ef30c522ee45d788870a760f8c12a83f3012609640538b148c5305cc0ba8183037601ec7a581a1030a061c1bd8b35161a24d431445ab83062eb40c28187169a2c9c49a8b390b562f1a5adcf4b0342018405b863d0d82194c31c86c30cca01ec5d08b63180e2edc49a8ff2967b060c0f0807b03963d2c0d080c91ffe2eb45b78bfd030e0a1c59389351e8a2f1a58bc1cb00f607845a089cb1e96068403085e706660a1c05b8b3d0c761b1432e867d107e05ec0078257162e31546378ef31ff52c5e0f08b16968303242f388c51fce3154800855e967b060c0f089cb050e0ccc7a581a100c2179c05b863b0d8a19f441f8b1718aa31bc5d98ef3030a061c62f8b53165a14ec59c825904a92c5e23c860313f7179c78549cb9f6a11e4600489383d6301a448c3f307d918a65b18b0d16be2ce42d5c1e51ebd0dee030813683c33d2c44981a100c220fc5b580b70c7a1b0432986390d8619945ad8fbb03c2301c3148ba1176e3c3431c86c30c4a01ec0308183030a24d45a08bbd00a600ec7d289fb17f1078641f8b5b1f763d2c44981a100c22dac05b863b0d8a19f4199837b04a209640f0437b907e072c7a58893034201845b580b70c721b0c312807b000a16ac1e2807683c3078441f8b5b1f760ccc0e5807b06f60f142d5c23318650dee0e58f4b11260684030883f16d602dc31d86c50cba18e4361862500f602f41168077000600dc01d817b173a2cf458b41e1907e2d6c7dd83331e96224c0d0806116d602dc31e86c10d4218ec36286ab0cfa197405e80c1036e06e40f0837b188a2dd46378c5f06ca03d429d817b04aa0f8c0c1825907e6024c0538b2c86f701843018c4d18c60efc1b283aa83c306e40db883f16b63eec1998f4b112606840308b6b016e18ec362865d0c2e078401a805b00ba015c1bd860318c62dec5e9836701ea079400a437b96ea2d4c59680f5031205ea0f0c1b9107e2d6c7dd83331e96224c0d0806116d602dc31d86c50cfa0dec0f082571f7a3ff21bdc1b9107e2d6c7dd833306f63d2c44981a100c22dac05b863b0d8a197406280c1006603ac0c08f9f107e2d6c7dd833303423d2c449806116d602dc31d86c50cba03141bd80c1006603ac0bd81831f4a1aac33e8fc318be2cb41b38fc486f720fc5ad8fbb1e96224c0d0806116d602dc31d86c50cfa19741d385a90b56007c1b0837b1e320ccc7de8fc3112206dc0dc8b7518be03d429d8179030122461998f4b0342) (q (ReplayFast.packedGroup 6 0x31546008c6f1de60ccc3bb8c5e8abf18ec36286ab00f6179c1f2c4af0042020c6378c010c42317c1b383e48a0f03a406541eb856e15ba07ccf59016d03de03d85e701ee12bc2f38b791fce31bc20d84170abe2d3a07bc4fd16f22d6c0d6808300c22de478f80b70042179c2f480f7074e3bcc07c81eb06662cd44dc40f9835a020c03080b70c761b14355867d0cba00842f385e9180e27ec074833303ce221c1f0876b02fe09441f98093030609640538b3281ef00842f385a90b4217a42918b4f01ee14244db833303d503de31d86c50cba06b401080830bce17a46378c07066606044db860101f203dc283859496f30a4c462453d9372060429e860101f203dc2ca4b758d8a1aaa1f6c08b07d907860f0818096bf018405b86390d86189403b80050ca92d6e5f3860317dd2d3e62a860318b92d360a582fe9683190c5f74b3d8b52168413d8fbe9673037c4714b298bce0fc604583f0962315d42ae8b0d8bd23e0c4e24a0d8a762492471c06d11c5272e2f38f689387179c7668ba0912316a42d0889082f319f40bc49b3852a3ffa4cfc5e70bd617a46088ecd175a0d7449ac34d130d05de030817685df06b404182ee82f30ccc143808302f122461498fbe9093022c2f383f106d601ec1e885ef0bd63ed45fc841b077e301c79284a31d9a2c6c0cd829317420d740c38bf1069a2122010c4fd0041223e1798f2c8eeb2ff4350c41317fd1a16140828b17ad13f62f3807b095d0bbe07a82f31f45008601082ef09fa2244310c621010606b43424621819e1882342cc6f0512179c7798c550836022c03080b70c721b0c31886a118363c943428b2c8d43179c779877518de315420d828900c202dc31c86c30c4a18f436086a1111e31bc62a841b00c22f9c2848f4e91230bbc60047758bce3bcc62a83bf1d96311227ec02105de31bc041807b0bd2317c27e80cd01ae033c60d8b2d0112300429d83330eea2244471c2910195236e27f89c2912330040568c6f17ce079c12b867f0d8219cc448850118d9224605680611ee5186e5f38c6f0b5216842f48c550a4614e628489c289fb0bbc62f802105de31bc20b808300c206b414780b70c761b1433e893518010fbe29c859485df008417784fd0c360fba447c07b052205ca30dc1af0106223c148861b111e0a44448488f91b6223c448c6031fce0a1c03080b70c721b0c3188c210116179c7c8868584ba224423b43ef85de00841f7808b0bce0fc41b5836104f63bcc7f381af0106018434280b711b7033c3018f908d0b180c31e86c10d423f9c030868518b905ce04585e702e50fbe01082ef09fa06bc04183330c060fbc0678f9087df2fbc0f382870bce3bcc0458fe700c202dc31c863b0d861b14312867d04a2223c610850304ba0dac599840307dd223e2f3808b00f605ce074817307e1190e2828c728c373c94327450380c231745068c4c89fb008480f4477806e0262177cf9f0043020c03d80610bce0084177847701163bcc1f88c5518020dac622803d077e3c9459680cf094609ec149829518362f9c12e81e704a201dc7d5867e8947022c2f383f1004a072e0e5856e88ef0bbc010808300c2317c23b827b05260a5460d8be71802035c0f381ad0946315427e83dd1f9d13f603080b70caa18e427d86c3076a189462288e318d9128e20986550a0a31b223bc2ef18be0084041856f0b06306c6368c01035a09f406b857309f601841d98c551ffe2f9c0f38f730caa19cc1ee86c10cfe095a1d9c0d708262622177c3b3052a0a4c13d80c308ee11e40d780210106179c1778ef307da3c941ff83f106c213f432784a3083e190c2818c3b07963162281c3c5077e3122251c0610ad213ec28184a317c5140e03084190c36140a327c0d7019e2c72281c0610d4219cc1d683bf1ee62f7a27ec479035e020c03085591f6a2fe406780370832193a177c295052609ec0308bff18262f9406b81e70946159c630883f189e0ed461f803d079601dc31286c30cde3dcc10b850309fa0bba41fc0d7083214144c444a383ce15a427d84a30ca9193e1df88d28c8717a424f8990876711e4010807b0bce15bc2b984fb07660f5c04583f1004a072a1ebc07b0ade160c1eb8643019601b40378fc08c87304c2f685e90c850ece23c81af01063ed42ac83b3180a106406782811311190e0448b2904ea097437c43d798262ffc2f585ed0bd2039c0708baf06ba2ca413a81e984ba20ba0e5c5e70116072c1f641e1800601d2010c021201d05ce01280ca804311e42f3833302e6008401281e8839710840654173866605cc4e5417789f619520b9c33308f205d40bb808300f601842f3841902e6039c5ff855901160fb4067803701960fcc04b827b1f0d05ce20c8479010601842f38bff1742156404583ed01aa00dc1f98f8904f60a04802407b819201ec06b80cf02e62e1c5888f25118a3eea0b9c3d70bd2179c4d683330192072c03d80d703c218a40b981b9112518a62b78fff0b0630421ebc07b019e07847d081730372035c06483d707c62c5c0f081730372032403d80d7019e0f5c1f189cb066614ec4d943d787a615ba0f0c1730372179c2f483d703c2224c19989ac83c30f5c0b981b900f6033c06b86290b5611e40f08c1a8c533e4430186219e4a2cb22d5cb1718c507860e5807b019e05cc0dc8559066606dc2d580f507ae) (ReplayFast.packedGroup 6 0x259c4ba833108f617fc1f741778b5a168418380210bce17a456f8ad11da22d12071c1cb16f23eec1eb814903962de47dd856307ae3edc7b383a71f763d2c1f184fd06663d9c071806b0bce17a420b853b0ee626e43bc847902f2032c5d986c50c7602dc068817716590f8e1998f67074e038c03585e70bd22ee41f1876b01963e040bb8843030e2cca2b1c3d70b4216a429180e300d617a4199856317ca313c6318509161a1dc430dc2ab0195158e2f384af0666158c29d86030c35158e2d085a90a46317463784790bce17a41998603168226da1ebc0210bce17a457b8b07066614ec4dc8f671da1072e0108ae3047e2fd20bbc0e31f020a9c7c240f788f230ba03dc251001e079c0c08be508f22f9a03bc6bf0c9500862b1802100f6179c0bb80770d56072c07b85e71de600845c8802100c22e1c7a58b9b01ae106c05b86390d861894594836b1641072e0368295039503de25780f680ef158c0bb86850bce3bcc010806116520dac5c68b8717222e0c5c2803d077e035c03b86250d8619bc1eb8f728c9f3d9c07b417782ee193a0e1c34d038518a63148b7a8ed3304c5f8853b184105de010876902ee26cc5c841778ac61a14010807b0bce2e4c5c184af00422e140f38087170e035c07b8b951ec205da3b4c5630042179c5c38b930502021c3b482950ae613ec5cc83b3034e03dc7668b7e8ed3158c0108b8700f6179c25780211706021c14080f7172a20fc5cc46ab850e0a045f8456380f6179c2578b790ac5193e0108fba89fb180c27e464385e63d5a314c53b16c51806603850917a9158e0108b9b0c062e521f2c5ad0b4208ac119830087af14145cc41738d3a189207bc1b51729008607b80d701aa05cc1f2807b004203dc2b183d7019a179c2f483330ed6238a2b1c3d7004203dc0b980d50bce17a419989b90ac60e9c77986290c0614ec3008ecd175d18a62f3807b01ee03342f4802107ae0ccc3b5876901ae032c155857d1375158e2f485e700420f5c1998173137216a42d08523136e15845f7864318b90f964e5877687af03dc06a89c3112605ce5bc80210bd605cc42441e19e6e1a7a0b9c07b16f203dc06b8bf1066617a401085e7019a193c044876901960a5406a8ba30b5a168431440f782e603dc01085e70bd617a40f083d71fce0f9419989b90ac631bc766835d1772128e1a6898087af07840b986ab00da0a542b7807b094600842f385e906660f5c4dc876b07aa032c210899c8d57008407b85eb0d5621264b886208d5716b42d088ba8d43097444a4621967e24ba2afc34d125d13f62f38f6287cb3db461041e182e607847da841509fa30020f0c4190d422124600417382e60084041807b00c206b414080b70c761b1432e867d03c22c9c1f28281035a020c2f385e906661dac0c0817f001e03bc0c1825104b2097412d855f0c0618821f2cb2703c206b4041806102e60a0405b863b0d8a1aac33e865d004201ec2f385e906661dac0c0817f001e03bc0c1825104b2097412d855f0c060f922afcb5916662f4c02c855e964f078403d85038bce12bc44941e1835a020c030817303c20a0405b863b0d8a19f432e8503052a01b4010808300f6179c2f483330ed60604007825104ba128c2b980cb07ae13ec0708b3113660ecc5934503852a15cc4d984fb17fa262460241e1835a020c03081e11e3e02dc31c863b0d861b14312865d0a0606b40418021066606044fdc0030c7b0184039453d9e0a0eda281c50303c2008460384fd13f5140e0d6808300c2078478f80b70c761b1433e865d0c721b0c3128173074e14f419985a10b52148c01080830bce17a44dc876b030205fc4db800f01de060c2b0825116b2140c12c825d00b62ccc2afc0e1014114f60f0853d17de13f446b453d804207842d085a9074e148c0d6808300c23c7c05b863d0d8219cc1d385e70bd2301c7d98509068e26da0f0c1ad0a7a07820bbc061016e18f436086730c721b0c3418f1b02ee0d0c7e641e1835a07840b98021010601842d685a1050202dc31c86c30d063ed45ea855f0aea0a947fa8b3f174218a65a683068abf020c03080b70c761b1435580210ade15a405f81770852004c79341e183c214f614381730042020c03085e70bd202dc31d86c50cba19f429e83330ed606040bf800f0306094412c825d04b62c647c98bba8a7b18f436086730c721b0c34180611e363dcc17684fb0ad215d459f82a483c30e9c0b98b3d035a157c1e28c0482e703dc0b984fd0eed05ce07b81ad02e60a543148bf103c20f1460f417381ee06b4010808300c2179c2f48685016e18ec362865d02e62cd427e8bf11f9614f460d417381ee06b4010808317e23f2c0f08181078603bc07a8172968b0ccc179891e966b179c7b548878c4a3e9a3bbcc210c06306a0f0c08300c203dc14380b70c761b1432e86390d8618940108fcb03c1157e0418061016e18f436086730c761b1432e86390d861a0c312802117aa2d7c03b84fb000600142b48181042e15d419d82a482e72d9460b8147168903de03d829901ee0a442af81730c523f9c3bb417385220e9c0b98b790691157e0d6855f01ee0a440368299004201ec31488870eed27ee30186008abf020c0308b7916d602dc2af80f705222de4036802100f6221e2f385e9203e0ccc3b585068eef008403d86218bce12bc300c5e70bd2)))) (q (q (ReplayFast.packedGroup 6 0xd344d9898713022bcc1ed897b160610244bc83bd15dd05e603d802104262de40e3807b046a2dac148806d004216642f385a90bda17a45838ae3082e14ec1998779137205e4362869f0d7a141c0dd821b15e609442ba8565160613ec1f283b503da2bbc2798adb09ce26fa128c02115c60ccc29d85eb0bd22724588823304520d6c10c421b882e00841b3821b0aea159427f8b02843717a43b989c90aba0ec2109c23515ed071e03d8b79046a0f8a071cc2f0c0630da03dc0e300f60084569815f1711038e03d8b9301c61a145c385eb06ba2dfc10d8fbb01b20d345c180650426071c1ee855f05da3bb47b341c7810e071c06c81a700ca3c5210dc0e300f62e0c3428b8716fe03645c98087034e01945ca8f61016e18e436186831fea15d410d8b9b0aee2e6210dc0650ad213ec7f041c78bce15d42b780c9095d01ee2f381c71d9a01ea10cc5e90666086a03dc07b0b5608640e3807b01c609443bb860317ce16a42d085eb0bda162428d8c6d0aee1404504833f161909460108b070ac631ba10cc5eb01c60d640e3807b0432235c10c87770b5216842f585ed0622162428d860318da15dc2808f1316190866010815f160d07a612d8894838f01ec07185ad0b4217ac2f4835d038e07a45f28c13175e0d347bd8c5f03760c1c5b882f307ae245a0f4c1c701c601ec25181bb0b5a168418385eb06ba1a142f481cd03d22e7c5d08bb916ba0bcc27e41e98c4206b4041834d01b215ac1ee862900c602dc31f86bf0d2207a429d82ef17a907a60d68bef180e0bcc17841cd8bd21da47e58fd8838f01ec2f381c708f505de19981768397019410c40f7804217a45838ae315ae14ec199893480f706b4071807b019215cc27d80f717ca2ffc0e681b703962dc20e6cbff03ce01946098baf069a036480a40f780f603242b980e30b5a16842f480f7036e06e418381e90666073431083ef123907a60db84fb0d0a2f545b1806501ea0bcc80e821c81ef01ec064856f0aea15cc27d80bd01c61a140d680830b5a16842f585e906ba128c0dd83070c4203dc0f483330a7214f41288b9f1f2a2d841a68ff500c6261c34583dd1e39094619981ad010601940f38f730cee19cc35c86c10c8219fc12b825107ba096405b8f8501b2060c7ed8b5c8a7b1a140d68bd716ca3f740328f711ee514e601085e915be2b9c56b8ad1069a0bcc48b41e9837614e207bc5eb01c60d742d685a100f603242b984a303760c1c31084fb0d0a06b404185ef0bda17a413a819b0a720ccc07b853d173e07a458c453d80ca3dcc0f380650cee19cc35c86c10c8219fc12b825107ba09747dc80b681ef16b42d083070bd22f5c5d18fdd01ee2c7229cc68517e22f545d08b6300ca0d3406c82f31dd9148e2f6827500422b8c3298ae6894717ac071835d094615645f384790c9d01ee071807b0a46008457b815f1855148e5ff8333182617ac1ae8baf069a05de2f4897e80f7038c2f381c71d9a17fc337853902ee14f419980e70bce3b3434281ad08f22f9c032807b0d8a19c4346852306863c6a291c5e71d9a06b4178814907dd01ee041865d0cfa180403d41778bce3b34071802102ee3b440a585228a730ccc0718685035a020c2f385ed0bd209d4350853904ba034c44a86f7112e11e41ee8be7016e079c7eb46a18042179c2f48ed10d422b22337c5e71d9a00845738563183517fe2f38ecd004217fc57141c781c61a140d680830bce17ac2f4835d0cde2f545eb8b9f06660d3406c875b130e26041ee8479016e2f9c31c84ab0d8612c433281c68cdf179c25785588ca700842f48ad703d22b2231dc63f016d156603285eb01c60d7434281ad010617a4251864b0ab20ccc329864f08f22ecc1a680d9130e0f7405b863b0d8a197433e807b04b62f3c11e8c2e8c9f17ac1ae85ad0b42193a329c5ad0b42306c23c864f8a46193c3104559811a17ac1ae85ad0b422fc45d085590abe148c327c14d060d192e2f785ed0bd209d40cd864b0666193c3298479176607a459646538bce17a44c08895069a097458a464f8bce17a45d18b1d1836061c23c88428c97179c5f88b1b174230040c3834d08f22132251c0210bce17a45718ae715ae3b4419984a28c0309647c28f4903062d4c077817a8bff30042b1c4790a7b057c29145398bda09d42f385e9163a2cb423c88951f3608f4291c5ad0b4217ac17f83590c41038e0718b791f75140e1588428843714ec7ec40f7830e20ca071cb7901ee038c062853c83970bcc07a828b00ca079c7aa821e81ef168407188910b52148c2d685e901ee2f946318f970a06224463181bb162d03de44885a10b5a03dc18385390b4216a429185e90396086c5f18bd517d60ccc29d88da8a7316842d485230bd22fbc5bd8c5d05e631cc2828fd5124503de2d080e3112216b42f581b703760f8c11f82ff06b603dc3104503860e2dc4179892307af0ccc5ff421b85e6086c1eb41cb8bd2072c27ec33314190f8e0108b070c062bfa198cf870131038e07181ad0c9d038e0718b791f760cc42f383e308f7318c30184af18bd0f8e19985ad0b420c1c2f385e907c611ec4dc86290a760bcc5f7447b87c6179c25783ef88f2194c1798be687c70ccc2f385e9123e249423c853b1e450f5e2f482f316de2dec314853886632de428141cb980e179c2d485a10bd22ff429186011246) (q (ReplayFast.packedGroup 6 0x261e244843308ad2606164833892f710cc22d4935813e0672497c60f056e1622492c4630bb1247e10482ea923b18342fe436d8b5e13d4279805d06da0e722a1c5570a85245e30881d906b5236e2468480857b0af416e48d789ba00ca44bc5bf0bb1225630782b706bd224e222858b0bb104ae095845a9123137426d8032909b06fc25c4849864e0d5a422c45f0bb10636085818c90870824171484185820cd241fc08701020fe23bbc087010a1dda417c31d05d51e6615683588eef13542a2447d885e11f2005c0650d4a3ddc7908f7d0016072a3bac087082e0a8a3b9c48b09091da602b80a28eb706c40d681b51b951ac607386b08def0d9c1e286c08d8b00f406b83cb00e91b0e249819e8d830eb40b980748d7f012c05146bd8aa2104234ac0bf0add025604a8695038907be2da81ef0066136c10846bb862e0502336c1b105e604d2288c25b03ca19b2285c50b0a2216d21bac37506e616d20f4c2f303d23cbc10b466f881e0e72136c26d0cdd1ae616382e28d6b3bac04b46b39e8e3cd22c3c5870b0a17f2345c0cf0d151ac626081de8d570b3c19c46a986c60eaa350c0fb02811a6e0e280970d2b18cc3334693881e0e82348c61d0c691a367d681c48d1700dc31e45e3826e07c42f146858c4a0bc2341c3691dcd19fe1b4839c8cfb09fc28085771dde072a33dc1371e8e191233bc2a31e6919ce220810c8cdf1034052466d84fa3e74129466b9e5e16aa331c0950c6a19767d5863c8cb7038420480a48cab0da41d043d3810a096c0f283d28ca73cac31e464f8922077a207c36f06da16d2137c05504de103c052464b857e0b6a324c6071db10c16073842685fb0bf42d383048c833dd41d640f780ca03da1e9c27d07a50cc604083308c7f019432a40f980ca03e21d9c0870765185603386148c730214503462985023fd2311c4151edd188676189f88c3f01bc283437b834a0dea23bc08108ed01e6030807880eb018403a417b810605ea10bc065042d0266040809884a70214129417d810605f20c0c08303010eb603383ac812b020404a43ab80ce0eaa1d8c06707610ebe03383ae82ff020c0bf421f80ca087a10ec065043904de0318136826b018c09a43e1810e0f8204bc081012d095e04282568bc31b042f0461d8d821922151c6c30545177636185dc8c331b0c35444318d2610c230bc6930d75184e349869a8c031afc35a45ff8d7e19aa2efc6c50bbd17b636286948bcb1b1433644318d6610c200ac6230029178e30e80148bc3186400a45df8c2e00522eec613002901ce06a806100e516ae07a80631e75074624b81d08693068c1a445998b6e17922b5c5b71dc115962db8ee28ac70394215455f81ce3b5a054c0890151029604480a489eb16e427a42e78b7a0b9a174c5bd05d10fae04583ea845701b411544578b76115a240c5e70901120e2f38482890b179c242447f8bce11fa0a0c06b0281028e04480a28143022405040a78112029a279c5b909e513e62dc84f889ef16e427b445d8b76117222cc5bb08b111562dd845488b716ec22d42e58b7a0b92175c5bd05d50b8e2de82e28ab316dc2ef453d8b6e178a29cc5b70bc10ede03783b68a470f4402644fd8b961772251c3711dcd11ee0108afa87df008457b43e580422bca1f1c02115a10f760108acc87af008458143d38cf6094a1dcc54d0bf901ce7e380728693020c077818502f50bc606b8f9885df1544139425184a2061c0c28d4684a3359c0c48d9e84330a0406c834d053d084e7ae867c83d306b403282f31701073603783b8838f198c33b41798d261ac20bbc6c30cb503de78d824d1e79038e00a861f0ced01ee0108aea809b008403d804d15a608dc5c440b785821652026c04d00f6179c2f680b701c603dc11b823104e630ac76683330bce17a46058c2f08f2225412d8bc081ef038c19980b7009a01ec01080f702ee08bc575417780422b9c2f385ed0bd22b6c13981e881ef008476e40e380f60084571823717e902de03d8235004208cc575404d8bd605e41ae804d18262ebc5ff834d02ed01362f5817906ba01ec2d685a10bda17a407b804d01ca071c05b823704621624139842901c63e147c08301039a08645dc825117a5038e2f785ed0426104410c8229076902de03d81790d5617ac1ae80f7009a071c1a480b701ca17b411882731f0a08dc07185a90b4214642f385ad0bd23e0418084af039a08647f78bb904a3096c417421b8276041205bc333035a3d2c2d485a1046e08c428c8251016e084e2f682750bd230845dc8f9b105d071e0d685eb06ba1aac7a585ed17e2301c5d0841701b20d342c48c050aee1e6478a40b7962202da026c07b02f217ac1ae80f7035a1aac7a585ed052a26cc2b785730aea071c1098333009a08a411b82310c4209cc12882ef043602de05b82f11746034c58a42f181b2034458e42ef88260f744cf425180ce309a10dc0e50bce0224052841f094d02de05b86390d8618c410d8ba3177e2c740c3804104be025210dcf9b1e2d01362f785e70bda17a4026804b1efe014459b8411108621141ed884084272fc45d0877517fa03640338f14838f0a542b785750ae603944d981ad0bd60d743558f4b00da192c0468089019606f4114862108f20f4c5d98c5520020d3406c80671ea609647c740f78042179c2f48ae315ce2b5c291833301ee) (ReplayFast.packedGroup 6 0xd4e6828d070782342a04cc523017601bc0358069013230846828d0715d20eec2c38d030856101c76a816e81330ee422983530be2148c06380bb0b0e10ac21482390576182426683f304b2301462684bf078a0f0c2048e2d1c8202646c74c4d80d230ec3f58d2c98770f0478387ec980b02ec214806f00d2301469087eb8fd614dc3f64c0587e601bc5f58409180a0f3471e8e290132361a602c06f1c5638fc6c4809981aa00ec1708eeb01312fae5f58ea9079a3aaa5f5c3c91875114e0378453189e317c5f2c4bf18a20f2461c44bf877e0f141e18eb088a7148c24d85fd02aa133c5f343b997d62f941dc8c4d180a0efc1e184bf08a612ec7574c7383ce18fa25fcbe50772313460283bf078632dc25f8c72996f313c6204c7387860f141df80210bfa101c7584c0597ca0ee46268c73097e008403784bb196e314475d83cb180a3aa2684c2851f1532de62683cd07922f941dc8c73097612fc010806f1d56315c602c5fd080f02ec2038c05085131ce0378cb6897f01bc63984bf196f3ae41e68ebc98e70f141e184bf1d8131660d8888e88a7009400b845318ab12441ce4c4d97ca0ee46268c55017601bc0348c59085231cc65b83c1078e2bc46848d0e996f31cc65b8c55189e02ec2148d09980a3b4a65bc06f00d2324e69083bb1a2d31ce05d842918aa12ec25f806915f201bc68e85fd1a5a30141de8d1298df005c4cf8c618a9617f262cc3b900de01a462c8c6118db3474631cd13077a34b2630cc5918bb01bc0348c5d1a1e0f1c6904c5d80d2317262fc06f00d22be457883bb15d931761dd83c11a2d31665f283b9189a31542038c4f1da531560628f66989f009400b85bb0b720e82626c06f00d234ac68f83c11a5d31260128017080a114c1ce43b997ca2fac03483b9097a0574684452380d20094594852307dd0ee65f283b9077e0f2c03784bd1d790ee65f28beb097a0ee2622c025002e0e842a6839c877301bc1dc815d1d250ee61e284c509920ee42288eb287733acc0108025002e0e841ce85b9077130fe68583bd1a0530ee1e58eba97cb2f943f04c0b8176109a5f5cbeb00d201bc64c8dbd018a36fc1e68dbb097a12b25f5cc0b078a0f0c6e18dc5097a2faa605c069193e2f946058c9309821f82605c069193e01ac0df8169097a01a45f58c9e90471414407882297cb12c45f28c0b096930de69883bd1a3130ce26c84f4901f14bc29a880e985f1dd43124c2b864204c2290c60f176d147629085a30a39309e01b8f42984301bc60fcc1f079a0f0c74a4c1f9d220f1474e4c1b98360f2c1df8e9498373a241e28e8c982f161c123469183161a42609cc131be206246b24c13831606146ac4c118b7e1812605c4670fd92f560f18bd4980f2f942394c05804a005c2a48547073d206e21784428e6f04c40b347118e221cdc0fc881a9803300463d8189196d30060c5818518f11a4604b869102191b0600980050d812ffe2a384f297fb173418a8b6497f3153c2fe4bf58fc211843d34bef8ade14825f2c32d17ca2fac5f74bf18b8a15743024bef80de01b47498e530a7a172c3f385051d412fae06284ac97cf02ec2158549084d2f9622f84b50fc12f8e24685fc97bf136428f4bd784fe002a5eac27f0c7d185630a81ca97a70d8c1dd83aa979f078c5e4c28d03952f1e00f8025005600c42c68458978314ec3bc4bbf817e15ca201c40306d60fa25dec47903012eee1bc85b4977301ac03481dd02d1063e049818e976f17a42fe4bb38a623c1a5d7c6110bf92eb61c38ba989aa13a25d1c30d1e012e8626c84f2973f14a45cec4d309d12e6e166811d05d12e6602b80a8972b338472583bf1c992e4e2e58b64972317cc1ac4b8d8112153c10682769713080c1754b878112074c0cb4b8588ce17625c1ce711b02097473e474d8e9a1d9a5c0c471141117262e484d70b292dfe1308d7296f71f7c24f87e296e3022c246848296df172c2ac4b6b864e2d96305855896c711c429c4b6188ca1eca5afc5470bf92d760e9819a8e9b0d1c3a64b5b841213d25accd9d1b2a061c6a04b538b86175a138c20504e12d3e04482b316652d3615f82dc967f022459f4b4589aa13aa598cb31168a061c0c48d9a968b2cc40448d3d030a357a5a0c08b00992cfe24981d903352cf62318892966f022c59ac48908661212599c54b04e92cc60448d551bda062c6c94b2d86761d12593c0370def104c37b4b21840609da58ec027003216f42dd81309637118c22247f38f9e118c3f94b1981122c5e24981d503352c5601380c102812c462178444961b015c0524b0780ca078c2ee4b03882e0d9c28483b095ff021c20a82a295f70a2c0da8f7c95ef034c06c8c7a95e7048c1754a4d8a6a14c45264a478a5614bc2938a4689db13542764aef9b5a36c429d8da695d711e41f0417b835603d40bd4673808e19ca573c48d0339191e1e484410c8e01d2571c0ed01ea34d2323c64702192b7e0318f3295b701740194a0383ca097c5014ad78b9e16d2109c27d053e084c5014ad381260ff2568c4710b312b360ee835a9593134c2754a0d855a0d7a504c3290ac9281e10182e29397049c18f82e49393182c2fe49c3891e17f24dfc48f08a926ee19282e4937316bc27949b786e207324d9c6070bf90e96040808503f2099a1cdc39b003e0e924cfc0e10149267677b85a309e9))) (q (q (ReplayFast.packedGroup 6 0x264034810709861a1625e8168898701ac03780d5007202ec21383f31bca0f2c6ee863d0812189c6a8863306a909be0ca809901aa00e405d806f04de109c5f3842b07e61f6c26186850d22101437383cb101618d41aa8d889017035432ec0390cb91b9e037806b1b0637741aa80ed0c6a3d6c336469187e6035401c806f00d20f9402f85fd0b0e160434883cb0c7a1894313863306aa35e46c58d8304fe0ffc3ba8d848d2300e46c48e8306aa3bac1784685820e01bc03585b90bf2313c5b68c39164a067c076818b0d220e1c37344c3817610ac5f3842700de1024200840b098616ec2db8c39079211cc62844c381aa00e4037806907ca017c2fe85870b02130c146868507963a9c617863c8d0b0a3406a806f00be3ad474187750d091f6e05d8427032a01bc04c806d0fb635bc2048e590796397a3edc06b00de01b46e980ed0176109c1f9803906aa18d47ad837a89873ab41e58ebe84df065404c80d50072130c137467b898a30aa261c65d0cd109be258819501aa07140378099032a304c0c281830176005c0518491081201bc03483e5171e381c61583c91c110656037806907ca02640358af11a0a32b407681951a3a09bc66581a5026e3d6c33484c3098a1f6c068867a8fb71314258806900de01ac65681a515e20f940e2818b0cf730ac64344c380d201bc0358cad013234141378ccb034a03b409b865100d201bc66580bb084e130c01f8047190e102468744c387e618cc034806f00d632b4076806d19ca017c1aa8c870812343c20084c31a350d560c5835489870d9467984a9810a079c2ef4403807e0d56068809684df01bc034819502c634720cac06900de031405d8025002e065421e846108821194687839d080609bc1aa849103be0cac4054355988a01a40378af107ca17f41aa8edb0c121fb2201c195087a009400b806f00d21104687839d0932100c2548107033d12a60ea8bf48807009400b840907390656034806f197a01a4037806b195a041c62f867b190e117c0768af107ca02ec00b81ab026e194479b8195014602842a8826f0dba102c3e487db08ba05d42018d1b177a17f468f84c31dc909be034806b08be3c0a0cac06900de01ac65680ed035604dc3288f291e6e19ec643845f020e060c086817d008e01146878cd70806346c23c8d1f02d202ec137806900de2bc41f280c5032a17f426184a88cf701a4037806b195a03b465e81ab0cf6317262fc45f130e1f2262ec03f0312043262ac61d0cbd31360128017091e315234dc18b0d353126034806b02d130ee01f87e781a21a421eec49507260d4e4dc845a81330f741a9806f00d2026461f8d0481330f7404c806f00d21f9c0ae8c98985713242fe85f30176103463784288fcf0d4c1ee87e701312c0e03580690fff32ac1de8cb48fcf1f9c03483bd02ba325a3f3c06902ba3282346c68d0c790f7658183cb07ba1f9c3ff806f1b7d1f9e1a987e6982f132c5f34b0380de0d4c1ee8e89013205746da47f58a8e2e823f3c06f18350f761a9806f183602641a983bf078a05746dc435381320d4c1dcc025002e0e7405d846d084d0d4e1a9809902ba313c04c806907ba0ee424887f487730ee43f38c17078a305c20c80bb00da01ac02f8da51b220ffc204842b036637046a6808718562c0c6e3858308a636ba615c0cf010e01b46d2805f1eee3df41428da8982f01a41f9841900da017c64a83ff19360d9c65085050c461a7c5ba83e108f23242602c163033d1ffe0ae80988fcf02643f384c500de01a41f28c4f0feb101c22747e78fc202641dc849b06a602ec21383ff0fce1014225847f08de0e4c22f849f0fea1ffc29a85da8fcf0cb42394353989e026405d806d00d201ec1a984070fce2f5e60b842a8fcf01a403d844f899217f21a9c099004a005c22784050739026605d8025002e02641a987e717ae10141ce848f084d2f5e037806917ae34141e48e8897af0f0c1dd8d028fcf0d4c04c806f00d236cc6838e9118920efc745435381320094011801706a61244249848f073a1f9c6158bd68fcf008c00b87e702620c943e484650fd91f9e03780690fce32641e48db48fcf0f0c1dd8c9686a7026405d8427080a12543f3835317af01bc0348c9d1b760efc6db47e7813202ec2138499092a008c00b8131063e0d4c3f086dd0f1213360e084b886a72fd43e4409980d60d4c3f383c50786379c1dc809906a61f9c1e283c317ae13347424bd780da398a3f3c35300de01b43f38e5d079a397a3f3c35300de01ac3f389fb9bc20f346f247e781320d4c03787e70fd73a041e68e828fcf09fc1a980d7077206cc44746cb880e2faa266c41900be06cc365845381ae09fc1518adf0c4a27ea1ebc6250c790d4e037806906a6301404c83b907ae1f9c0aa845300de01a426647e78176109c037806d00d601a402f8cff1a3a32c46748419036634b41de85051a260ffc2048d251916188c0698bd687af01bc03483d71a3a01b46748af908f634b41de85051a261f9c203851d0bfa16043048c4c87af01a462e8c4f080e1fac1e083d70bfa182461d47eb98ba313c037806907ca34842fe86090c1a1faa610c3c1078e343a602c06f00d2308204cc06f00d202646028c21993232741e08ca0980b026460283c50786370a602c06f1b760f346df44cd999612cc3f0445380d20f043f084b3199d) (ReplayFast.packedGroup 6 0xf8c1d48dde8163017c05d84270132005c0358069016231dc0c581bf00be065408380bb01c62f9c2158215080a1ffa10ac06900d601b46538acf07c601bc2fe8581196a147428286ea81c712640cf40b1802e0654034806b07c60ea43ff405f802e065404c80b100bd03160358c4f16d102c61e284bd099601ac05880c5035237a2062c06b1b9d02c61e284cb00d6373c1e283bf00d602c46ef806b00d20f8c1d48d528163035401c84b103161a3202fc06b00d2005c1f18195159e113c2038b02804b00fc34d40218ce2072a00bc19501320d4423d802100be02c4026816301c6009400b83a108da11bc10a8017004a0e7c1f983a1087a03b40368069007e03143f38cc4818b023400b8025073e0fcc06280bb00d20fbc21582f1198e2bdc1f281b3095a3332178c06f00da01a42c18ccf0a3a208a071c2f1009a313c0b183b907e610141c980e3011a01a41f78cc715ee0f940d98ccd097a301a1f2c03f011a03b403483e50c66300404b43ef807e03b40d283ef06a90bc60268163042b03b403680690752322463d8c7f010e104c10a8c8304fe177a10ac3b9080a313c071c58705e102c623d805f07fe0ee202fc02108f60d440b1809901da065405d806901c6148c05881a500be109c1f98401042a32140c5840307df18cc1f242158176109c20083f3034a03b40348047077a0f943198355191d017e0b183ef016203b425884bd0c2e0d8c02385e1034a01a41f9840100be02bc20c869b1919017e036806900be161466f8215190516160d280ed00da01a406c869b18fe16146464617834a01b40348ce319f6345413f80d908322b7a2f0c02507d5113e262844e8a47065423d802107de038c1a88163013203b4036806900be148c20985e119c6332467d827f034a036432145e180d20ef466783bd00d234041de806d00d233ac06c81a501da017c13f86428a4701a429145df834a036456f45858366036413f8ade899316ec261c5b708e50fbe0348025010e130c59483ee8987130c043806909921004291cd11077a34a2264c0bb00d2109c363846d0cf61b241c18aec898702040348c85077a323a1f2c651026d038e010847b06a2065404c806909860bc42c18c3700da01bc28e8585065a01a4076806d00be0ac411c832109f20f946758d1719b614241b1804703c61b340718bce87cb01a41de880f0e223352178c0bb085210ac1f284c50992154417844c396020ef457643e5818e02ec19382ba85e3148c2fe40b180d233241de8cce804311ec1a88163032a00841df83c507ca02c41d48e2681630f940ca83c508f60d440b1806d1c320f940ca8099007211ec1a880ed05e20f140b18d69016208e470942f187ca11ec1a88163032a026426182f1019e035c6b042f187720fcc0b182f1078a3872178c3c51ad20bc43138633078a00e404b81891bed130e1f28195078a0efc23d835102c6389a1f2c09906f7035401c865301da0dea1d4cc4f07c902c60f18081019e0b843128f471e722c1c09b83a90162072a23dc3510bbe065423d83c3078a176a23dc09908f60d44083806d00d6130c2f084c717721e2419687ed08ca1f2422b85a50b660c1c1a1874a8bc31f8423385df865a1fb2261c107189111ee04c810700d601a40b4806915f201b4674847b06a2065404c80bb0986109c5f3842b0bbe183c2fe82f306260c7c0e984950e8e1b4c08587148bbf01a40ca80c50176026426181df084e177c645818307e606fc2f084ad1a55178604c803f01da09bc3c486510c66025c069834e8bbf01a457c847b07ca318a261c0ed017601a400b84b1098234ac0d9841904de19640ea86170dba1294660818908f2322c692840101450d460348351032a30fc034835100da2ba403d80bb0c9e10142618bd6842b00fc04080ed034a0d5406886350c623d6c2f082a3042a04d2261c4c30132041c03580690bbd193e04c8107017601ac03484270986177e265816c87cb101c05d8409084e10a43068c4d0bf90d460ca80bb00de0f141a880cf01aa306c60f8d811c461024265842686a3026401c863d032a0f1404c8039017601bc036806b00be189c60d8c1f1caa376c26184cb01da109c1ff8e9906ce12a4738426f836604da0cac06f032a0d4460d83e5032a0264037835104de00e405d84cb084e0fcc2048d7d019e18f43138633012e062470043e5832a01bc60f835184de065404c806f06a2177c3f585df0132065432780ed00de01b41f283cd0cda397a32ec3ff1d96261c1ce464f80de01ac4fd45df82c609ba1f2c0d700de01b40358de11cba09fc62c435187ca177c1a843e5982e01bc365435180de041c05d8025002e0d440b18beb084e0e741cf84c708ae16bc11c84f486a30d44327806f00d20f9405d8ed50b0e10aa327c0c50176126432745df80de313c62b837f879630e2137c195013201bc1378e1f0dce386c1bf85df1c5601bc5d5806907ca02ec1e68e290cf6109a2efc06f0d2238aa1bfc06f00d63734076806d1c2e00e402f8025002e359404080cf1016197431a809707e608e470882e103c6189c2ef8f2906fe0434712843d073919760378d65019e1972405c06f18251f6e0d88fe88dcf02640ca826f00de01ac6e680ed00da385c336c2f10c4a3d1c33646918796102471244c38132041c035806902cd09be13781a500d601bc0d48de3032a)) (q (ReplayFast.packedGroup 6 0x2436169803288a70194229412d825a243248ec98b068e24da486cb9b05d20b2c01941c9822607240cb490b892e1634019811b08ad23ee249891c91eb23d448688fb12162e7c47949e193c228024d0c9ab13420e0c4cc49db823e0baa4e9c33f1e6123e647c895a91d723ac4ed89eb08c22802475c8eb08ca118c4e9497d9cf60d34710492b92fa0d1c4954ce986860cfc493480b8926202a07ec0fd01fe16d22e3c5bf0b8d301624b8c0508ad27f60cd815703391af624c86bc88ff123423f49e193c227f44f58b9f13b5338e03582fc94e7081413b47eb95521fac5394cdf94da11945154cdb9c460d3473e4cd787d6121266ac5291585333e2178a8e912b0c7444a4a1b81aa01d21c4c3891435171e2e3896494370e1c50d4ccb885e29da2bdc5250aaa15ea664c10708ad331e1be83f691bb14d446e4cc583a632c2642c4e1190933061c6845a996f0c44581c60f160532d60fe8207006532c61938894995b1864318457b968a15ec12d84d4994b0c3c6524ca78ca62a32652c12d05c9328624f8a8e89ab13542a04c9d80de032a64dc529159132661ba81cc992f082427b4c959e521a7a648c3291129323e06e80570339322e2f98406990f171451843fb84be0fea46acec511a93216111851e98ff151c6194c7b8aa6126c6084af78a8e13e256bc3830b1503760cc819d01ba029200ec01d00620e722c5c5d90b16110a54dc5b909b22b5a53cc6c7112d279610584f8939f119c53c48f992da11844a548eb939e2792350c6a111e6243423088fa8d4323ac350846711cd23ae475846511f1273e23389ce92ab255423289408eef02e421546c795361b1c3bb8a76953729bc57b8a9a98df3b9c28e47a7802e1e9a0e8c49702420744586819c98c7147c28c82270add31862f984f498bf02240ce4c5d87e2104262cc0e10855313e1178558989b173c11484d90a3531261ed853e988b0f6c1fb4c3f9dce147a61bc54d07262e82617c1f509ed30ae26c84f695770e4c2a68bf494a3294429885371489294655d853514a1307e02980a098370e4c60bc54d09e5304e2378a089817152c5db4c07893e2a2a600c49f15352fd626e84f2919b3b144664beb8b76152424a852086a704841a945d588be17525f3c4dd03fe13d2100c4dd040213d25ebcb4d1d8a041c22f84569793016422d4bbd8a6a28725ddc42f15212ee60e9819e975701741d04b9f8706118440d45e1845217825c7c41f07d92e160fc8b4496db165c2cd85189653169c2d8851891af13e427a839711ad2c1e2df8b8496070adc1ac4afb88c6215257bc4651459290626c85cf14812ab63038a8491a33b144684a9788ca3b1230dc2b90c352a162e683190ab120e61a18838950307e43254543891a150a1bbc3771775138e78382df05ba139c271453f89ae158429f4a5388c613322f0c5cf0bc1293e0498266949b024c1fd405580aa028a4fdc2bf13f5291e2e085d8948308a428f459382161ac2271c593088d0de61bc84e293f707d416d49c99b3236840c38d4e93670dac1f5491f88761202358c6b1088d23b6085889290af0dc41f5418d810602040c646c98c161b2241fc3270481208e08d8032902f173477e43958a6214cc529412b892a0e54095481388da133a3c0c0170f01203e2b08aac901716dc30485fc8fff08a428e47ed822606723f5c46514651f9e2958f068f93118c54b47c388c6119452047c181ce10aa3dfc10b085e111a3d1c7a315091eae2e585188f47157454047898aae1584541477788ce28723a5c5b713651d1e231844887df0fbc0b747338b6e2722397c55718211ca60858b3c8e3b042c5a646cb802e1e8c00b87ab0d96225c3f647158b1e110a388c1f505bd1c2e08582dc8dd7157460846e782160b7a36ec0170e391b4e10284f88d9b11842318a488d97118c3f646c9855a25c2363c46108c628da360c10b08911afe22286b18b260b72350c46108c623ca04ac0d10129009606880248d370e145cf469180ca2bea346c0d5038907a614581e88cf703bc62e44a980ca12a225fc4bf17d519b60d78bbc8cc7149c5264639850e18e2314c0d90c51188e0338622832b12240ca4355807e0d52329c5251591193e0dc86b08c870c7448f426d81c209b223bc0cf08ed185e08f8ba28c2b0fb41f5843306d6116a2c0c01f07d5150e24085b30671148e0418085108111ee26b8544874b11ec41f8087010a0e942a3854d0f82150c3e143a5874a1efc2a488171026021c0428542874b0e942c085510a45178616782fe8b0b0cb476c45818eee1c2a291c7770f8111ee23d87330a8e1cbc3bb872888f7021c04285430e5d101e19685588807172c5b543ef8d4205c21f2c0e1014d086612d821887c71b0430a43b9891e115a1d4c5330a5a14dc55c435191da28840858856864b14942998531149d0bc65248a471485038e01b80e2842b036c35f419588661202071c0cf0cc5031619285588163124c3068c60813307b4115405f8a122f2200bc06b032a005c02f809907860f146f3409980d601a465883c11969017e0358069002e0d440ca805f0132058c6524099878a01ac0b18dce80bf017c00b81950132041c0df80b1077e0f140628c0b042a038c178806b00d20f8c05d806f00da2f9c21585fd0b02354c6ea8deb0a3a062c28486ea85e301ac2028dde842b0efc1e2806b00d2) (ReplayFast.packedGroup 6 0x348611482409a3f125422e4b7d8c1211ac77b4b139626396c27f8e60962714142808eb6961f2c4c5be818b161d2c4e0c48185162534766b181851aad1ede0c48dee8e77207438981f90e751bae3da87b10dd61eda68bc0f5026d343e07a817c994b0ffc4d94c6d9a3e11e468d4c61869601ca14fd013053d3016074842897eb0d9c20983ac96e3170c49e492f817a10a2109c1e504b6084a31fc28500410f4e69f8d3907a634f2006c54f09e5002e00583ad001a004c31f44a98a8e24ba17ac06300ca0bd2010c4a900412d8e09382ea96bb01741084b5b8646082417185a70b6231842ac436f86420dba35bc90d00660454172436f8a8e08245f38ecf09ea0b9c1b7805b022a00ca252c4a502fa3cdc35b4acd858e32924b8c209159920fe15b860f18fe16242b98295107d0d5e15b860f12e10c4e18981d306ad0c261848f00959b0c2435c4a7b8a961482512c5090a023a52469c06111a527962cc8ed90c0e10aa4d5c03901de061406a817d134201d20d9c1b319fd250620c8bd2821f1944794810e926f104c1b383aa8d1b03bc0d1817c896712cc0d4868c8c8f00e4323491f81ca12f421348f58422090a3e4c6a303e204da3c0c31705f9180e20d81e30c051d7e2448bd68e8316c42d183028d7b027c35e46cb8a9e1b4a100c54f040119062e6860906362d8a127c611159903de12780f68c071424320805e8957069467f43eb883e0faa027c04f1df510861028c32872f016c1ce435388da0ee20e4c4d916b506763e48a2508ce29ea03dc0c90add005e2a3801704120c844c54017802e107c03d41398112022c208409b897e31b203dc0170932151c03d839306a501ee3658017072e151c5f3807b09e616bc2d884db013604e401980c1095a2dc204dc54700f613cc26d85b10b5e0cdc5f3801701360e5c24c8c5d011200cc08986c70e8101ee00b83970a8e2f9c03d85af0b62067409c89a50ee504e624c8113123e041409c84ac833b01ec26c8337033a03040618573095611cc363874d062e180a0cec6c70a8e005c03d84f1071e235c2d185b1066e026c20484210392032c0ce8317044a04ee09d83028e83041409d819d912e247203dc3370a8e13d40ce81f500f607d444b86a11f5e26420cec017072e151c5f3838f0066044c24c840903391b762d285a702090e5e2a3839713c9026e24c85470c1e3b24279840916b9005e2a385b9002e081415884f504f216a404d88fb084d07be26c81d78b9e08a461f40db81b602920e8c4db072213ca063c4f909ea136c1ce407b8e763ebc3bf40178a8e005c61981f5018e1fd41c884d9052e2f9c03d8d25121601b403789550db9037624b80dc80f7005c3fa80c708a2125c14b80dc802f005c063829719f6345a00bc54717ce0cdc2dc8547018e125c03d81d71a4a005c4d585eb052e16340e884f909e6116c2d885a3023607ba00bc0170ebd07460e880c6852f151c1cc89e483af183c0eb81d906b901ee2a38297186608ec11c807b018e125c68e42978572151c14b8781161a1d04063478189f213cc11682391a411d7e3c0833f0ebd0a5e15c80c7052e082c05287419a2e1d021b6c7950a5e1e0a14bc2ab0572031c2a384f909ea2c342d784dd0456125c0908457180a067c0b08244818f0cdc2a385b906da23d45fa89e50fea13e427985b10b46136c4a080c7126e18342c482970ae524de363854711ea1fd44a08337135616e41b68bf513ca13e427984db018e0c5c49b88db022600cc0448d0e91b717d406e40c78b5234bc2d185b103ea236c306858919f615cc06180c703de075408981969a5f183c47d89aa93433cdc31349418a8e23d427c8239045a13cc2d185b105fe151c47a89e509f20adc27984db0b5207d419b8bf506da16e447d88db92821b744d08cd711b600cc54dc0c10959268654d85bf13412c5e28985b491eb23d432d8b169a5b126c2674d2b82ba056c12348f591ea196c182819a9a5308942b94d0f88e6343c44b88b28cff151c61984d904522554105867e83af109c0eb80e103352a6e2ec89a091eb151c1b685f50bde23d43a08427135602e405d8c3309b22a6c114895504160da416849558b9e147a47ac547066e12342fa8741135630cc0fa8941112e255447a49418d42192c47c47418572109a36ec6dd002e192c3a048f9928223e2096c3990259349624b812118bd34862d885a305fd34762dc85869a330fb40264d17824207540cb4d1593c611944e849e18bd223ea4d0c9e1067e2682689c54709e92dfe7328b7f1c61343e7378e7b04ba35fa4d2c08b1349341e6838e691af6097c71b4d079a0e096c1308d769a0f35ac12e8e329a0712b42414d01817a109a4d5c427177e16224d0c9a113552e6e02e84f285930b241724263849a098a420c24d108126961b5803293232e6c4c8846513492e6e2318b9a99ff03b409b42538a76094a4aac2db1f5e0afc493494192aa119c4a04ccb817a12ba4d0cccb1342110a183c2ff02a20c1a67dc41f133d33ae6ff834d1be933a6126826699af123466b46039d36180c74f4cd78876335a665cccb1521250649d894108c6252a48ecce91239338e148851a973f0cfc48c4b9b88ce2632500c303020616d24c5c4f50b620b8a08cc1190065229645284631141243616582cd006504b61c8812c85a30b44486493780da338a32dc0570cb5))))) (q (q (q (ReplayFast.packedGroup 6 0x23c412879d12e220742928b03105507860bf827105c226040f042e1858e0c2c2e688170602051c780427182fe05ee4c0874c811f05fc4c0808f07620c8c0bd82291a3507ae1268700811f023c038817f03d626043ac83470efd07ae4c0877f06160b1c1148a07048e0914389829903ea098c414417f811e01c4061817f19a20d143ce82710aaa08a417081eb0a391556047817f04e21c4c66883450f3a1aac3bf831100e2006401488250aaa0adc1248211095220a42a984d7073d1556047817f104a09c43898cd10d561dfc415882909ae15541cfc24d0a8109c6668808f02fe0d143ce831100e202241568b4f04e2091c415881d045214944124345811e05fc1a58cd10d5619b2170c0190052173c1148bdf11e909560448b3282ff05fc1d8833704aa1ab43ae425582fe0cdc19f825482ff05fc1d880c30182022c2e68a8506322ab43558cbd0bea18242b784ad09060e7c31182e1067e1dc2170c52d0116022403f855d1bfa382c6ae8e0d050e0d1420980cf05c10e7e3cd87950f221e3c2ae849f1c1d05fe3918071017205fc5568641085505fe06183b1065a0cdc0148b150e6e172c1158573048a07d439f839f02fd1cfe32587528e6f030405c8089004e006429e855908e211bc2fa89fd03be1cda1d8cbfd19a105ee2e58eff02f5023e66883b1011d1cee3b5824d0ff505fe39f850109fe3912047c08f0e761a043ad8cd110522094389817f0e4e1dfc12683170edd1c9e3558cd082ff023c39d86810e2620a466886ab0efe09340bf8727045e33c20bfc089046e05fa3c9c547107d1cfe39f8e748e771d6c66880c30e762ff435582b7055a20a4412877f0ada20ac389824d0aaa33e473a82350e7f1414723473b8eb6334404787931052209439d854705621c4c39f84f50b620ce43bf824d0f9208d411f876e8f93030c67984ff0ae633e239fc08f19a21e4c3ad873b05621c4c4128829045a08ec39f824d0d561dfa39dc0c30172022439d82ba8f27030c05c8089150a2ab42f98a7305751dbe72185051cd51d6e6688a41011d1cfe679850519b91cee2a78a728e4f0224636872718fa096c641472784ba097c66942bd8eda260419c82bd0e4d1abe26c85cb0a3e313c61946ad868e1cfa340c08904e1023e0478cd08c7334e42738d42811f023c1d8caad150a18243bb408f903a023c4158525104a173c114817a811f023c35581e1867e1dfa047c82901860064014879d0d560adc5a7877f0e260934047873b0422349441285730ac238d2047c79d011e22540a9830882ff08c45bf408f82fe023c0f083b1104a1dc45fe833f0f290ec60f0817f0762149431c882b196e19b63bf833f0f3918e65fe8aad0f36188e19f877a876320743b78bfd067e1e4a0f0c6ab02ff023c3f881e10a0a207c19b817e83c3030c2b981e0873f0ccc3ae825586861cf20f0c0c3005208ac0458ce703c233b427f881e82ff2c540618029045615cc0bf81e10a0a1d4c1a3877083c3337429d8cec82ff030c014822b011632bc6738b1305e61d4a0bdc0c317dd05e60c381c4811f1fc4033808b011201fc015801919ca33bc58a8a9b0eb605ec6518c77195232cc657847908320d9c04783e107e60fd41cf8caa811f0a1c23c83330d5e1ab40bc86810cc20954336817f011e003c31c417b99de2d940d884fb00ce022c044807f03c2349c6468cc319ee104c199828707621a7c7bb8f371efa05ec0688189199a055464f43b18116349c1b38413076107860d885cb09f6022c01580190832078465f8cf506660a1c31183b106c634441d08b3716fa2dea311c08b19ea0224644841900ce01fc34f8f771f1a3df450180d319b208e467e41e189f60224311869f1e6e07843e48c79066603d433641e18c461a8c0f88cb901ea16ac1a381e08f9313ec3118f77083206c403380c300fe0a1c3e48f7d01a632ec11988c50a392a6e2e58a9b0c1212f477b47c9835603d43e4862296cb172c5b283371a37274c3c64cef8b960c6465e4ce599ca0c5c6728759064e0d0c3ce4ce599a2173c65e4cd1866e1d3265ec2290a3e16c417f41e1997233dc31181e10cd932063878827049a1dea636cc8119a2098467747f199ca1fc465e8cf30116346c06180c10b960cb46364ce59ace1fc41968cbd19e6022c68d80c301823394636c5590bea1824303856f095a120c6918c6d0a761fea672c0c3005217342b9822b1a4614046724d67904a0cb468248d78a9a235a3b9c4390ee5037e13b80df014511de77584769acb164416d417380f205cc49b4a1f8792311a42aca1f021621523b4c0e108121da2488c5b90b6e16f4488810b10f12ef60ee8cb08fd72ef43f58f07177a16e42db85bb14ee2a842208ba89ac717c42fb85888fd716dc2dd87ea9ac316dc2dd86c69aa316e42dd8654977b041c2db85bb0b7a2ef44848a77021621c42db85bb0d8e07546a84bbd820e17e42dc85b70b7616f45de844108ca1b1c51788e90a62042c51a885303aa067c046841f07fa28525dec5b90b762ef45384d59840a153c27a48d3892a0e4c22a42e1806e234a14fc29f05c134c62dd85e7091217f268ec49f1821036e02580da8843153c21047b79a621edc68e44818a9a13e207fc0ff0901355e24b845a9aa70c2c35c4d518bf20662698c18b1a392616145821c926726141a389329a5f033c03a4d258622) (q (ReplayFast.packedGroup 6 0xaec5c38b3f020e2c6c4044263823e185c5c386ea82eb030419b8faf0ef5030619b807f011e063c04887e907b614ac3b381750532030412682630a8a07d42688cc709ed0306060870883d708a4123417583d601fc1ed808b1d8e15dc73340c181861d342b78c4c8123023c04880c10f8a1ed40e487d700fe023c29784651042206c26c837d182d03060c7808f0a6e030413282690e7e023c29b852b04ce07d403f832f049a1d3413182990aee15042c8833502ea0c4c36c4269811e14dc3cf4265811e14dc0c780c10a56030c05c82bb0f060a7413283d504c60cec0fa82670dd21d12133c54d18661ec2060c0c1011d09963dc808f00fe0c041a781bf0a5614dc0e4808904ca066e24c819a84cb030c0458027003204c4132856d0fa61bb40858aee84cb136436c8c170f4a0df43df41df8e121bb4396877102ea21020e4c345017210a20c7c08f031e1ed429584210f61063e047852f0a6e108441040c18a6e1bf2048c8270a6e1eca03fc0c30172063c4c08091166e049c3b583090f1e03040e482e10ffa2e3437487fb0e060aec58a807e8183024459b808f0aaa02440c7820909c502460c780910cda03020c9c11f18bd03060c7898104e2030424186fa818309c4047818f0326193c13382990d5a1e343dc86e101262604190808b04ca03042438485068616942d986cf05fe08a442181e0818309a40fa82651302030405c81df1aa60224367834f0f6e0cec0e082bc8d9f1d54126873c8d5b023c0c781931302193c13382990f761b8c049873b04c9193e08f861716321c9c3a787f31d89099e138818f13021e342418267067e1b52241c33f0df1099e35682710326063c4c0808f0116099c243848309361b3c049864f18220cfc5e083f88c9f02246b8834d0c9d1b3e19f87628c9f02243278d5e84cf064c3dd8093031e26043b580890e760cec133874f03ea1b92356c6e10d5a07d40c7898104e2022436786d70f22201c3b6824d06761d44372c30d16fd1b5e0c7809104e2023c35681f50d9e030405c81df01121bbc0e087870dae118c683815d02b60922367c08f0dfe1b9437d46ad84e2023c35686ff0df61b3c372ca530e091ab60c78193012209c406080b903be260404786e50dc21ab4377c71b09711b963de88070eda1b940498ce88d5b07043c286ad149d09c60c78091063e183c1ac82b70123064c0c78981011e030c05c8251171a09c415d86e9162a1bac29b87b307aa1e0c37e807f8116022403f829d01222cb21eac9810ec102461268e671bf6375c6b883d5035603d4048833d06763e8a375c79b0ef60cec3ab46e9861a0b1c421427184e20942368c49b0969094637a86ee8393063c170854d04121c420c9c08f03261ba42aa85490dd2063c04787a90a5e07243fc4193831e064c2fd848b0e2208241704193811e1b44045848309361baa0c7c089004e0064128818f032604c4380848d03351bae04584850b5e169404785d1018600ac773856f0a321bac29785371041078604781e10f5e14bc4084711811e0b843fe8c330a561fe2380c72504a2041c19b87008327023c59b8555166e0944083872503261c44271cb37011e31fc27187f883272cdc368808e831f094404780270032063c0c98131166e1b463fe85370f51064e12881d502421c8c047418f84a2041c047818f03aa064c090817f0fe6224c3e7418f84a2041c06080b9004e00640988b1d166e1b44392818f169e152c0ef860d091e2edc380c89d0ed5063e37187bb037e063c381425184a21f7c0478b370e021c8e38d81bf0e451c9e0448ae68e4712e43f1471b8f9a118c3f147018116121c26084828deb023c29a853710311bbe04787b50a621eba374c48b083e05fa368c08f068a15563fb85350f51094612887de89c714bc3d442518112065c12884e30aaa1b443988b310e021c6c5a786f5049a1c9a2aac089032e1ba42aa86e08d030ac43404555811e2cdc2aa87d30a5e1e922aac10b0aaa1fa2374c089032e31fc0fa86e9011e2cdc37787d516c223b2374c089032e2cdc370855502161edc18b864b0e91138e04481970dc22cdc128808f09c61c8c08586e88e4732c438d8701867e1c9a271c723166e023c27186e98fa214d43d244e389c61f92128cb370112065c04780c30e6e1c043ac85310e561ba412888148eb302240cb80c30e6a209c12886f08e6f2cdc044819701861cdc39a88270de21f5c128cb3104a2042c29d87588e6f2cdc0448197011e030c29587370ada1bb440f87d30e5a2cc4128853b0216272239bc08f0a6e1cdc39f47598ade272239fc3370ec11c9e39387188e6f023c29b8089032e1b6426c8b310e6e0b045988b371ab21cfc126870b0fa91cfe59b870b0dfd1cde3988d59049a1bd2311c70f1902188c3e243458a9a0d12380c08f0fae14c43e846d786121b5c3568b3086130c240bd46ad93021d7433686ad049a1e5a356c8950df519b6044854b1641188e0458089012635d46aa83db02ea1de21d8c08f0f5a14bc29a88051006082463f42518116022412883b11be6062c6ad455587622cc406180890a76272416f81f518fe15ca1d8c08b011209446cb4345892a0e4c09c4301811e1cd429b871e85c3023c3fe85310fed09c64b8817a83c3023c29a85270f6105fe060808b1a05023e047802b1dcd023e0bf827105c207840bf82710616) (ReplayFast.packedGroup 6 0x34ec081810116162c2415e84fb0a16351469e83eb835a07ec075802f066608741d8c18108260e8e23a83f11a8d0af62b9800a854b07346a24289801607ec13d8d3b029a009c011800501961a2433a80e70a0e34dc69f834d054a15d43678570829b008c01380050299002e0118027000a002c0a6c0cd0195002e6a78289074600bc0e68d451a8209ec69d850900ca34d404181fb035a3df47d58f77029a0af40058c748747106c20b8554851313ec6a78d35035a09ec69d81fb1a7a0874017828588363b9c6a2427b8746040c080802d16162c24115827b1a8a143c28b85b484f7008c0138005019616140138023000a032c0668b091616040c080802d04560a146a7841b09f634d404181fb04f61514347427b804e008c00280cb034608660738d3683f708640fd8d4f05061a020fdc21904f6008c0138005019634f413e8d3f051207ec2894289857215b2142c50d162d094e2578d4a84330a1469d41e9829634da003c6791e721a9c31283ad000e01e20dbc28904a504de0a68d32801701d400383ac800b002c69f8005076231d2005c00518ea35340db800b0aee353c09b82191a7609fc6a082191a76032411e8d3903c6072c27d8570826f06846a0814d026e34ca0dbc5750017086469d800518ea35341978d3903c60f7c69b800b0d0e18a2005c2191a7609fc7d881cb09f614141db8d44800b353410c8d3b0016035469b81b71a6634d417985ab03d2195c0f880051e4218ac35684fb13090dc62c1842a80170dc410c8d3b03420fac6a28505078a0a2c00543eb8946351c3528d4b06e20fac336cff90c710fae04382191a763eac3484371817a02bc3528d4b083210546a28d4706e219b41e58d4307fe34041f584288cdb02bc3528d4b0832351433688868d4b086469d81a10d4919b679c82191a7619b4367c4fb1a1234f2336c0af043234ec0d0866d1a961a960dd8fe91a6519b620a89b71a8d086610c86808c5b036406b8d3707be31d210ccd41046e08bc63a8d390d9e18b47a8866d1a6606dc69b82191a7919b66a082370cda352c3528f4715c609ba352c6250d9e1a92327c2830c9d1b3e6a6868101ae1b147d38d43078a1a0c6a246ad80f20f2c1e28d43076a35122d5c1b70b5634ca336c1b90cd91a963118c748cdb19b469b46818cd634fa336c66b053d16ae2d58d34853f34fc63a834d0502035416a8d39053e096e12d8d3c8cd708cc6a0464f8aee0a9231cc6831a850f5e151800507ad188e11b8d408bcb0f2c2c8c1cd06d2350a10fc27b052234ec0f382f30cd6087a0fdc1fb0b0b039463a41fb83ca07d428a8d451a9a13ec066803b078a01d437b86271a8e03a42f28d3f04b607ec65286388aab351c4db8d448a8b0f146a645139a8208bc69c41378cea07c4571813680270cbc69c40118022004c09b8f2f0395138e35186a503e23c8409b800f039509c624182710297052c6a0448382a23502142c2851a7909c61768d4916162c241388c7502e20be417d82f71a76120c6a283751dcd120e05780b5078634f40f38313042d11366a082f91a75103e2078ada889714146a643df82be35021eacd3f076308fc6a042a184b60a821d1c2f91a810db62518d44843b02146394001843a03e479c800107ad0d3e284841b1eee3ec41d6801300bd0cd60418d34865f08f46a043139e72221a180c4c109590b867d38c7485af223c69942d5845e3502162cd41057b05340a88c750786352214ec05f1a8909c60a68d4084d31edc5ac426784ce24c41a3898284cf0d0c19f892084cb24cc1a1833f1245098e4f5884f0216239212ac2550f6e367212ac34d0f6e36aa128cc7118ae14245f441ef80ba0e8a0f0c05b0261077e0ef85010a0a316a0efcbed09fe2f820e4c0571aa1063e263830482f70384205842682eb0e14569416d89ce2882060c343173d02463038584811f32d4173408b88e2129a03fc031074100860108091011e174400b808b0a8e01fc00c80c104120c847678c7f09ea0df40bd85b105ce041c09380c7083e0ec476f874703821b6a060c0c1011e008404885d1068a107c53c40c1811e022c0c780c102f60d0c3a1852f0ea503060c7807f011e00840488337003200ac3fa839d18fe07d45a085470172009c0148b1505aa3b9c0b685a5018231bc2a981c905be156c0ba810708be0ee20e4c717068e1c62060c22d0a2603020b6c4d90b722f7c2da822f04621134225816c831f008401581ef011e022c01080910ba2005c340807f02f61aac0c7852f03be207a0c7c33f0ec105ee1b6808e8183162430684268117024401085470b72030c30784a916822ef465885fd0ae61fd420283048043023c3f2853501821bf43f28021011e14d43c180190052030404582d704221f940fc808f0a6a024415b81e11a4a192c3a1408b8042023c3f28535012207843c1871f061205ec18f8895056e08a40a982468043006401480c1031e0844047807f0fca14d4293808b03c21bf438f8a8103f21ecc3a182db05be13b418b822905860b140238e2f1c6238e414283df0041063e4c0808f01821f9429a802b03c21bf43b087b3049a135419d85530e8608a463740c1818202420bacfaf1a3a1db2060c2b104a90246128807f011e030c05c808b011207240c7809107e603043eb88270e1e10bc1ed83370c4632043788d7504c61cd40ba82611cce))) (q (ReplayFast.packedGroup 6 0x3bcc026404f80d2013a13ec2d3140109ee1b4837308b509c602c8efa82f303440bc425b8356345a12bc527149504ae2a6839303a22ffc2d784dd1aae04ac41142538b722d7a10fc31b0bc10876304855884330c5448b42178aba15e2109c471065a16620fdc5b917f107b633f87f480df16ec03741e987261fd2009c60f002501fe02e807f0421079e0f38ac30ac22b120f3c5570aba2b020f1c08100c2033c61341db892a11520e5c4cb0609071e1998e4283630c3c35c418183ce18fa0a6c2e30b4e14e20a5c22d0b1104160ed8104826f35942754133870e1122082c2b506bd040e0d281c481f3016c34940f781de191a075c41515d5023e190848f024e115c2d98435086e023a070c54b1a61033602980a281770c3c78040b593a624b2001c003075202d429a852f156d02d61d48abf09ca0ea466a40af8642276a037c60d138501b64078aae80cb10d40eb406389ee16c4174405f858e0c3409182e6806b080c6a9401385660d62008c54b0aa210a2005c5f50be61044003c0e10141001614985830575000e1788663064a2952000c0111a7e000413e8d3c8003001c07380030002351c005836c8003000469980af082a0012005c0011a66001c057841901ce00160098d4a800709ec0058d3b066a004469f80011a66001c06680af18ea01847a18035000600f401d8fa31a8634e41768004801700046998007066a002c0d282188017004469f80011a6602bc2298c74800b07b400380bf017602e40578c75001608ac27d8033134a0da46a38d4507663532000c00b000a050422680011a8a112c0088d3f04fe02bc63a80011a8a002c002814104e2001c06682c507c5004607480068003120c0058005028209c41768007019a02bc63a8b0b1612039c0748d3702e234fc17c82fb05ee34ec64c827f034e13ec000400780c6017c6a28007002234ec13f80af18ea18b40308d4d1a7a021413d8f7d043a3eac27d86c50b21018e00380111a7609fc31680af18ea0194005800504e2050202fc007002234ec0578c750c5a353428283c51a7a0c4c684401180be34f414a8d4f000e18b40578c751a9a15dc16a8d390a22004429d86871a8e3eac65286c51a85017e0368d4d000a018a008c27d0541001e69f8d4d0206001c01080050a0214146a78d4505263272003c0af18ea001c035806d00de004469d8d45078a350411c8d3903c600ec03a86250d3a3ce40e580b5075d001e02f8021015e31d400280eb01ee34ec28e80cb1a7a001c6848f390c4a19b207bc021000a238a075c10300be353c01080af18ea001414680cb1a7a001c6848f390c4a03ac6a2841b01ed03ae0578c750bca03aa07bc3c507c5017e010805e81d70b84057c3d5065e02bc6a78d3903d2353431681e304b619f2057cd4d004201a40728005019618b414c83df1a6e0a5469d8d3d069a0cbc69c824107a6084c07b82f3026d019669981b105ad004669980210c5a34fc0028071000e187c6a283c5015e02ac056850700da34ec282801109c60eb2003cc750c5a34fc05782930522353c69d8d3d0a0234240328d45078a001a032cc7501aa34dc0a58d330c5a34fc1488d3b05e60a4c6a785011a7a342479c86250cea07c40558135000601e41e5863880c70084065402383522bfa009c005095a04cc342400b9a6a002c0098d4f0046009c02fc005005b0a4c283400b9a7e18b40168d3b001634cc0d581c71a8a07ec07580051a7a0bcc199806504ae060420c847504a5004e0168d3b001634cc0098d3f0c5a0bcc07c40138026071c6a2802d1a7614240058d33043e34f2009c14d038e351420d802d1a76002c69981ab0106018c0fd88bf1e42041469f801300be0f5c63a4105801634cc0168d3b1a82071c6a2841b035607ec0418063117e3c842848239179e34e207cc1c71a8a106c0058d33035607ec041802d1a76142407c402d804e001401680cd0c5a238c69f402d842e04140058d330356020c0e38d4503f600b46a78d41046e353463a84ff131100b6041800b1a6606ac0fd8063042e041431d81f101d600b414a822b05da04d2082c1c71a8a002c0118027005a001420d84191a9e352c14a822b01960b4c082843b1995095e0058d33010606ac07581fb1f45085e0e3800b0046009c0028217052a032c07380e901ca0a7c69b42178dba2ca428c85af020907a63118d3a838f00bc77341038cd634ea032c65f1f62079c1798216801700bc08182a5001607a46a782951a7634f40f381fb00ca112c0e54065801607a46a782951a76019469a8d3d06660a4c69f862d04f6020c0fd80eb005e19c47d88f3707623df2081c00b03d2353c14a8d3b1a7a079c1498d3f0c5a34d4081810103f62c2c58484fb0a1635141f581c7039507a600581e91a7e0a4469e8d3b04ae19c414284fb1a110a1612b8671001607a469f82911a7634f40f3829d005e073212bcd35001607a469f8d3d06660a4469d81e704f607ec075802f1f1a3cdc12b81810a760e8a0f4c1e91a8a0a1469d800b005e089c0e641e9851231d40308d350c5a09ec04181fb083622fc7a882bd069a07a215ec62d0c9e3532144cd35050a34ec69e833307be34dc1a6862d042608c469c40138c5a14245ea8012850b00bc142862d04f6019469a808303f63df40178ee71a8a0b141a7427b835a34d2005c2890cc2002c0a68d3504f6) (q (ReplayFast.packedGroup 6 0x215442e885b03ba34b43974255855630aa0c7c271084209c463f8209112e1744138818f18fe07d43fa837d002e01ec363841f05720bcc4318ad314ad063e0c7807b057a119412a42bd84e21fd4155c37d0b15063e1388c7f03ea01ec0c782ab04120ae649d864b11cd0aae13885d1002e31fc104818f00f6214c474871d1279063e13887f50a8e16e40c782ab00f6254c1a389a2855709c421082710fea151c2dc82ab031f1484202818f19610aae13884a90aa609c42e880170fea0df42328c7f041201ec76282ab120a1b0441e42ab85560ae444186c110590ae612684430b1e1502155c2bd089109c603d85d104e20e8c29a853712e60aac762427180f6225c13882ab8a6a119453842718ba21b1c5de82559a2a09061a1893c844b271429789968437228429788aa82770e3c60b40a989b22f7c1b48c3e80fb01f4478852f1225018e104806280fb14ac481407b80fa01ec2958537146101f603d80a900fa14bc51a407d81522a8a03dc0a900fa0084626869500f6032c14985cf04522f7c26c8021062e04ec12081ff06d2305c21441ff841607fc01941ed98662f9c1058032827f0f4c09f4063804213dc03184db09ba04720e7c695085504fe09283528037006c1cc813f0a1902a603e821b0152151c0e8829700422f9c1e985bf039e21141dc41cf8042049209fc1d10b72008427985af0b52168c13840a98ba201f400b854705ae01f410d85d1002e07b420f81cf041618342a380a9027e16241688bbd0ae6032411282ab1dea0acc3c086bb048e052444b8d1504aa214c297846510c90aae27985b10b4622ea09fc07d0416151c1688021045a08ec11c8417027e2ffc159813c827f16c42d183f1027e0c0a0e7c07d043607b420f860d0a8e13e40638051039e16246948242839f01f42a382ab057213e410d85d1002e107c063805105a20acc01080cb062e04f609e81ce83db173c3fa84d9045207b41c78c3e839f073c0b342d197ce008418582c704123b3c27a82e709b604741cb421b80fa151c5f380210a22074414b83d3024a0b4410d80328a23174453c450f947e2164511872911dd09d623289ce80ab015413a430f83a2008427985af09ba0c3a286c02109f213d41cc83f0881f16e401083f1081e2ffa285c3931372234a283c02103a20e4c1b884f309ba04921f2c3b707ca35f2243c4d70582116e2e08a470b2a0b7422f842d199101f603e852f08b628ba03ec45b00fa2a7222dc07d0a4e14d451842fd890e17f2097c60f1722162208ec12f023909c6138845a851b2374470407d80fa0a320f5c4670a6a2a4a03ec3170452173c01088bb05fa0b8409e85670196105c03e81ea85a703a415d411d823a00ca09dc2d3027513ae11081fd0489017e103805e89c70c9c48b424f864e093a21cc49912690e8e1d18b53087228ba26ac71d11e50abe15783570181120e0ee8848889b2bec42843a99456127c516419b813e066a1d1c94307463c1a157c2af12960d1c4cc42af855e0ea41a3844c88a7245c47c444d8746250a060c0c1125203041a38978889723bc54088a6811f11b4047404f824e013a157cb710bad0a9e15382af019510ee2768334887314c451a422387a6088c61f43a987522662032c5af00c910de24b812103aa06621a8ca3d06a22cf218ac7a706290c363d3830c85f71e9c17d430f8f4e0c3a138c7a704e104963d3812482571e9c09544178f4e186a047c7a7011d103e3d3840e805b1e9c01643f18f4e22421f5c7a71ec90dbe3d3836e87c71e9c35b43df8f4e26921eec7a712150f5e3d3890c825b1e9c09642d18f4e0b421eac7a711ad032e3d380ca80671e9c01943d38f4e16321d9caad12790ec64c88998875f1b3451e43a9932614c44cb43a3929214c44a5438994520e24524438d927a23a4429871d1439076e1c681da82331e9c0948118872b0d8c1c5420d841a153c4c54309863e093a166c56109a90b26244897a82eb027c2a88278823f153c40540dd815601d2035c11f0591013e19385bb139620bc1ca83090b6616b42d382cd08be11b406e8cb5009e01ac3f0884d02cd037606e835702ea0a3614685310a6e28ba146ca9f0a6a28d20bac0dd072a11bc1ab8175051a14cc555428d872a11bc51b4175872a11bc55040dd872a11bc1d18aa1139616cc146882f040e0c9c5c480dd072a11bc43888b3146e05d453143a3905e081c1938b89139616cc14680dd1e020e8c2e1895f127a253c4458175106d0e8e2ea8394820b0c9c0824309824e0c221cac127139616cc22b849506a61094182c3051961037609380dc86e315341ee436d892e11721a7c9cd0a66266219aca51157a0e54562432f8b761b1c63343258be20d7a042c0850102021c6ba43158b1a116a189c06708363de2187c12508b10c362f385b505f710ec21c803285f309fc4d082ec85ef02f421542f388ca22a2178cea5144a3952176c03901aa18f2174c0e908550b862d385b10a350b5e10282b115ee0b563b48278858b00bc00f8130857b232c419810b12350ace77a81e085170e0c23084490972062c1fe428785160a1c7214125822e04940194179834605e2152c1a313550a861f38772853f035c7d3429d81d20dc2070c60f01c105ee25d817a800b03a4002428d892a3302144c08916710a1601b8d2e84ff061434640698b4216a42b4851f0bce) (ReplayFast.packedGroup 6 0x149c00d805500f617441578a4512860afc08b8a170b923124216875f1471045e5f582f2813b006c02a801d00f6251452588a710b20afc0968547013a286408b845f05ba041c4c38a3b061e0f6c1be8a4c822f006c00e807b1d8a251204ec07b003a006c070812c803714bc29b801d1546015404e843700aa027424b801d004207ac2a381d1003604ac08b845f17ce0f7208bc49700360744297807b00422f9c019811b19ae0c541be8ec512ea25446228966813b0274111807c813b015403e809d0a8e123c00d8270813b01f4297801d01c202741e3846710ea22d45698a64813b015403e801d1d8a0272070c5470a0e015204ec54703a214bc03d8021107625d4446829717ce00cc08b850712a2024c56983f906fa0f6c164896680fb007429a852f1539015600e807b0ba203840ba8055074601f40ce8275040a063c12a809d055a09e4295834313b109e600e819d044b0d0c4eb409d8a9e02720c7c01d0e3a067202ac17501c200742e88055044a063c5118527002e2882112c54b00f6174400b82af13c2167c19c418f8ba2005c00e807b0ba216fc0c7852712860ebc762418f924a28fa02ac0e102ea007402a8a230a4e088c510405581c201540c742238a960b5a02ac60d0a960074158841f0b122efc02a8272831f03842a58175003a143c29382b104460d420bac01d0a6e14bc55180e1003a1744112818f02e908962a5852f0a6a09e411282d714f909e62a5852f0a6a0b5c48742258a960b5c232852f0a6a23b443b41758a9614bc29a8a7d0562081404ec17504f20274063418f802e11940c742238da6081416a421b946214ac51a412d928a112c52140e1866e04b4070822311d20074112819d04360afc13a870b04aa138c146852b06762762146c33b13ad095642c852b10b908962e9807b0ba20abc00b8225131a0d1c49d4225855607d457b8d1306fa1344358843f05b21652111c0e104a9086e112852b1329067603d89450a562522070c12d003a01ec29b852f01c211941e3821b13522564541841f14b22b4c432833b198a27a2096c01d00f6174409682af051a229447c83b1033a088c19d88eb198a09d43e184630a5628fa111c24d0ba21a8403d88f9057e1134287870b0a56135c19d8a270a82088c475428d825a0956762825484eb288c2958a2684ab007403d8a471289088e2a984a8825b0074297827501c314bc00e807b01c223442978537003a01ec762895912ee156c2c581f506fa2bda070c52f0a6a01ec762896e803b0074210807b01c204762e88337055d0076070801d00f6174414683a3023a088c104812c8447088c00e82d10239088e07085d100f6007408e8497051a0e8c26c8b7111d2176422f895d17ae048421a836d0732088a08ec01d06a60b9c08e80e1051a174400e807b074630dc15e85c30bb20d0c310412d804204b4615411d803a095400e80e100f6174414683a3023a0d4e1a9838d01c20c0e0fa8302871b038400e807b0ba20a341d184d9185630cc1cc83910bf623a41118bd686a70074070807b0ba20a341d18c37057b251c44488351272024c1fc83d107b62cd449f428d851a31fc10480e1003a0a3461b8c7f03ea1fd41be85d1002e0c0c03d82bc8607192c47442bd911220d45698938851b0af400e828d05cf0084047428d85ce038403d893d05e601ec07082e7051a24f2173cbbd057b038403d85d1055e007444b8357057a0bcc77c82e685e70d0c4ea42e781c20a361a1889915020a3215ec07b12b9038629a853701c20af42108a9e857b0af400e82d101c2007429a8537112e2a7c61b83c714c222c4569886e844700842d2822285a311b409082e706d90af60708537057a225a057c209015d047601080630c863c241c882cb02390af62338a98857308245b14255892e04840eec1d3033103860ee8421003a16ec0ee8255091e183460580e100f614d413340e1803a123c2a585bb01c22ebc5c7804c84ab077421081ea83bb007412a81dd0fea0e642a3827183a200845f3813e84ab077400e84d91836225c23385d10fea0df400b88ad10d62b4c52e41eb83d601ec29a8ec5160e25a20eec01d031e077421b81ea83bb14d40c783c703d622bc20f853514be2b4c436418f9d8a14d403d895e803b09c4210827103ba082405781dd003a063c13884d9192e0824619854d14260df412a88a083bb00740c7807b1276239c4fd801d031e2284473807b12760afc2e18271185630cc1be85fb0a9a077415e82b905ba041c17342bd9276170c16885d883bb0df447388a103ba138c15cca1304ab2b4c42841dd9426176416e8ad307fa1134083808d1771063e0c7801d0a6e29d200ec1dd04e208240ee832104e230ac619854d1dea00742fd837d05c60bac2d9810700b6112422383df085e121466f41dd857223a412a827103ba0ae415e807b05a224f415f864b05ba07d40838c2b05cf075432d86c285a3174447c88eb066e0cec1d84255857201ec12a88cc857b01ec1c642b9857201ec0c7853708ca235215cc46504ab09c42ad81f504a9077644b82710ba2077415c82bd09c61a8215ec9fb05790ae603d82b8857b30ac61985fb0a9a0df43588107191d0ae62e8832708a5077644b818f04e201ec2e881dd049e1a820eec46503ba07d4155c6e70c9620d20eec46508c6117c6158c3306fa17cc2fd86b10b26)))) (q (q (ReplayFast.packedGroup 6 0x2b3455685cd174606c4083812903ea07f406f8193003614f42b4845f009e00d405a8445085e333c653806c806b129c75280551d45002e013832316b6018c2de8133006a0b1c2e6806b024e017c08a8a850a7a17ac2fa815b01f20464005406b804e02ec09940279302009a027c49905f60f9c24240278516013c099830b0406018c13b810700d607f4103841f0d8e009c062406b84ee041c145804f02660b1c185820300c601ac3638115024603140ee8221041a168c0f940c5843629da035c41f00c5013e101804f026600d414681f50412046c19f89c71382194c4e6400b8be6002c09c80c480c701ac190861700c5037e2e6821c80d72604190806300d617345ad80df058e16f414681fd040e19040a685f5150905360bf82fb037a0c32035c2030642018c01a814d0dd20a340fa8275045601aa0a6c0df024e09c206fc32100c6037c55686410849037e1908063006a080c14682090512053406f8a370a5221f45358ad311850a361908d5300c50a2e09382768513053451b838514c509de1908f0100c509d6132838880d7299c43c88bd149e01ac55e4271886609c208dca11140a046c505426798ba014c0034255883e11ca106c2c705fd080e099807b1e0d06f61bc8484829b2af45338ab918922ac2099c32100c5046e507857b113d03161bb803280d7270412688bc80c7018c03580c481bf2e745d48ac0818b013c03e40b58f121e8a045c5e717c501f605a834713a625fa031c98100c6281c2d88d5900c6281c2d3807d0a7a018c503811b041a018c06285511712281c165820300fa04cc013856b02ae056c0a3808b05de09dc12281bd05110316031820300fa083406280df0299031603182031712281c03e820d0556080c06280df8be6037a099c47104a9046e1658b890406056c08d40e18aae2a2206fc0df04e501f6031804f04062d8c5c48107055e099c03e80e102650996146829714fd08ae2768aa880c7018c568828a81c32474232807c818310ec277407d92560cfc1a1891a80c7013c13a828b16b6038403e86491dfe152422f85a10b4e172c3a589bb05c6122c08381f50182018c5888a8a818308ac060407d809e0a2c5ad8267009e0304027828b00fa15ac15081f504c908361038af280fb0a2c5ad829101c2117c15c81fd040e009c106807d09690a4613a828b009e038414882b903ea0304132cc9b04c90ae6145827501c20a4417582e30557056c165811a85232d6c2e580c50eee0a440fe820707c6009c26f82ab001619540e787aa8557137c7798c628523013c175815b0492091414882d281c30a2c2128eff0b962d6c13a804f01c1046e124811b0489038607080c085430b8c2d3853c804f0774150802707c50a5e1c1838714cd0a361c2838714b50a2e0278279815e247213ac04f024e0b942d985a7015e247423784570bea14e2138c4890c2a121212bc53b066908962f382fc81c3099c132822509a613a434d838701c2253419d89dc84ab18240a6422b84ca2b24112c2650a52099a05ec0c9017a0aea10dcbbb08890776150848b02fe00ca02ac1dd043601542928c06843701542928a92841b25a41a389bc83d703a42c38428831f113c212409b813612fc61081ea821f03b40878cfe809f013c0c7419d833a14042828e96833b393427f8e56831f0d5c0ce818f03f702bc554418f863a06743058b9316b60d6414c8a33031e2a9a0cec0af033907de2e788ba83d712fc64941dd99422a620cec309033907460018ea4833b0c7c0ce8aab08e61b1c0e785571d3d067618f85650c160c7c0ce85a705ca055c174835e833b182c18f8558832f061c700418f8afe14cc2968ab482eb0e1c0b7c71509d103162e580c48277179c24681fa825f11cc728412d811209da095c0ef0301030e05c80c30575047612682cc82370a441154119861613aa08bc3d5020b136c09d40fb835e1292079c38307ed013e18e82b9009d03861c38385133502be00a8f06813b077424c81d3032e029446d8104811f1534285408582e203ec0b7407d980e2a4a031c9a712ae0cec4f34055951a127c54a4045856e09241238099052a04ba00ecb0d033d006e00e820703fa006a00ec2e305d604a41eb401b82320f5c1724015803a14ac00a801b1469007600a801d1461005600e801b0ba2000c00a804506420832022c01d003600542e88003015e14dc00d852f003a23042e88003002a008443d8055156601140478a82808b14dc00d852f003a00542e88003008a29a42328ad680ab14dc297804514d20a2c5698a8306fa018a022c53700f614bc4bb820909020e4c54b8a828037005402280210035011604e8015004201f400dc2091a2616c41b740158036007410d8015003623a200ac01b00aa16ec00e807b0ba2005424b8045002e0abc0428a7b01c20afc11284d708b5038603d89430a4e2512022c01b00f6005402a80e1092e0cdc00e8045128e2514243891881c3015400a84970036007403d8085025a149c4a182bf0b9210b45eb4015802a088c00d809d80f60472042c01d04ae2912022cbd70b5e192c0fa8d12802b006c519801b01c2046c15f8055022e151c0e8809d0b8210f476282dd0b92117c08380f3085a0bd4325898708b201141f4837d1732021450a88a303ee00541fd847a802b0f6c1ec84310029046e03d801b127903860708117813a) (q (ReplayFast.packedGroup 6 0x10c6d1818501de394404a867319c202960528e4a8287010c6d183f3080204ee1aa8d6c81f7010c6d1865f038e0d22058c05b1c9102961b580510cb902560218da301aa03dc72586831d96393423a83c3054901ae23a8eca80b703640e140538086368c01f80810832019c25881af0312014c72884cb1c2a03440bc80950cee199c79b83490496390a029c0431b4603bc20c80fb08ea3b2c7258941192a19ca021c0b11c9a3b9c0588e4d014a014c021806b06e626fc02d41139ca203d61e38e54819b00f450d40b180a6394405282071c95029600386831c9a014c04bc2011ca1016e00582c480af1da46b6405380d6014c02b80971c96016c22883690caa0e5c248854d0235025e035815b19c2015c6b68037019e132c25e8e151ca6025c7278df9030e04ea04bc4a300a5015e03581330086033460f855117b22f6c22740539c9a056c0f08ce08087015c72580431ada064470a8df9034601ac0c184b100a6338406a81fc80a7010c6b68df900a6060c035813317b22f6c0a28dd1012e02940588428812f03d42588bd917b610042068e4f1da6394c23c841501f5015e02180571ad9010e6fc80431c2a025c670806b096205e43348fab1eb60a14089814d1ca1044e03584bd1ca6051c6e880f504dd010e0218e4b030601ac6fc811303561304729825b0ca23cdc687847508f23b2c727409780d6025c0c184b1028a054c6e88e15020607fc334404380d6010c04bc0d1012d010e03580431ca2083c6e8815b030612c467084cb1c2a050c081420f8086086a0fec1c5028707f43344043808637441078df900d612c41e482850c5617fc0bc81431c29083e0a28ce0812f075470a404380d6245c0218183041e1a8c31b821f012e39341f983f510ae393a10fc3630776010c25889410756394c059841b0982395c70a809504b20014724825d1c8507fe7ad81fe843b0a1406786b48437051c72842198d46083e0f881fe8227050c6e8406b80d6056c67081131c9606f400341fd9f563fe472a406b80d607f43638e5083fb04cc0fe41ed87e6109a089c1131c9a07b4101c2031ca107f6048842a83db056c67081131c9a078672a812f878a001a089c05b00d62f645ed8655022607841da84d901fa172c363812e83c3002c0f0411383fa044c035805b0caa0da41ce854d03da0732106c485094d01ae0358133084d0826130805483ff096c6fc406b87e601ac0ab81ff1c29081e1dd800680d701ac7738e511c9a080e0038201878239520ffc43d02b611446708e4b037a035401e80750c4e17b41ca838b1c9a0d8477341fd804239520fbc18b0d6612aa0f9c1a503bb053c6e841db99c239340ebc3c51ca906f61e58e54829b0f3472a413381ca03a4123412d96ae2d542fe4117862204ca04fc10503fe045a006c00d013e12642a78205025a1fb40a6400d871e136c00641b19a3217f20c9c5691ce504860b5805780ae022420487690cb6044c090839b07e2356209dc36507ea03ac656809682730e9c09c82350476067471d8e550c063a9209ccd0d09fe342a08fc475094d01a60c38d80800f064c0d889d1027228bc034879303ea06f403481b113a20adc09c8a2f023e04ec3c9820b000e228c1888aad146e01ec5c1413b823e01a409c8223145d047e0d889d100d204e451781db002d01a60348a31146a157408f88a314660cdc26b839f131d047e0eb81dd0362274409c8a2f0276047c2f4898f04320d1c49e413b836227440eb860b027228bc0ee813b00d228c451a83a917e1075e51a81d7146d07760ee8a1d00d228c451a81f30fce28da0f9c1b1182627420eec853146a042c0d889d100d228c45a6893d0fce2ff451b41d780d21f9c51841b1867e075c4c741398362263c19f8069190e28c44e8813900d228c430581db146a194c0fc83290f32228a0edc06906522ab402241b183b6228c0fc81b103790116022856502c232420edc1d713a202bc3648a3683af1aac12041b180d228c40578a37155a194c51a41399f9228da034c0690272100c4e8413982720cfc4c74139827209020c9c00b11d104e610f806980d204e451a8a2f176628da09cc1b1080627441a183b280d3002c47481db0b9e13642dc8193027208a40eb806912aa02a41ba8c2b059e07d47d7898e83b724f40ed84d909ea02bc51b85cb1915076e0058302837b192c49e4193832606c60578a368327100c4e8819303ea09042e58817063208a4122851b029e1d020c9c5cb001623a4325893d102e08a4170830682330cb408c417f80ce021c2098f7c82d30c9c506405980b209220a6c2010066083c08b413f891e11b409f83d307221152092cabb024904e62e787f5045202a2092c105024a0dc2099cc4d02660aa42b74133845213642e785b9189a01a413e89551a4207fc1b48b9109e504a62968216824f17342ac85f3174230cc2f584d90b6e08a45ef827d06d207fa091c21116ba2f2208dc4a30d06104208cc46f0ad50456237881680b3016410840f9803200ac1d08138819303242b940c5968a241205dcd0b00aa360205bc2330a3502d621680b68127024c1ed8d8c80270c9c009406d856e3492035c43503b5018e2db832e80bf0acc0b4405588ee1a2a027c60d044900d64da834712c9009e0748426803714cc0ba400b801604cc163822903ed002e013832316b6018c00584990266) (ReplayFast.packedGroup 6 0xe602b8e4b009606f4670400f8086368c0258ce1007201e40298e4f001e015c72583650c4a18640758df8801f003c773801f00ae392c0298e4f02662f645ed83f307ea01ec6b640578d06003a025c0091c2a058400786830096010c6d18e511c9611040298e4f06ca011c0998e5513ca0f1c02b8d6d07ea0e2c34c80770cf637e202bc2151a3e0054514404b8086368c7288e4b0882014c7278365008e002470a8133030605240ea8dd1084e03b41f9810d0c9a184c72a83c70715003e0048e15001e05247268ce103ae010c6d1803900a6393c0b98e4c801f003c6e880531c9e393410c8937001238540b08096801f374472680531c9e010c6d18ce10072076c00789368023394c0dc8300801f1a8c35381f10c5e037467f400980ae0a1c0078e4b0012014c72780431b4600446b680d107ea0d5431a86311eb6008c25580f68023015c143800f001206a40298e4f0086368c0088e4d00b605fc03a8f5b00d50046025843d0022015a03ac287001206a40298e4f00b605fc7bb8936802304cc5ec8bdb1dce007c008807b081601d203dc011084e10a447d80a280231034008899e80eb113c2fe842b0c0e11ca025c0431b46003c72580470012014c7278df901de061423c804b021901ae5ca814f0289016e02b800f1c96014c7278009082a010c6d180d519c2053c6e88e5501da0ef404a4057801e01d2025cc5504fd003e02b8dd10086368c2558f5b0cd2003c02580ad020612c409981471ada1024213404b8012015c6e880431b4603b40298e4f082a06a40df808717b22f6c56f85df01a203547248d6d19c2012c204865b024209b4158818e80af001c02b8ce1034a395202bc1a3029e080a007c0431b46060c0c580568013394c03580531c9e00242098e4d001e39440218da30d06392c220805b03760edc773856b005e2f1c72a8a2900f6050202dc043037e05aa007ce510d0603d4725400980d63944004800f014a392a007c06b1ca203d4004c0091cae016c0408287001d020603580671c9a39440218da30d063b9c7258bc708821e8202dce5300d606fc02180d101b235b47248089005a06ec0b5400f8012395c0218da30166069c0298e4f010e0a8c332867700b612c414e8e488013069c0298e4f010e010c6d18553051e0024725800f1ada00fc068818b015602043418e4d00ce0d9c189877502721994058408180c20202055c0091c9601ac72880a58d06080472640819e82286a007c0091c96394c0998bd917b6196c20480111da6109a004c28f034e01ac72880531c9e021c0218da306fa11040408ce1001e00240528d6d015603341f9821506da1e82066c0531c9e0d940218da3008e0e2c34c8077021a02ce0c28df8815701ac08940a587ea30ea007c06b1ca203d40298e4f010e01ac72881a7051e020467080431b4611041be8e53001e034406c8d6d1c92012c1368e55047605ec71784f908ba05b2007c0531c9e021c0d3828f010233841b280431b4611040238f7d1fa2187434b8f8d07160fcc1fa8d6d042a036c0c182590ce6003c0db8e42810301841e480d51e82033203ace511c9639541e3800680d701d4729806b1c9a02040528e4a8103394c25e8133084e01d40358e4d081235b4040814f02a502060eb8ce080eb394c0218da3026602040558ce10072035403a86270c6612f421383f3081204ea055c1330102053c25e8427081202ca040c0531c9e01ac7268367082602ac1d684bd0102035406c8e49053a04e2040c0531c9e01ac726841306ce392c25e80810cce194431380431b46011c033808700ea33840f98fd1029e374407681351bf20d047d440b382a635b2055c0531c9e01ac726836708261a7c25e808196ea014c7278133084e0fcc08f83e080d7010c09984bd084e10ac77383b7094e122c13d814d08e5014e25180b31ada02ac70a80431b46062c0408e4b008e01ac02983f3028633845ca821c8167100405940f780c237440a78ce0816702ac70a806b0946014a055c06b015635b420081ca8157020403581610156128c5ca40ab808601ac0408da31bf206240b08ce11c96011c10e83f302f102961de8e54812b09bc32c86a70d51020603584a3032101ae0358d6d080216044d98e4b0086368c6fc80ef00d635b472881330146060c339864502ee025470a83ed08ea05f405581ab0c8e020204ac0431b4639446fc80ef0ce6187407d40819ba20524670406b9bf201ac70a80fb0c3a0252035ce510086368c0408ce1019e128c72683c3050a37e40c480f7030e01ac72540818946010c0528e4d1ca205246e883bb1c9a0d8c0218da30882019c0df803f010203b40d681af17a602cc08785e30586390c0f282da835f11043518601096e11a20d6c1b31dd225020d2c3c503471a0c726419187fe014c0e58e14830f010c6d1818901de18940bb81ad02f905e60218da31bf2062467080ef09462e54142862502ee06b40be847507d9054e0a38dd0829b181c5b74147834a010c6d180d1026612ac0fb8651096218cc0f683548287050c31a8f5b1bf2096c0ee414589563742029ce4d037e010c6d18df901de06140d1805319c200e406a81450cd2199c7d58f3700ea05f40358b94828b06fc726805319c203540218da31bf2068c0c28133038a12c421340539bf2010c099891f084e394c26280531ada012c0cc80a2812b))) (q (q (ReplayFast.packedGroup 6 0x4c41b083b709f617c428a8be9025a2e5c0958c02814302642fb84a30bf202c408d81c91dce00bc04686bd04d600f42dd801f0b7a04c41b083b709f602cc5fb8b4b17161454077818117b9023604c85f70bf202c408d8ee7011a16e42de8031014102ce04c85f90bee02c408d81c9094630f404685b90b6e312c059822d188e02845fb82b104ad02ce04c83b70b36165c28d40b1980a00842db82b1015b02bc45940ab9846102458f40998042001c2dc85bb00660e6c1f980990812015459740998b7216ec1cd83f30042001c1e2840900aa2c92019c071005b026c0194021800e16e42cd85970b7616f412c8021006208ec5d5822d187e0734026402184b2008404480991dce1a0c1db801f01422b1c57680070b6e16ec58083c715f211cc67d802d064e2ba2050c0991dce007c1db868301d2001c2db85bb007a029c0528473097a132c05583cb165e31ac0508bb4815716ec2db8007014e029423984cb097a03a45918ba7188602860508cfb0352060c630802c814f0f3450f40a59882028e1e58c66807b00f401d8bc28133022400380990cb60136026809b81360dfc578409b877a0f145764099965e2c941e28ac6811308d411f80890b2e166c28f85b90b6e02646184089846a166c2cb83b716f2146a015cb01005308fc6184021811a001c2fc85b90b36165c2db85bb0bee00ac1cd811b004200a41e28089046a147c04cc003002a2a942c181de81132b8412f8ad88057023400385f90bee026c015811b00420ef4014402b8b7216dc2dd8275002a00a65e8825f180500865e2825f17f500662dc85bb0b7a00a400c802b01120e8404c82110042028c04d8b22814716ec2dc85f70bf203e42db80af04e9026e5e1825f17ed008604c85bb0b72008400387070e1a2eb437f40998b7616e42fb85f901f202e4281402d817a030c2cd859701d200b467182ba812f2b7457885091609004600882b7009f2ab419b807c8023181c00b801101ca109c20385a10b462ffc20282528023004434187f5009d00462a386070d5e0cb430382470022092204ac461000d006e00384610035024e2998006812302444f9834312c20cfc35589b08123022c504860b08be0cac2388a95097206fc1ad408b815e2a92041c0832005018604185de807f138461f402796de17cc619402388c205d2002c023000a022c0d4818b01a20bb431585ff038a12c4313863306aa0fcc25980e3007e01cc0f1829b06f6009c258809080470bb431386330352062c068862b0bfe07141aa80e3007e01cc0038005011612c41f984b31e5218947a38061082a12ac079811100460244030818b01c606a401f807305da18943138f290c660d54068862b0bfe0714003841501e604440118005011612c41f98027804e39fa048c0271d0e05446ec4023810603440c5803f04c20a6c04882db0046042416183f707021772002c0830352062c06882ed0c5617fc0e280e3007e01cc002829b0942400a048c10d022203c416d40058352062c071803f00e60d2c12c8091000e001473e83c5079639e43418e76812300fc0c581a900e6038c1a58259000a024c0d4818b05da18ac2ff84b30c4a3d1c01f8073037e12ac0484093810606a40c580d105da18ac2ff81c50c4a05dc01f8073069209fc19e849d200502466e4815119d5022e0d4841d051e078a043c8810aae21fa042c1070871020e0578083066e1e2c19f8764810702143f787dd141211bc041808708fa1f2a042c0850016182c2db80930122022c36f40938c160e946988721031a1f2a048c00b074902160058739066e148c3be40819cf20d3470f407b968e2d242fe4079817e10aa03bc529000d01d62f4873280df0d14092406b815e2452034c4e50181017e08586e70d6207d41be848080b71ac41be8c2f05bd015e18c812680a7155c482404f839a0ed426d8bfe809b2c04019cc57077e311a00bc5b90a8e013c00b4011950a004200bc0570a8e1834019805b0b463bdc2a3803300b60134306801f0b62014c267848f002e107c02f80af15ee0e5c0b88327062e0ce448e405f841600ca02dcb9b09e900ce2a3803309e6107c306804d00a6133c2478493002e002c0488bbd056605c418b80af066e2472019c04d0846183402984cf0926107c051848f0a8e031c2f780170b62168c26d84dd09b213c477b81cd013600cc0058317015e252c51484d510bd00ce042840f0066016c36c4017809a107c02985470b72183400b84f515ee16a42d885a300a219bc2478812802f081420f80db047a2b441f68053002e017c13480af10fe21cc43083db066e380c7368333108d017e306800b047a2b44026805300ae133c2478017040a107c06d8231058a0acc3fa81cd015e2a94438800900b614141f281971c3d016e70280691c45015e3068547083e16e426281b0809b12f42a3860d095e013400b8649133a13f411c805a809b107c1f684af00ae151c306841f0b7203240268589097607aa02bcccb083e088c053854717ce12f400583ed00a631fc3fa84fd015e015c25781bb009a017c03782b302d5017e105800b047a04fc02f405b8192162202bc0210e261bcc41487c701262002029c5b90a8e013c306841f098e06c2025c19d05e1010e00588ce806300c400f821080730ca420180448023026414a814a801f04dc06240098012385401c800f0021) (ReplayFast.packedGroup 6 0x400f85b90b6e16ec00c80250006014432a8b6d046e02bc0178aa480070064000801f0b72166c2cb85b7002a00a400140158032007c00380150002166c2cb8c470776315c1db8029846e146a00cc007002a006461283c118610066003801500ba308c1e38c30802b000400c85f10bee162400a801f029e000400f85b90b36165c2db8028802b000400f85b90b36165c2db8015004a00a663380030a3608dc6164025800200a200ac0150002007c00c85f10bee162407284bd0855005601280010032007c0b2815f002a31a460a8b7318ca2ec40768283083a0182012c01f004a00641928001003217dc2f885890b72166c2cb85b71862000c020851a804b05846164015803e05940154001802a00942fb801904e60002012c23d003d0006016801f002a05642fc800103323c3a000c01f002a05640b280250076000401e87eb179500f600f801502b200b42fc819f004a019c01d85b70b7a07e458788308003006459d8b4304c2000201dc5b7116500b60168014804b005400f815f004900b60af801e804b31ec012402b82b22d42012c0251ac2225a012c015003e17e42f88165099d005661880150b6e001c2dd8025184a0f040444025802a16dc00385bb00ba308c1e38088802b16ec2dc85f70bf2007c0728015085203e41f980070962166c2cb85f10b6e30c4001802b184602ac0288d51184a147c1e08295185a032c0ad804d034201ec0128ba4805716dc00a85b91862000c27d801f000e17e42f885f7077a0f1c6128c2d0a2a056c004807b029e011c7738b6706c203b40c08bf2802b16e42db85bb083e001c618839b1846005413240298032358a00fc01f007600b4014841f0079007e00f802b005900ee6b0801e805b007c22f8007005a2bb401d8b00805b007c01485b90b6e16ec1cd841f0d8d007e00f807115f1007e016801f00e21a0c620401f800e00a400f841f0992028a00fc01f005a01cc2fc859d094612f4106402d805a00f600385b90b760e6c01e8be4805b018c016800680e316ec01ec01f0b6e00f2031c3f3003216e42dd85bd00c6303c2048b2500aa0964130807f1789018e014841f0b76001c1e284c318cd007e01485b90b6e16ec0388007003e02345f2839b083e1b1c62883c500c501ce2dc85bb073601cc003408d803e001c038868300e7029c052401f8b7616e400f85b7005209541cd401f80e602340388029003e13242dd85b90b6e001c20f80af04c9007e0b18ba7003e2e2c2518c3d08f20be40ae8b4a811b01c463580191832001c2dc85bb078a0f2c6298c4303920da41cd8b2b17560fcc0464097815e29da046c209179901ce03880290b6e16ec03986c7005201c403985b70b7602262398c2c80e716e42dd841f0736001c61183cb186101c62fc85f10b6e16ec0398af90fd62b2c3638071099d01ce2db85bb08e601cc2dd80290b6e11cc20f85b907362bb413a800708be0e9c00a83ce80e700a42dc85bb083e001c1cd809b160101c60aa8ae880bb16ec2dc839b0bf217dc02e40678b7216dc2dd891114fd01760e4811a80770f1c1e58af8805300ec01480190492090c19380418b7216dc00182290b3e16dc19c8278807b12f4239403b9602010401e8029003209240b18019183a00ec22f85f90be216dc2dd85f70b7a0d745da81a7069a0574039812d0306176c131404d8b6e16ec2658472808300a45e8403d807a00a4003804d18ce001c00c85b90b7601745728af10502019c1dd8aed07360ffc20483f315ea2b1c209804101a6098419881a7036a2b542af8afc80bb001c00c85b90b760f241e18c39181e0e6c20483f304122c92026cad9178a0f0c5e5404981c22a1a01ecb0118ce00ae0038683014d00a6015805d1aa200a411785b70b2e166c28f80af154a15a4017c1df04a100ae003804d0052001c0178b01014e0294117815116ee006460e802b17d100be0178029000e00642dc85b70796000c1e3822f09f62be456e8151159e34ac56580ed008e3b9c1b0803c805f00a45768007014e3104117815116d200646068bdd0057035c3ed402980522ba4611805d005630c46a88c25005e13ec27f8c3500670a542b6402f984601746a88c25078a006460485b90b7600bc0f7836b18522fd4353862f053d00be00c8c0901ae308c1ff80ab164e30a2015c019048d00a65748c3100430f2c003401f8066001a00cc5f90b7217dc2de801900420a4c014802f1dce022430f8583125e046c00f824504d600c200fc01f0112001c015802f0d062bb41e38af900522b747738361076e13ec11c815d02a22b645658acf009203b401ec18115c100be014802b004216e42cd85970b6e147c2c180028053007c014402b803e00aa010c01f004200a611a823315d1008601783b7005e008400385b90b6e00a400181df05622a9429a88b8805300a401e801f002a2c0201ec02f003e16dc55283b7012d00be2cd85970a362db42fb801f0bf216e42db85bb046a08b45828b0115b20054017811b073609d4576402f802a007c2518af50b7216dc0e48aed15c2139c29d8abc803f166c2cb8099076e00f405b80990bf217dc058811b0392128c04686bd0b7a0ab400c82a70b3e0ce4773802f0b76007c09882b105d201c42db813d04f100f600380a1079602642fb84a30bf202c408d81c91dce00bc04686bd04d600f42dd801f0b7a)) (q (ReplayFast.packedGroup 6 0xce40074001801a00140038027007217cc26c84f30bd6009400880310152089c118842505ee1ddc04f800107d6059a003c091000a0044017834312c500160028007001a0024048801900ee2e72004c34312bd001e00d8012800b00c401e8425000e0014016819b02ae10e2002c03d006201e400482f7004a00742fa85f30eee007c00280cb00160394073805902cd00260748020800f00f4016845f0016006c0038a9f002a006448386c110dd001e004801b005a117c003800d0972070441c4007805a117c0038012801300b422f8031007a0024537802312d6001c4b4402394de2a6400383430045006e00d802c806300ac016c033001a00b41db8041006202044be806919b500c601a823500620a7401683b7007d00d6020803500620bdc1f74041806200d43e0403f805a012c0484005804a3212001c005000500460088002804f009c001403d829a000a01dc0df000500e65b78002801f003c03e40379dfe000a01ac649000500ce40b800280631664001402d8ad6000a015c471000500a62e68002804b172c001400d801e0032011c00f13fd008600782ba803b1564001401b88de000a00ac01510cd005e1968002802b003c00189e3002a254c40b864108be13345374015801e0d0c4f14013801e278c1a18952801f000c194835700260df400780290032005454f801714c1003e00a800f0035004e00a800f0026006e1ab8a7480270d5c00d801310de005600a803a8027000c0098a0908be1b0200dc1d30006182c1ad40138006004c00584030036024401789068037000c5c08304802b100c00140138016003c47b801506fa004c0058901002f000c5b585a3182d00560018a0908be005440d8016802b000c009800b002a01d42a68900802b000c0058bfd11b20d1c02140138006004c55680388027000c005800f170223fc009801b11ed004e0058906801f304c00140098232000e038824f03f600240098057003a171c2ab86050936017c00140098d56004c212800900261ddc08b8013002a002c156805100ce003c0fa82ee802b019c0568013001601440fc800f801e3ebc03140138012002c00e8013002a07a424a80210b9e01b41148065006200fc0914021802a002400e8beb03d2019c010800b00a207e40224015998a002c009801500ce0084027802500e607e401e4021802602b2004c021002602b400480230042093c2548bbf084d002604581fb00ce04740044023803a008400981fb001601bc033806b00a22e140564021864e15a4030802103a201bc00e4021849e109200ec041066e014c00e82c1012e1c2c015401d866e014c00e802d003a00842ba80710046109200ec0710066120c14c801d0afa0082019c033004215d40388009006e00d402d8117068e013201ac071001200842ba8033006a01241a38046806b00cc0108575066e00dc03880950d7e041c5c38117006900de010802f011500ce019802100ce024c09b403380ce07e4056402180e20d5c02b40078032001a004c33700a5001e049816e800b0c6c3208a850c0e001468580091d2a001c746842507e610241748b830175002654286070bea17cc320801e800b2a1430385f50be6205c22f8641022a0c6c5fe82f7095a002400f8d051d2610940108e8907fe3a3c20a84091afa033c01b83f30f820ba470f8e790352020c0028055053611244f1401f803e1092004c641150a181c18d812f00ba024427f85051a1a00cc004405d874e073c3ff4049862207ec19b805d009226bc08b824d00c2064a039c4ed03f501c619b8053067e0032020c00b00a100f60208ad30079011602282da80d7022c03b8066800f0efc00340698782001a022c2c1057e0112033c0af154100d6057803480c702bc1a74061815e079a02fc0af18010176057880c80b702bc3ec4057815e2aaa029c0af136901460578908809f02bc531404d815e256a024c0af116d011e057896c808b02bc4934041815e221201ec0af106100ae0578870803b02bc00582b700560ab401e801d154207e40248007070e01a201ec0af1192155c463401d815e0adc024801d03ce1364005805b0055007605782b703ce002c01582ad056a041c085808703a60074105809c803b30cc61585fb0a9a0072015c05300d5000e0ca800280530e0c00340238c2207640b4400d8056003402789f6801b001c01489ef001a27c4299802b0046278c08c8217012100a6109802a801b00ac00689df0016237c3c68029109600f402b892d068e0cdc4bf403d805600444fb89f50aae0244624800309ae1714302849b0a7e150c1e8897f016a11fa014c02b002227dc00588df005200ee0178090805300ac3c68057125a1c74014402f8252001a006c00b11be00ac3c6854d013e0414006884b00be278c24a8393011e0dc423586cb08be099c07f86d113dd0036015801113ee27d42ab878d001a0cdc44d897f049a01f418c8057032500b6042889c805702bc4fc4001800203f200fcc590235005e2458002802b005c1824003802a007c30580030056001c0e9832b06be0a64201804501222a3c296857e8057007c5fe8014805304644f14025870a001a00fc0af152100661c380068007000c00ac9ed066e0cfc4d64003815e2a4400588fd0032000c00a8a8a8033001c1958b930252024200acc1314da001c1c3859310d1000e0088a8e8003) (ReplayFast.packedGroup 1 0x2e000401d8001005200dc2b180030003000401b85a700090006000802d00560bdc0a08101000b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26211 : (runProg 6 (evenMask 217) (s26211,get4 s26211 0) p26211).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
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
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h31 h43 h46 h54 h58 h61 h63 h64 h76 h77 h84 h85 h94 h100 h103 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u40 := (R u104 Z2030 104)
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
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s26211 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4644,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,Z5636,Z897,Z897⟩,⟨(R u104 Z1954 104),(R Z6484 u85 85),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u63 (R u31 Z3230 31) 63),(R (R Z7355 u28 28) u77 77),(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z5054,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5779 u117 117),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R Z2344 u77 77),(R Z6719 u85 85),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3524,Z7714,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5384 u43 43) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1390 u95 95),(R Z6022 u116 116),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2620,(R Z6837 u116 116),Z2620,Z2620⟩,(R (R Z4220 u43 43) u107 107)⟩,⟨⟨Z625,Z5513,Z625,Z625⟩,⟨Z1717,(R Z6240 u77 77),Z1717,Z1717⟩,⟨(R u104 Z2912 104),(R (R Z6999 u28 28) u116 116),(R u104 Z2912 104),(R u104 Z2912 104)⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4700,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z945 84),(R Z5666 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u104 Z2072 104),Z6532,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3326,(R Z7449 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z294,(R Z5248 u100 100),Z294,Z294⟩,⟨(R Z1205 u20 20),(R (R Z5805 u43 43) u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u63 Z2409 63),(R Z6746 u116 116),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3645,(R (R Z7766 u28 28) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u76 Z479 76),Z5425,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z6064 u28 28),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R Z2664 u116 116),(R Z6867 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R Z4279 u43 43) u107 107)⟩,⟨⟨Z705,Z5540,Z705,Z705⟩,⟨(R Z1762 u100 100),(R Z6304 u85 85),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2954 121),Z7081,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4473 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4968,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5690 u100 100),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2151,Z6614,Z2151,Z2151⟩,⟨Z3388,(R Z7562 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z324 71),Z5304,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1242 57),(R Z5864 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 Z2489 104),(R Z6775 u77 77),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3854,(R Z7849 u116 116),Z3854,Z3854⟩⟩,⟨⟨(R Z545 u107 107),(R Z5447 u100 100),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u31 Z1558 31),(R Z6124 u85 85),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6891 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4322 u100 100)⟩,⟨⟨Z774,Z5575,Z774,Z774⟩,⟨Z1826,(R Z6364 u28 28),Z1826,Z1826⟩,⟨(R u57 Z3020 57),(R Z7161 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5010,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R (R Z5722 u43 43) u107 107),Z1088,Z1088⟩,⟨Z2253,(R Z6668 u116 116),Z2253,Z2253⟩,⟨Z3446,Z7622,Z3446,Z3446⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5346,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1328,(R Z5982 u85 85),Z1328,Z1328⟩,⟨(R u121 Z2548 121),(R Z6808 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4088 u43 43) u107 107)⟩,⟨⟨(R u76 Z590 76),(R (R Z5476 u43 43) u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1659,Z6184,Z1659,Z1659⟩,⟨(R u63 Z2836 63),Z6935,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4376 u100 100)⟩,⟨⟨Z811,Z5606,Z811,Z811⟩,⟨Z1893,Z6422,Z1893,Z1893⟩,⟨Z3120,Z7274,Z3120,Z3120⟩,(R (R Z4594 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4664,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z905 84),Z5644,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u104 Z1963 104),(R Z6494 u28 28),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 Z3302 126),(R Z7379 u77 77),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5210 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),Z5786,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2380 126),Z6725,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3548,(R Z7741 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z450,(R (R Z5388 u43 43) u107 107),Z450,Z450⟩,⟨Z1421,Z6030,Z1421,Z1421⟩,⟨Z2632,(R Z6845 u28 28),Z2632,Z2632⟩,Z4236⟩,⟨⟨Z657,Z5518,Z657,Z657⟩,⟨Z1729,(R (R Z6256 u28 28) u77 77),Z1729,Z1729⟩,⟨(R Z2926 u116 116),(R Z7020 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R (R Z4434 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4716 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z952 84),(R Z5670 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),(R Z6546 u28 28),(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨Z3353,Z7470,Z3353,Z3353⟩⟩,⟨⟨Z298,(R (R Z5268 u43 43) u107 107),Z298,Z298⟩,⟨(R u84 Z1213 84),(R (R (R Z5812 u43 43) u107 107) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2449 u103 103) u107 107),(R Z6752 u85 85),(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3661,Z7799,Z3661,Z3661⟩⟩,⟨⟨Z483,(R Z5431 u100 100),Z483,Z483⟩,⟨(R u84 Z1438 84),Z6080,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2669,(R Z6872 u116 116),Z2669,Z2669⟩,Z4291⟩,⟨⟨(R u7 Z714 7),Z5546,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1768,Z6320,Z1768,Z1768⟩,⟨(R u121 Z2958 121),(R (R Z7116 u85 85) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4484 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4979 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5696 u100 100),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6624 u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3415,(R Z7578 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z330 71),Z5310,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1268 121),Z5956,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u104 Z2497 104),Z6785,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3935⟩,⟨⟨(R u76 Z577 76),(R Z5451 u100 100),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u31 Z1574 31),(R Z6132 u28 28),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u126 Z2812 126),Z6897,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4332⟩,⟨⟨(R u76 Z785 76),(R Z5581 u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1833,Z6380,Z1833,Z1833⟩,⟨(R u57 Z3033 57),(R Z7177 u77 77),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4554 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5021 u43 43) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5744,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R Z2264 u12 12) u43 43),Z6698,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3471,(R Z7639 u85 85),Z3471,Z3471⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z5354 u43 43) u100 100) u107 107),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1339 u94 94),(R Z5990 u28 28),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6814,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4100⟩,⟨⟨(R u76 Z594 76),Z5488,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u65 Z1689 65),Z6202,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6944 u116 116),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z4390⟩,⟨⟨(R u1 Z828 1),Z5612,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1919 u103 103),(R Z6442 u116 116),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7290 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R (R Z4608 u43 43) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4676,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z915,Z5650,Z915,Z915⟩,⟨Z1975,Z6508,Z1975,Z1975⟩,⟨(R u126 Z3306 126),Z7404,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z263,Z5222,Z263,Z263⟩,⟨(R u71 Z1161 71),(R (R Z5794 u43 43) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 Z2388 126),(R Z6732 u77 77),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3610,(R Z7750 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R Z466 u12 12),Z5406,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u84 Z1425 84),(R Z6040 u77 77),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2656,Z6857,Z2656,Z2656⟩,Z4246⟩,⟨⟨Z689,(R Z5525 u100 100),Z689,Z689⟩,⟨Z1746,(R Z6268 u77 77),Z1746,Z1746⟩,⟨(R u57 Z2946 57),(R Z7051 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4444⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4950,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z999 84),(R (R (R Z5675 u43 43) u100 100) u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z2105 u43 43),(R (R Z6562 u28 28) u116 116),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3372,(R (R Z7502 u28 28) u85 85),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z5282 u43 43) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1221 84),Z5826,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2454,Z6760,Z2454,Z2454⟩,⟨Z3670,(R Z7813 u116 116),Z3670,Z3670⟩⟩,⟨⟨Z491,Z5437,Z491,Z491⟩,⟨(R u31 Z1459 31),(R Z6096 u116 116),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨Z2677,(R Z6883 u116 116),Z2677,Z2677⟩,(R Z4300 u117 117)⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R (R Z5554 u43 43) u107 107),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R Z1791 u43 43),Z6334,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2962 121),Z7127,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4496 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4992 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,(R (R Z5702 u100 100) u117 117),Z1044,Z1044⟩,⟨Z2177,Z6638,Z2177,Z2177⟩,⟨Z3424,(R Z7593 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z336 7),Z5322,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),Z5964,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2507,(R Z6794 u85 85),Z2507,Z2507⟩,Z4060⟩,⟨⟨(R u76 Z582 76),Z5459,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1649,Z6154,Z1649,Z1649⟩,⟨(R u126 Z2818 126),Z6910,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4344⟩,⟨⟨(R u76 Z795 76),(R (R (R Z5589 u43 43) u100 100) u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1871,(R Z6394 u116 116),Z1871,Z1871⟩,⟨Z3071,(R Z7217 u28 28),Z3071,Z3071⟩,Z4568⟩⟩,⟨⟨⟨Z141,(R (R Z5027 u43 43) u107 107),Z141,Z141⟩,⟨(R (R Z1123 u85 85) u94 94),(R (R Z5755 u43 43) u107 107),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R u76 Z2287 76),(R Z6710 u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3500,(R (R (R Z7650 u28 28) u85 85) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z395 1),(R Z5360 u100 100),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u31 Z1353 31),Z6002,(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨Z2596,(R (R Z6819 u28 28) u85 85),Z2596,Z2596⟩,Z4112⟩,⟨⟨(R u76 Z598 76),(R Z5495 u117 117),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u65 Z1698 65),Z6212,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2876 u103 103) u127 127),(R Z6971 u85 85),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,Z4404⟩,⟨⟨(R u65 Z847 65),(R (R Z5619 u43 43) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z6452 u85 85),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u126 Z3200 126),(R Z7300 u77 77),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R Z4616 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4684,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z940 u20 20),(R Z5658 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1995 7),Z6522,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3321,(R Z7421 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z270,(R Z5235 u100 100),Z270,Z270⟩,⟨Z1182,(R (R Z5799 u43 43) u107 107),Z1182,Z1182⟩,⟨(R u126 Z2394 126),Z6741,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3637,(R (R Z7757 u28 28) u116 116),Z3637,Z3637⟩⟩,⟨⟨Z472,(R Z5419 u100 100),Z472,Z472⟩,⟨(R u84 Z1429 84),Z6052,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2660 u116 116),Z6862,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4260⟩,⟨⟨(R (R Z701 u77 77) u94 94),(R Z5530 u100 100),(R (R Z701 u77 77) u94 94),(R (R Z701 u77 77) u94 94)⟩,⟨Z1758,(R (R Z6288 u77 77) u116 116),Z1758,Z1758⟩,⟨(R u121 Z2950 121),(R Z7067 u77 77),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4457⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4960,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1007 84),(R Z5681 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u121 Z2126 121),Z6602,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3382,(R Z7525 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z318 71),Z5298,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1227 84),Z5855,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R Z6767 u77 77) u85 85),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3756,Z7827,Z3756,Z3756⟩⟩,⟨⟨(R u76 Z520 76),(R Z5443 u100 100),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),Z6112,(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨Z2731,Z6887,Z2731,Z2731⟩,Z4307⟩,⟨⟨(R u71 Z740 71),(R Z5562 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6348,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7150 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4520 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4997 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,Z5712,Z1076,Z1076⟩,⟨Z2186,(R Z6648 u116 116),Z2186,Z2186⟩,⟨Z3430,Z7605,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5331 u43 43) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1296,Z5974,Z1296,Z1296⟩,⟨(R u121 Z2535 121),Z6800,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4076 u100 100)⟩,⟨⟨(R u76 Z586 76),Z5468,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1654 u94 94) u95 95),Z6168,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨Z2828,(R Z6925 u77 77),Z2828,Z2828⟩,Z4364⟩,⟨⟨Z800,(R Z5595 u100 100),Z800,Z800⟩,⟨Z1877,(R Z6410 u28 28),Z1877,Z1877⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7247,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,Z4584⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z5045,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1128 u94 94),Z5769,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2310,(R Z6715 u77 77),Z2310,Z2310⟩,⟨Z3506,(R Z7690 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z405 1),Z5375,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1375,Z6014,Z1375,Z1375⟩,⟨(R Z2612 u116 116),(R Z6828 u85 85),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4200⟩,⟨⟨Z618,(R Z5509 u100 100),Z618,Z618⟩,⟨(R u65 Z1704 65),(R Z6228 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z6985,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,(R Z4408 u117 117)⟩,⟨⟨Z882,(R (R Z5623 u43 43) u107 107),Z882,Z882⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z6464 u85 85),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3205 126),(R (R Z7322 u28 28) u77 77),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4652,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z901 84),(R Z5639 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1957,(R (R Z6486 u85 85) u116 116),Z1957,Z1957⟩,⟨(R u63 (R u31 Z3231 31) 63),(R (R Z7356 u28 28) u77 77),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z5193,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),Z5780,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2345 u77 77),Z6720,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3545,(R Z7716 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5385 u43 43) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,(R Z6024 u116 116),Z1391,Z1391⟩,⟨Z2622,(R Z6840 u28 28),Z2622,Z2622⟩,Z4224⟩,⟨⟨Z652,Z5515,Z652,Z652⟩,⟨Z1723,(R Z6244 u77 77),Z1723,Z1723⟩,⟨(R u104 Z2914 104),Z7009,(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R Z4424 u100 100)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4702,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z947 84),(R Z5667 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u104 Z2076 104),(R Z6538 u28 28),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3327,(R (R Z7451 u28 28) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z295,(R (R (R Z5249 u43 43) u100 100) u107 107),Z295,Z295⟩,⟨Z1206,(R (R Z5808 u43 43) u107 107),Z1206,Z1206⟩,⟨(R u63 Z2415 63),(R Z6748 u77 77),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3647,(R Z7767 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u76 Z480 76),Z5426,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u84 Z1435 84),Z6070,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2665,Z6868,Z2665,Z2665⟩,(R (R Z4280 u43 43) u107 107)⟩,⟨⟨(R u7 Z707 7),(R (R Z5542 u43 43) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1763,Z6308,Z1763,Z1763⟩,⟨(R u121 Z2955 121),(R Z7097 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4971,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5693 u100 100),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6618,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3390,(R (R Z7568 u28 28) u85 85),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z325 71),Z5305,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1244 57),Z5866,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2490,(R Z6776 u77 77),Z2490,Z2490⟩,Z3866⟩,⟨⟨(R u76 Z573 76),(R Z5448 u100 100),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z6126,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6893,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R Z4324 u100 100)⟩,⟨⟨(R Z779 u12 12),(R Z5577 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1827,Z6370,Z1827,Z1827⟩,⟨(R u57 Z3022 57),(R Z7168 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4543⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5012 u43 43) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5723 u43 43) u107 107),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2254,Z6672,Z2254,Z2254⟩,⟨Z3447,(R Z7628 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z366 71),(R Z5348 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1336 u94 94),(R Z5984 u85 85),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2556 u117 117),Z6810,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4092⟩,⟨⟨(R u76 Z591 76),(R (R Z5478 u43 43) u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u1 Z1663 1),(R Z6188 u85 85),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2839 63),(R Z6936 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4380⟩,⟨⟨(R u1 Z814 1),(R (R Z5608 u43 43) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1894,Z6424,Z1894,Z1894⟩,⟨(R Z3121 u116 116),Z7275,(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R (R Z4596 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4666,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z906 84),Z5645,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 Z1965 104),(R Z6496 u28 28),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 Z3303 126),(R Z7382 u77 77),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5213 u43 43) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R Z5790 u43 43) u107 107),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u126 Z2382 126),Z6727,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3550,(R Z7744 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z459,Z5395,Z459,Z459⟩,⟨(R u84 Z1422 84),Z6032,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2651,(R (R Z6846 u28 28) u116 116),Z2651,Z2651⟩,(R Z4239 u117 117)⟩,⟨⟨Z663,Z5519,Z663,Z663⟩,⟨Z1734,(R Z6262 u77 77),Z1734,Z1734⟩,⟨(R u57 Z2940 57),Z7021,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4435 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4724,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,(R (R (R Z5672 u43 43) u100 100) u107 107),Z969,Z969⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R Z6548 u28 28),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨Z3355,(R Z7472 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z304 7),Z5272,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1215 84),(R (R Z5814 u43 43) u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2451 u103 103) u127 127),Z6756,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3663,(R Z7801 u116 116),Z3663,Z3663⟩⟩,⟨⟨Z484,Z5433,Z484,Z484⟩,⟨(R u76 Z1439 76),Z6090,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2671,Z6878,Z2671,Z2671⟩,Z4292⟩,⟨⟨(R u7 Z716 7),Z5549,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1787 u43 43),Z6322,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2959 121),(R Z7118 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4982 u43 43) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,(R (R Z5698 u100 100) u117 117),Z1025,Z1025⟩,⟨Z2164,Z6626,Z2164,Z2164⟩,⟨Z3417,(R Z7589 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z5313,(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R u121 Z1270 121),Z5958,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u104 Z2498 104),Z6786,(R u104 Z2498 104),(R u104 Z2498 104)⟩,(R (R Z3939 u43 43) u107 107)⟩,⟨⟨(R u76 Z578 76),(R Z5452 u100 100),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1606,Z6138,Z1606,Z1606⟩,⟨(R u126 Z2813 126),Z6898,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4334 u43 43) u107 107)⟩,⟨⟨Z787,(R Z5582 u117 117),Z787,Z787⟩,⟨Z1834,Z6386,Z1834,Z1834⟩,⟨(R u121 Z3046 121),(R Z7185 u77 77),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4555 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5022 u43 43) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,Z5745,Z1114,Z1114⟩,⟨Z2280,(R Z6702 u116 116),Z2280,Z2280⟩,⟨Z3472,(R (R Z7645 u28 28) u85 85),Z3472,Z3472⟩⟩,⟨⟨Z387,(R Z5356 u100 100),Z387,Z387⟩,⟨(R Z1340 u94 94),(R Z5992 u28 28),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6816 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4102⟩,⟨⟨(R u76 Z595 76),Z5491,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u65 Z1692 65),Z6204,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6955,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4392⟩,⟨⟨(R u1 Z830 1),Z5615,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1920 u103 103) u117 117),(R Z6444 u116 116),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u126 Z3195 126),(R Z7292 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4610 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4679 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R Z5653 u100 100),Z917,Z917⟩,⟨(R u7 Z1990 7),Z6512,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3317,(R Z7409 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z267,(R Z5223 u100 100),Z267,Z267⟩,⟨(R u71 Z1165 71),(R (R Z5796 u43 43) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2390 126),Z6733,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3613,(R Z7751 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u76 Z467 76),Z5409,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u76 Z1426 76),Z6042,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2657,Z6859,Z2657,Z2657⟩,Z4248⟩,⟨⟨Z691,(R Z5526 u100 100),Z691,Z691⟩,⟨Z1755,(R Z6272 u77 77),Z1755,Z1755⟩,⟨(R u57 Z2947 57),(R (R Z7056 u77 77) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4448⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4952,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1001 84),(R (R (R (R Z5676 u43 43) u100 100) u107 107) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u121 Z2115 121),(R (R Z6564 u28 28) u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3373,(R Z7508 u85 85),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5283 u43 43) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1223,Z5844,Z1223,Z1223⟩,⟨Z2461,Z6761,Z2461,Z2461⟩,⟨Z3706,(R Z7815 u116 116),Z3706,Z3706⟩⟩,⟨⟨Z493,Z5438,Z493,Z493⟩,⟨(R u31 Z1461 31),Z6100,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2678,Z6884,Z2678,Z2678⟩,Z4303⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5555 u43 43) u107 107) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6340,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u121 Z2963 121),(R Z7133 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4500 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4993 u43 43) u100 100) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,(R (R Z5703 u100 100) u117 117),Z1046,Z1046⟩,⟨Z2180,Z6642,Z2180,Z2180⟩,⟨Z3425,(R Z7594 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z337 7),(R Z5323 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R Z5968 u77 77),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2509 57),Z6795,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4062⟩,⟨⟨(R u76 Z583 76),(R (R Z5464 u43 43) u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1650,Z6160,Z1650,Z1650⟩,⟨Z2825,(R Z6915 u116 116),Z2825,Z2825⟩,Z4352⟩,⟨⟨(R u76 Z796 76),(R Z5591 u100 100),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1873,Z6400,Z1873,Z1873⟩,⟨Z3079,Z7220,Z3079,Z3079⟩,Z4572⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5034,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R Z1124 u85 85) u94 94),(R (R (R Z5757 u43 43) u107 107) u117 117),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6712 u116 116),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3501,(R (R Z7651 u28 28) u85 85),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z396 1),(R Z5361 u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u31 Z1358 31),Z6004,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R Z2607 u116 116),(R Z6822 u85 85),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4116⟩,⟨⟨Z606,Z5496,Z606,Z606⟩,⟨(R u65 Z1700 65),Z6218,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R Z6972 u28 28) u85 85),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,(R Z4405 u117 117)⟩,⟨⟨(R Z859 u85 85),(R (R Z5620 u43 43) u107 107),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1924,(R (R Z6454 u28 28) u85 85),Z1924,Z1924⟩,⟨(R u126 Z3201 126),(R Z7301 u77 77),(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4686,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z941 u20 20),(R Z5661 u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1996 7),Z6524,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3322,Z7437,Z3322,Z3322⟩⟩,⟨⟨Z287,(R (R Z5238 u43 43) u107 107),Z287,Z287⟩,⟨Z1184,(R (R Z5800 u43 43) u107 107),Z1184,Z1184⟩,⟨Z2401,Z6742,Z2401,Z2401⟩,⟨Z3641,(R Z7763 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z473,Z5421,Z473,Z473⟩,⟨(R u76 Z1430 76),(R Z6056 u85 85),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2661 u116 116),Z6863,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4264⟩,⟨⟨(R (R Z702 u77 77) u94 94),Z5532,(R (R Z702 u77 77) u94 94),(R (R Z702 u77 77) u94 94)⟩,⟨(R Z1759 u100 100),(R Z6292 u77 77),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2951 121),(R Z7070 u85 85),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4460⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4961,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1008 84),(R Z5682 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u121 Z2128 121),Z6604,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3384,(R (R Z7529 u28 28) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z319 71),(R Z5299 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1232,(R Z5857 u117 117),Z1232,Z1232⟩,⟨(R u104 Z2482 104),(R Z6768 u77 77),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3757,(R Z7828 u116 116),Z3757,Z3757⟩⟩,⟨⟨(R u76 Z522 76),(R Z5444 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u31 Z1554 31),Z6114,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2735,Z6888,Z2735,Z2735⟩,Z4308⟩,⟨⟨(R u71 Z749 71),Z5563,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1820,Z6352,Z1820,Z1820⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7154,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4524⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4998 u100 100) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,Z5715,Z1077,Z1077⟩,⟨Z2187,Z6650,Z2187,Z2187⟩,⟨Z3441,Z7612,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z361 71),(R Z5336 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5976,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2541 121),(R Z6804 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4084⟩,⟨⟨(R u76 Z587 76),Z5471,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z6172 u77 77),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨Z2829,(R Z6926 u77 77),Z2829,Z2829⟩,Z4369⟩,⟨⟨(R u76 Z801 76),(R Z5596 u100 100),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1879,(R Z6412 u28 28),Z1879,Z1879⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z7255 u28 28) u116 116),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,(R (R Z4590 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z5048,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1129,(R Z5770 u117 117),Z1129,Z1129⟩,⟨Z2313,Z6716,Z2313,Z2313⟩,⟨Z3517,(R Z7693 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z415 65),Z5380,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1377,Z6016,Z1377,Z1377⟩,⟨Z2613,Z6831,Z2613,Z2613⟩,Z4204⟩,⟨⟨Z620,Z5510,Z620,Z620⟩,⟨Z1706,Z6232,Z1706,Z1706⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6988,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,Z4412⟩,⟨⟨(R Z887 u20 20),Z5629,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6466 u85 85),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3207 126),(R (R Z7332 u77 77) u85 85),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4636 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4656,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z903 84),Z5641,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u104 Z1961 104),(R (R Z6488 u85 85) u116 116),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R Z7360 u28 28) u77 77) u116 116),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z5206,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5783 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2346 u77 77),Z6723,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3546,(R Z7728 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R Z436 u77 77),(R (R (R Z5386 u43 43) u107 107) u117 117),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R Z1392 u95 95),Z6026,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2623,(R Z6841 u28 28),Z2623,Z2623⟩,Z4228⟩,⟨⟨Z653,Z5516,Z653,Z653⟩,⟨Z1724,(R (R Z6248 u77 77) u85 85),Z1724,Z1724⟩,⟨(R u104 Z2920 104),Z7016,(R u104 Z2920 104),(R u104 Z2920 104)⟩,Z4428⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4704,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z948 84),(R (R Z5668 u100 100) u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R Z6542 u28 28),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨Z3351,Z7461,Z3351,Z3351⟩⟩,⟨⟨Z296,(R Z5251 u100 100),Z296,Z296⟩,⟨(R Z1207 u20 20),(R (R Z5809 u43 43) u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2423 u43 43),Z6749,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3649,(R (R Z7768 u28 28) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u76 Z481 76),(R Z5427 u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1436 76),Z6074,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2667,Z6870,Z2667,Z2667⟩,Z4284⟩,⟨⟨(R u7 Z710 7),Z5544,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1764 u100 100),(R Z6310 u28 28),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2956 121),(R Z7105 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4975 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5694 u100 100) u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6620,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3412,(R Z7571 u85 85),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z327 71),(R Z5307 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1245 57),(R Z5869 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u104 Z2491 104),Z6780,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3868⟩,⟨⟨(R u76 Z574 76),(R Z5449 u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u63 (R u31 Z1563 31) 63),Z6128,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6894,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4328⟩,⟨⟨(R Z780 u12 12),Z5578,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1828,Z6374,Z1828,Z1828⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7170 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4544⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5016,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5733,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2256,Z6690,Z2256,Z2256⟩,⟨Z3469,(R (R Z7633 u28 28) u85 85),Z3469,Z3469⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5350,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1337 u94 94),Z5986,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2560,Z6811,Z2560,Z2560⟩,Z4096⟩,⟨⟨(R u76 Z592 76),(R (R Z5479 u43 43) u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1666 1),Z6192,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2848,Z6939,Z2848,Z2848⟩,(R (R Z4387 u43 43) u107 107)⟩,⟨⟨(R u1 Z817 1),Z5610,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1897,Z6428,Z1897,Z1897⟩,⟨(R Z3123 u116 116),(R Z7276 u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩,(R (R Z4600 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4668,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z908,(R Z5647 u117 117),Z908,Z908⟩,⟨(R u104 Z1966 104),Z6502,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 Z3304 126),(R Z7387 u77 77),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z247,Z5217,Z247,Z247⟩,⟨(R u7 Z1148 7),(R (R Z5791 u43 43) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2384 126),Z6728,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3608,(R (R Z7746 u28 28) u116 116),Z3608,Z3608⟩⟩,⟨⟨(R Z462 u12 12),Z5401,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u76 Z1423 76),Z6036,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2652,(R Z6847 u28 28),Z2652,Z2652⟩,(R Z4240 u117 117)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5522 u100 100),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1743,(R Z6264 u77 77),Z1743,Z1743⟩,⟨(R u57 Z2941 57),(R Z7025 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4436 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4922,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z997 84),(R (R (R Z5673 u43 43) u100 100) u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2083,(R Z6554 u28 28),Z2083,Z2083⟩,⟨Z3357,(R Z7484 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z5278 u43 43) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1219 84),Z5823,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),Z6757,(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3666,Z7802,Z3666,Z3666⟩⟩,⟨⟨Z485,(R (R Z5434 u43 43) u107 107),Z485,Z485⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6092,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2672,(R Z6879 u116 116),Z2672,Z2672⟩,Z4296⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R (R Z5551 u43 43) u107 107),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1788,Z6324,Z1788,Z1788⟩,⟨(R u121 Z2960 121),Z7122,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4488 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4983,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,(R Z5699 u100 100),Z1032,Z1032⟩,⟨Z2171,Z6628,Z2171,Z2171⟩,⟨Z3420,(R Z7590 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z334,(R Z5315 u100 100),Z334,Z334⟩,⟨(R u121 Z1271 121),Z5960,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u104 Z2500 104),Z6790,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3955⟩,⟨⟨(R u76 Z580 76),Z5454,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u31 Z1614 31),Z6144,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u126 Z2815 126),(R Z6899 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4336 u43 43) u107 107)⟩,⟨⟨(R u76 Z790 76),Z5584,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1838,Z6390,Z1838,Z1838⟩,⟨(R u121 Z3048 121),Z7195,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4556 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5023 u43 43) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1118,(R (R Z5753 u43 43) u107 107),Z1118,Z1118⟩,⟨(R u76 Z2281 76),(R Z6704 u116 116),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3489,(R (R Z7646 u28 28) u85 85),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z389 1),(R Z5357 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,Z5998,Z1341,Z1341⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6817,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4104⟩,⟨⟨(R u76 Z596 76),Z5492,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1694 65),Z6206,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2874 u103 103) u117 117),(R Z6961 u28 28),(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,Z4396⟩,⟨⟨(R u65 Z840 65),(R (R Z5617 u43 43) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1921 u103 103) u117 117),Z6446,(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u126 Z3197 126),(R (R Z7295 u77 77) u85 85),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4614 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4680 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z928,(R (R (R Z5654 u43 43) u100 100) u107 107),Z928,Z928⟩,⟨(R u7 Z1992 7),Z6518,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3318,(R Z7413 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z268,Z5227,Z268,Z268⟩,⟨(R u71 Z1174 71),(R (R Z5797 u43 43) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2391 126),Z6735,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3633,(R (R Z7752 u28 28) u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u76 Z469 76),Z5415,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1427,Z6044,Z1427,Z1427⟩,⟨Z2658,Z6860,Z2658,Z2658⟩,Z4254⟩,⟨⟨Z693,(R Z5527 u100 100),Z693,Z693⟩,⟨Z1756,(R Z6284 u77 77),Z1756,Z1756⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7058 u28 28) u77 77),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,Z4452⟩⟩,⟨⟨⟨Z35,(R Z4954 u100 100),Z35,Z35⟩,⟨(R u84 Z1002 84),(R (R (R Z5677 u43 43) u100 100) u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u121 Z2117 121),(R Z6566 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3375,(R Z7511 u85 85),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z316 7),Z5293,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1225 84),(R Z5853 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z6762 u116 116),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3729,(R Z7821 u116 116),Z3729,Z3729⟩⟩,⟨⟨(R Z514 u12 12),(R Z5439 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6104,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2680,(R Z6885 u77 77),Z2680,Z2680⟩,Z4304⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R (R Z5557 u43 43) u107 107),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6342 u116 116),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u121 Z2964 121),Z7145,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4504 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4995 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1047,(R Z5705 u100 100),Z1047,Z1047⟩,⟨Z2183,Z6644,Z2183,Z2183⟩,⟨Z3427,(R (R Z7595 u28 28) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z339 7),Z5324,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1282,Z5970,Z1282,Z1282⟩,⟨(R u57 Z2512 57),Z6798,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4068⟩,⟨⟨(R u76 Z584 76),Z5466,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1651,(R Z6162 u116 116),Z1651,Z1651⟩,⟨Z2826,(R (R Z6920 u77 77) u85 85),Z2826,Z2826⟩,(R Z4356 u117 117)⟩,⟨⟨(R u76 Z797 76),(R Z5592 u100 100),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1874,(R Z6404 u85 85),Z1874,Z1874⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7225 u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5037,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1126 u85 85) u94 94),(R (R Z5758 u43 43) u107 107),(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨Z2295,Z6713,Z2295,Z2295⟩,⟨Z3503,(R Z7672 u85 85),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z398 1),Z5371,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1365 u28 28) u155 155),Z6006,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R Z2608 u116 116),(R Z6823 u85 85),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4192⟩,⟨⟨Z609,(R Z5499 u117 117),Z609,Z609⟩,⟨(R u65 Z1701 65),Z6224,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2878,(R Z6976 u85 85),Z2878,Z2878⟩,(R Z4406 u117 117)⟩,⟨⟨Z864,(R (R (R Z5621 u43 43) u107 107) u117 117),Z864,Z864⟩,⟨Z1931,(R (R Z6456 u28 28) u85 85),Z1931,Z1931⟩,⟨(R u126 Z3202 126),(R Z7303 u77 77),(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4626⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4688,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z942 u20 20),(R (R (R Z5663 u43 43) u100 100) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1997 7),(R Z6526 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3323,(R Z7442 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z290,(R Z5243 u117 117),Z290,Z290⟩,⟨Z1197,(R (R Z5802 u43 43) u107 107),Z1197,Z1197⟩,⟨Z2403,Z6744,Z2403,Z2403⟩,⟨Z3642,(R (R Z7764 u28 28) u116 116),Z3642,Z3642⟩⟩,⟨⟨Z476,(R (R Z5422 u43 43) u107 107),Z476,Z476⟩,⟨(R u84 Z1431 84),Z6060,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2662 u116 116),Z6865,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4266 u100 100)⟩,⟨⟨(R (R Z703 u77 77) u94 94),Z5534,(R (R Z703 u77 77) u94 94),(R (R Z703 u77 77) u94 94)⟩,⟨(R Z1760 u100 100),Z6296,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2952 121),(R Z7072 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4464⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4962 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1010 84),(R Z5687 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2136,Z6606,Z2136,Z2136⟩,⟨Z3385,Z7548,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z320 71),Z5301,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,(R Z5858 u117 117),Z1235,Z1235⟩,⟨(R u104 Z2485 104),(R Z6772 u77 77),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3820,(R Z7830 u116 116),Z3820,Z3820⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5445 u43 43) u100 100) u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u31 Z1555 31),Z6116,(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨Z2738,(R Z6889 u85 85),Z2738,Z2738⟩,Z4316⟩,⟨⟨(R (R Z754 u77 77) u95 95),Z5566,(R (R Z754 u77 77) u95 95),(R (R Z754 u77 77) u95 95)⟩,⟨Z1821,(R Z6356 u85 85),Z1821,Z1821⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7155,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4528⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4999 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,(R (R Z5718 u43 43) u107 107),Z1079,Z1079⟩,⟨Z2188,Z6652,Z2188,Z2188⟩,⟨Z3443,Z7614,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z362 71),(R Z5340 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5978,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2542 121),(R Z6806 u85 85),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z4086 u43 43) u107 107)⟩,⟨⟨(R u76 Z588 76),(R (R Z5474 u43 43) u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1656 u94 94) u95 95),Z6176,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R u63 Z2830 63),(R Z6931 u77 77),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4372⟩,⟨⟨(R u76 Z803 76),Z5598,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1885,Z6418,Z1885,Z1885⟩,⟨(R Z3118 u116 116),Z7265,(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R (R Z4591 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z5049,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u7 Z1132 7),Z5774,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6717,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3519,(R (R Z7695 u28 28) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5382 u43 43) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1388 u95 95),Z6018,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2617,Z6833,Z2617,Z2617⟩,(R Z4208 u100 100)⟩,⟨⟨Z621,Z5511,Z621,Z621⟩,⟨Z1712,(R Z6234 u77 77),Z1712,Z1712⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z6994 u28 28),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,Z4415⟩,⟨⟨(R u84 Z892 84),Z5630,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z6468 u85 85),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R (R Z7342 u77 77) u85 85),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩,Z4640⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4660 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z904 84),(R Z5643 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u104 Z1962 104),(R Z6492 u85 85),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 Z3301 126),(R Z7370 u77 77),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5209,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5784 u117 117),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u126 Z2377 126),Z6724,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3547,Z7729,Z3547,Z3547⟩⟩,⟨⟨Z440,(R (R Z5387 u43 43) u107 107),Z440,Z440⟩,⟨(R Z1393 u95 95),Z6028,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2629,(R Z6844 u28 28),Z2629,Z2629⟩,Z4232⟩,⟨⟨Z654,(R Z5517 u117 117),Z654,Z654⟩,⟨Z1726,(R Z6252 u77 77),Z1726,Z1726⟩,⟨(R u104 Z2924 104),Z7018,(R u104 Z2924 104),(R u104 Z2924 104)⟩,Z4432⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4712 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z950 84),(R Z5669 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),(R Z6544 u28 28),(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨Z3352,(R Z7466 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z297,(R Z5253 u100 100),Z297,Z297⟩,⟨(R u84 Z1209 84),(R (R (R Z5811 u43 43) u107 107) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),Z6751,(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z3651,Z7797,Z3651,Z3651⟩⟩,⟨⟨(R u76 Z482 76),Z5429,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6076,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2668,Z6871,Z2668,Z2668⟩,Z4288⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z5545,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1765,Z6318,Z1765,Z1765⟩,⟨(R u121 Z2957 121),(R Z7107 u85 85),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4478 u43 43) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4977,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5695 u100 100),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6622 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3413,(R Z7577 u85 85),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z328 71),(R Z5308 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1265 121),Z5954,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u104 Z2495 104),Z6782,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3931⟩,⟨⟨(R u76 Z576 76),(R (R Z5450 u100 100) u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z6130 u28 28),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R u126 Z2809 126),Z6895,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4330⟩,⟨⟨(R Z783 u12 12),Z5579,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1832,Z6376,Z1832,Z1832⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7172 u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,Z4548⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5018,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5741,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2259,(R Z6694 u116 116),Z2259,Z2259⟩,⟨Z3470,(R Z7637 u85 85),Z3470,Z3470⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5353 u100 100),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1338,Z5988,Z1338,Z1338⟩,⟨Z2576,Z6812,Z2576,Z2576⟩,Z4098⟩,⟨⟨(R u76 Z593 76),Z5483,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u1 Z1672 1),(R Z6194 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2858,Z6940,Z2858,Z2858⟩,(R (R Z4388 u43 43) u107 107)⟩,⟨⟨(R u1 Z823 1),Z5611,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1902,Z6440,Z1902,Z1902⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7288 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4602 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4674,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z909,(R Z5648 u117 117),Z909,Z909⟩,⟨Z1969,Z6506,Z1969,Z1969⟩,⟨(R u126 Z3305 126),(R Z7396 u77 77),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z261,(R Z5218 u117 117),Z261,Z261⟩,⟨(R u31 (R u7 Z1149 7) 31),(R (R Z5793 u43 43) u107 107),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u126 Z2386 126),(R Z6729 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3609,(R Z7748 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R Z464 u12 12),Z5403,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1424,(R Z6038 u77 77),Z1424,Z1424⟩,⟨Z2655,Z6856,Z2655,Z2655⟩,Z4244⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z5523 u43 43) u100 100) u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1744,(R Z6266 u77 77),Z1744,Z1744⟩,⟨(R u57 Z2945 57),(R Z7032 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4440⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4925 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z998 84),(R (R (R Z5674 u43 43) u100 100) u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u57 Z2089 57),(R Z6560 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3359,(R Z7491 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z5279 u43 43) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1220 84),(R Z5824 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6758,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3668,Z7812,Z3668,Z3668⟩⟩,⟨⟨Z486,Z5435,Z486,Z486⟩,⟨Z1447,(R Z6094 u116 116),Z1447,Z1447⟩,⟨Z2674,(R Z6881 u116 116),Z2674,Z2674⟩,(R Z4299 u117 117)⟩,⟨⟨(R u7 Z720 7),(R (R Z5552 u43 43) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1790 u43 43),Z6328,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2961 121),(R Z7126 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4492 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4989,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1038,(R Z5700 u100 100),Z1038,Z1038⟩,⟨Z2173,Z6632,Z2173,Z2173⟩,⟨Z3422,(R Z7591 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5318 u43 43) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1274 121),Z5962,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2503,(R Z6791 u116 116),Z2503,Z2503⟩,Z4056⟩,⟨⟨(R u76 Z581 76),(R (R Z5455 u43 43) u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6148,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 Z2816 126),Z6900,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4340⟩,⟨⟨(R u76 Z791 76),(R Z5588 u100 100),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R Z1843 u40 40) u164 164),Z6392,(R (R Z1843 u40 40) u164 164),(R (R Z1843 u40 40) u164 164)⟩,⟨(R u121 Z3059 121),(R Z7200 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4560⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5026 u43 43) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1121,(R (R Z5754 u43 43) u107 107),Z1121,Z1121⟩,⟨(R u76 Z2284 76),Z6708,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3498,(R (R Z7648 u28 28) u85 85),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z392 1),(R Z5358 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u31 Z1352 31),Z6000,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6818 u85 85),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4108 u117 117)⟩,⟨⟨(R u76 Z597 76),Z5494,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u65 Z1695 65),Z6208,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z6964,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,Z4400⟩,⟨⟨(R u65 Z845 65),(R (R Z5618 u43 43) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1922 u117 117),Z6448,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 Z3198 126),(R (R Z7297 u28 28) u77 77),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R Z4615 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4683,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z938 u20 20),(R Z5657 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1993 7),Z6520,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3319,Z7416,Z3319,Z3319⟩⟩,⟨⟨Z269,(R Z5231 u117 117),Z269,Z269⟩,⟨(R (R Z1177 u85 85) u95 95),(R (R (R Z5798 u43 43) u107 107) u117 117),(R (R Z1177 u85 85) u95 95),(R (R Z1177 u85 85) u95 95)⟩,⟨(R u126 Z2393 126),Z6740,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3635,(R Z7753 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u76 Z470 76),Z5418,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6048,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2659,(R Z6861 u116 116),Z2659,Z2659⟩,Z4256⟩,⟨⟨(R (R Z699 u77 77) u94 94),(R Z5529 u100 100),(R (R Z699 u77 77) u94 94),(R (R Z699 u77 77) u94 94)⟩,⟨Z1757,(R (R Z6286 u77 77) u116 116),Z1757,Z1757⟩,⟨(R u121 Z2949 121),(R Z7062 u77 77),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4957 u43 43) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1004 84),(R (R (R Z5678 u43 43) u100 100) u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u121 Z2119 121),(R Z6568 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3376,Z7518,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z317 7),Z5296,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1226 84),Z5854,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z6764 u77 77),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3752,Z7822,Z3752,Z3752⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z5441,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R (R (R (R Z1497 u77 77) u85 85) u94 94) u95 95),(R Z6108 u77 77),(R (R (R (R Z1497 u77 77) u85 85) u94 94) u95 95),(R (R (R (R Z1497 u77 77) u85 85) u94 94) u95 95)⟩,⟨Z2683,Z6886,Z2683,Z2683⟩,Z4306⟩,⟨⟨(R u71 Z736 71),Z5561,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R Z6344 u116 116),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7148,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4996 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1049,(R (R Z5708 u43 43) u107 107),Z1049,Z1049⟩,⟨Z2185,(R Z6646 u116 116),Z2185,Z2185⟩,⟨Z3428,(R Z7596 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z340 7),Z5327,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1288,Z5972,Z1288,Z1288⟩,⟨(R u57 Z2518 57),Z6799,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4072⟩,⟨⟨(R u76 Z585 76),Z5467,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z6164 u116 116),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u63 Z2827 63),(R (R Z6922 u28 28) u77 77),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4360⟩,⟨⟨Z798,(R Z5593 u100 100),Z798,Z798⟩,⟨Z1876,Z6408,Z1876,Z1876⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7227 u85 85),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,Z4580⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5042,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1127 u85 85) u94 94),(R (R Z5759 u43 43) u107 107),(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨Z2308,Z6714,Z2308,Z2308⟩,⟨Z3505,(R Z7689 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z5373 u43 43) u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1370,Z6008,Z1370,Z1370⟩,⟨(R Z2610 u116 116),(R Z6826 u85 85),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4197⟩,⟨⟨Z615,Z5500,Z615,Z615⟩,⟨(R u65 Z1703 65),(R Z6226 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2885,(R Z6978 u85 85),Z2885,Z2885⟩,(R Z4407 u117 117)⟩,⟨⟨Z869,(R (R Z5622 u43 43) u107 107),Z869,Z869⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z6462 u85 85),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3204 126),(R (R Z7305 u77 77) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4696 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,(R Z5665 u100 100),Z943,Z943⟩,⟨(R u104 Z2070 104),(R Z6528 u116 116),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3325,(R Z7446 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z293,Z5245,Z293,Z293⟩,⟨(R Z1203 u20 20),(R (R Z5804 u43 43) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u63 Z2404 63),Z6745,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3644,(R Z7765 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u76 Z478 76),Z5423,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u76 Z1432 76),(R Z6062 u28 28),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R Z2663 u116 116),Z6866,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4268 u100 100)⟩,⟨⟨(R Z704 u94 94),(R Z5538 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1761 u100 100),Z6300,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2953 121),Z7076,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4472 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4967 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1013 84),(R Z5688 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2140,Z6608,Z2140,Z2140⟩,⟨Z3386,(R Z7550 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z321 71),(R Z5303 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1239 57),Z5860,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 Z2488 104),(R Z6773 u77 77),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3823,(R Z7832 u116 116),Z3823,Z3823⟩⟩,⟨⟨Z531,(R Z5446 u100 100),Z531,Z531⟩,⟨(R u63 (R u31 Z1557 31) 63),Z6120,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6890,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4320⟩,⟨⟨Z758,(R Z5573 u117 117),Z758,Z758⟩,⟨Z1822,Z6360,Z1822,Z1822⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7156 u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4531⟩⟩,⟨⟨⟨Z88,(R Z5000 u100 100),Z88,Z88⟩,⟨Z1082,(R (R Z5719 u43 43) u107 107),Z1082,Z1082⟩,⟨Z2242,Z6664,Z2242,Z2242⟩,⟨Z3445,(R Z7616 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5343 u43 43) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5980,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2547 121),Z6807,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4087 u43 43) u107 107)⟩,⟨⟨(R u76 Z589 76),(R (R Z5475 u43 43) u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1658 u94 94),Z6180,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u63 Z2833 63),(R Z6934 u85 85),(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R Z4374 u100 100)⟩,⟨⟨Z808,(R (R Z5599 u43 43) u107 107),Z808,Z808⟩,⟨Z1888,Z6420,Z1888,Z1888⟩,⟨(R Z3119 u116 116),(R Z7270 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R (R Z4592 u43 43) u107 107)⟩⟩,⟨⟨⟨Z194,(R Z5052 u117 117),Z194,Z194⟩,⟨(R u7 Z1135 7),Z5777,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2342,Z6718,Z2342,Z2342⟩,⟨Z3521,(R Z7696 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5383 u43 43) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1389 u95 95),Z6020,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2619,Z6835,Z2619,Z2619⟩,Z4216⟩,⟨⟨Z623,(R (R Z5512 u43 43) u107 107),Z623,Z623⟩,⟨Z1713,(R Z6236 u77 77),Z1713,Z1713⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z6997 u28 28),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,Z4416⟩,⟨⟨(R u84 Z894 84),Z5632,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u104 Z1951 104),(R Z6472 u85 85),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u63 (R u31 Z3229 31) 63),(R Z7349 u77 77),(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩,Z4642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26211 ok26211)
