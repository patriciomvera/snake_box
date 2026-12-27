import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s37593 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3383707) (lf 101165807747104) (lf 90117)) (node (lf 15235113123) (lf 1035913683047874588) (lf 15235113123) (lf 15235113123)) (node (lf 50032947060803) (lf 1117018059967332424) (lf 50032947060803) (lf 50032947060803)) (node (lf 974899) (lf 127554086502408) (lf 974899) (lf 974899))) (node (node (lf 1663115) (lf 94567328989228) (lf 7969849215037097885734) (lf 1663115)) (node (lf 97318390292645) (lf 112157300195368) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510223433) (lf 138004682096648) (lf 6510223433) (lf 6510223433)) (node (lf 210014640652350) (lf 7231790286609372577804) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 5570224147) (lf 11543085096) (lf 7969930293024530235454) (lf 5570224147)) (node (lf 11437512784544503578646) (lf 1008900881645305900) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15034171550) (lf 137999447277600) (lf 15034171550) (lf 15034171550)) (node (lf 3162407) (lf 7674755338759085572108) (lf 3162407) (lf 3162407))) (node (node (lf 88521223348365) (lf 13690912844) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197744801) (lf 1035927976699150390) (lf 141300197744801) (lf 141300197744801)) (node (lf 135805324288167) (lf 138004682096710) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457357) (lf 747680006213517334) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1204359) (lf 1138740) (lf 7674593222366639472676) (lf 1204359)) (node (lf 1026915284114751620) (lf 1035913683316555804) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 1035940071595622476) (lf 44535388921925) (lf 44535388921925)) (node (lf 991349) (lf 91264163037192) (lf 991349) (lf 991349))) (node (node (lf 7526974222789667537028) (lf 4832313355) (lf 127555698245674) (lf 7526974222789667537028)) (node (lf 6936768500368374268044) (lf 918828887084269612) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728659) (lf 1130485979774369812) (lf 1728659) (lf 1728659)) (node (lf 3449251) (lf 7231817308207136849932) (lf 3449251) (lf 3449251))) (node (node (lf 10537312389) (lf 112161729380396) (lf 10537312389) (lf 10537312389)) (node (lf 9076626847213796245654) (lf 1008911876090232884) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17248821409) (lf 1130500274633703462) (lf 17248821409) (lf 17248821409)) (node (lf 3522861) (lf 7969687075554907602964) (lf 3522861) (lf 3522861))) (node (node (lf 10805829787) (lf 125359358771296) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 126450682888250) (lf 5033730115) (lf 5033730115)) (node (lf 61030076801067) (lf 101164465094664) (lf 61030076801067) (lf 61030076801067)) (node (lf 3490139) (lf 972859988790263830) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483134469) (lf 15301927012) (lf 882806693040783396) (lf 2483134469)) (node (lf 127005875298467) (lf 105557411659816) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082885) (lf 16845283336) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781943) (lf 12348604424) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695889) (lf 9329000520) (lf 936845484885590064) (lf 1695889)) (node (lf 1450033) (lf 1008900880973905964) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 1130493676490096662) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 6493992581253686394892) (lf 3162383) (lf 3162383))) (node (node (lf 50031738740763) (lf 16643981364) (lf 50031738740763) (lf 50031738740763)) (node (lf 12684992669) (lf 125351037157428) (lf 12684992669) (lf 12684992669)) (node (lf 13134604257418382426180) (lf 1130517867088445482) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3440955) (lf 1044926382947483668) (lf 3440955) (lf 3440955))) (node (node (lf 87046201075363972919820304) (lf 85769020833820) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907840311491) (lf 126450951569466) (lf 125907840311491) (lf 125907840311491)) (node (lf 7315497005) (lf 81368558239752) (lf 7315497005) (lf 7315497005)) (node (lf 3391851) (lf 828753601236353050) (lf 3391851) (lf 3391851)))) (node (node (node (lf 581639) (lf 94560953106443) (lf 1071984265669754916) (lf 581639)) (node (lf 90068884478223274941366282) (lf 126450682773544) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 137999446966280) (lf 7449747535) (lf 7449747535)) (node (lf 1153058410315186360) (lf 130849266253832) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5436088337) (lf 136347495776267) (lf 118759604551750) (lf 5436088337)) (node (lf 3557187603) (lf 8043699245025388494892) (lf 3557187603) (lf 3557187603)) (node (lf 1558295504352788506) (lf 138001058578458) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162395) (lf 7010555458514021908492) (lf 3162395) (lf 3162395))) (node (node (lf 18143888236557) (lf 16643981370) (lf 18143888236557) (lf 18143888236557)) (node (lf 12886466718) (lf 864791188845625398) (lf 12886466718) (lf 12886466718)) (node (lf 1062975421309026468) (lf 138004682702958) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3195205) (lf 7969930269934786052116) (lf 3195205) (lf 3195205))) (node (node (lf 1335331) (lf 8264961085922410414108) (lf 1335331) (lf 1335331)) (node (lf 44535120453701) (lf 1035940071326974024) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927759) (lf 972859988789870600) (lf 7449927759) (lf 7449927759)) (node (lf 3408249) (lf 936833390257684506) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 155659) (lf 3506559) (lf 882793492593016864) (lf 155659)) (node (lf 55528088969251) (lf 8412634117704157593628) (lf 55528088969251) (lf 55528088969251)) (node (lf 99739700883462732043010058) (lf 1008918473160179788) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13651122103079349665842) (lf 101166075904008) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 80999653353768227677749252) (lf 105557411659787) (lf 909818389160575014) (lf 80999653353768227677749252)) (node (lf 103915460059301) (lf 1026940568519524392) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709085556881) (lf 1130488178260787212) (lf 123709085556881) (lf 123709085556881)) (node (lf 17248821441) (lf 7969660049559096819724) (lf 17248821441) (lf 17248821441))) (node (node (lf 14161191059) (lf 589864) (lf 127556502732868) (lf 14161191059)) (node (lf 105015777091735) (lf 100060390408244) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843297) (lf 1130534359092019232) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 5682272796012252938260) (lf 3309863) (lf 3309863))) (node (node (lf 720662262378037388) (lf 13691076684) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115288670369) (lf 8412724203990356328502) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108013067185963174) (lf 1130534361910591562) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3244369) (lf 792716002487304214) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335435) (lf 12886007872) (lf 765702101304426532) (lf 1335435)) (node (lf 1368103) (lf 864785690750451752) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 123152416637014) (lf 42336231399437) (lf 42336231399437)) (node (lf 991351) (lf 792726996127137800) (lf 991351) (lf 991351))) (node (node (lf 253969) (lf 119855827861562) (lf 855785096081817648) (lf 253969)) (node (lf 8707709974640019669132) (lf 94565113954348) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564352149) (lf 1130494775867523092) (lf 14564352149) (lf 14564352149)) (node (lf 3383707) (lf 7969687071156861091852) (lf 3383707) (lf 3383707))) (node (node (lf 10256777031044682629126) (lf 126455380754476) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12886417590) (lf 5771952180) (lf 12886417590) (lf 12886417590)) (node (lf 1153045214162190496) (lf 1130511269750145062) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3260721) (lf 7010483405318030360596) (lf 3260721) (lf 3260721))) (node (node (lf 10671579287) (lf 126459138850916) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 1008918473160097850) (lf 13624713411) (lf 13624713411)) (node (lf 13355938164705535279146) (lf 936825693675814920) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3440993) (lf 1044949472826228758) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630814725) (lf 16643981319) (lf 127555698196516) (lf 4630814725)) (node (lf 126456052375686) (lf 119852807651368) (lf 126456052375686) (lf 126456052375686)) (node (lf 112713566560397) (lf 137999716098084) (lf 112713566560397) (lf 112713566560397)) (node (lf 1693419988264583256) (lf 130854232637448) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695879) (lf 112157300195339) (lf 1044949474571059248) (lf 1695879)) (node (lf 4362477613) (lf 8043645201829859950636) (lf 4362477613) (lf 4362477613)) (node (lf 66526963769417) (lf 138001058545686) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293455) (lf 7674584201973245181964) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897477251082) (lf 12214517814) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244527) (lf 1026943867054456884) (lf 35738356244527) (lf 35738356244527)) (node (lf 13134604257418382180388) (lf 1130507971886301232) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3244351) (lf 101165002440724) (lf 3244351) (lf 3244351))) (node (node (lf 123705863954589) (lf 8043555121041219354652) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907840311429) (lf 1026926274868215872) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307430383788) (lf 127553281097736) (lf 130307430383788) (lf 130307430383788)) (node (lf 3285391) (lf 765696603746287642) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740061023700435124228) (lf 105562176487464) (lf 7674638259462424887334) (lf 9740061023700435124228)) (node (lf 11544125578) (lf 981890277923356712) (lf 11544125578) (lf 11544125578)) (node (lf 14027448523) (lf 138000520839176) (lf 14027448523) (lf 14027448523)) (node (lf 2056411) (lf 127557308121096) (lf 2056411) (lf 2056411))) (node (node (lf 14026940557) (lf 100066027552796) (lf 972888582535184458) (lf 14026940557)) (node (lf 100067571941522) (lf 918828889097732140) (lf 100067571941522) (lf 100067571941522)) (node (lf 120410684874907) (lf 1130514567479771162) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293467) (lf 1044931879968833548) (lf 3293467) (lf 3293467))) (node (node (lf 18143888187405) (lf 123158187999296) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 8486367065097252634678) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808365607) (lf 936853183950094398) (lf 61029808365607) (lf 61029808365607)) (node (lf 3227975) (lf 7674539171474529533974) (lf 3227975) (lf 3227975))) (node (node (lf 3422871587) (lf 918820090991296540) (lf 3422871587) (lf 3422871587)) (node (lf 44535120453641) (lf 123151745466440) (lf 44535120453641) (lf 44535120453641)) (node (lf 1958094) (lf 765696601867108360) (lf 1958094) (lf 1958094)) (node (lf 3506553) (lf 7969732118148251156512) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548883) (lf 9060401163) (lf 936836688792567840) (lf 548883)) (node (lf 55528894308389) (lf 981870486714236956) (lf 55528894308389) (lf 55528894308389)) (node (lf 113813212455107) (lf 8486484170782192386124) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023603) (lf 936838887815544840) (lf 2023603) (lf 2023603))) (node (node (lf 95118293082253) (lf 5771788299) (lf 7969930279830390702118) (lf 95118293082253)) (node (lf 130303739125901) (lf 1026943867054456872) (lf 130303739125901) (lf 130303739125901)) (node (lf 123159329751184) (lf 1130496974353940492) (lf 123159329751184) (lf 123159329751184)) (node (lf 3219847) (lf 7674521151578461880332) (lf 3219847) (lf 3219847))) (node (node (lf 12013756563) (lf 15033172008) (lf 1044953873959813188) (lf 12013756563)) (node (lf 135802102669463) (lf 1008906378532012084) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585320401323098192) (lf 138001058660388) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3195179) (lf 7969669061156398088212) (lf 3195179) (lf 3195179))) (node (node (lf 846764701413179532) (lf 15301640278) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 7121298999747529801888) (lf 105557948629050) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 136355080093924) (lf 138004683096174) (lf 136355080093924) (lf 136355080093924)) (node (lf 3178841) (lf 936849887629803542) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597603) (lf 1138760) (lf 828759099465662500) (lf 1597603)) (node (lf 56628540153895) (lf 981879282806915112) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388872717) (lf 9150593986731289870426) (lf 44535388872717) (lf 44535388872717)) (node (lf 974951) (lf 882802288551657480) (lf 974951) (lf 974951))) (node (node (lf 253959) (lf 9329000506) (lf 972878686393663536) (lf 253959)) (node (lf 4228259887) (lf 7527091331768779194412) (lf 4228259887) (lf 4228259887)) (node (lf 14497235092) (lf 1130511268542185492) (lf 14497235092) (lf 14497235092)) (node (lf 3260681) (lf 828750301761896460) (lf 3260681) (lf 3260681))) (node (node (lf 86871553228934) (lf 12885426228) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638576115739) (lf 136347495497780) (lf 34638576115739) (lf 34638576115739)) (node (lf 7181492323) (lf 1130522264866586662) (lf 7181492323) (lf 7181492323)) (node (lf 3424565) (lf 7969714097152671875092) (lf 3424565) (lf 3424565))) (node (node (lf 1302679) (lf 136354877866086) (lf 1302679) (lf 1302679)) (node (lf 15235375299) (lf 7114244154) (lf 15235375299) (lf 15235375299)) (node (lf 7315742821) (lf 693635708220506120) (lf 7315742821) (lf 7315742821)) (node (lf 3391845) (lf 7010483408616565243930) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074183301) (lf 85765396856843) (lf 1044942876695887908) (lf 11074183301)) (node (lf 26940786663433) (lf 100060390408232) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886822541) (lf 16845283398) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905775456473) (lf 127556100014088) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1140957193) (lf 1008926169741606923) (lf 127556101013566) (lf 1140957193)) (node (lf 105564995944592) (lf 9150449846254446313516) (lf 105564995944592) (lf 105564995944592)) (node (lf 16711950553) (lf 1130514567211335702) (lf 16711950553) (lf 16711950553)) (node (lf 3227925) (lf 747674508655378444) (lf 3227925) (lf 3227925))) (node (node (lf 120407060603027) (lf 12885426234) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576148527) (lf 864791188308705334) (lf 34638576148527) (lf 34638576148527)) (node (lf 125909316706469) (lf 127555160940592) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375425) (lf 7969849205141493235732) (lf 3375425) (lf 3375425))) (node (node (lf 123708011454621) (lf 918820090991247388) (lf 123708011454621) (lf 123708011454621)) (node (lf 56629748359235) (lf 8412697187890150195264) (lf 56629748359235) (lf 56629748359235)) (node (lf 7449960527) (lf 747680004065902600) (lf 7449960527) (lf 7449960527)) (node (lf 3457393) (lf 7969786158045244817434) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1138699) (lf 9329000488) (lf 882806693175001126) (lf 1138699)) (node (lf 26941055131685) (lf 105560230330408) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 7852310536) (lf 16040714443) (lf 16040714443)) (node (lf 2056429) (lf 5682263784414951669772) (lf 2056429) (lf 2056429))) (node (node (lf 936845490254913676) (lf 112160655638556) (lf 127557845844056) (lf 936845490254913676)) (node (lf 1387172460461588500) (lf 94565114232876) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6241869853) (lf 1130534358689366042) (lf 6241869853) (lf 6241869853)) (node (lf 3522845) (lf 127555697999884) (lf 3522845) (lf 3522845))) (node (node (lf 10478164982626875817996) (lf 136352327729216) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115691421881) (lf 1008906378532159542) (lf 106115691421881) (lf 106115691421881)) (node (lf 61029808136231) (lf 1130534361105285182) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457353) (lf 6125057705276382412822) (lf 3457353) (lf 3457353))) (node (node (lf 11208532131) (lf 864776895194464284) (lf 11208532131) (lf 11208532131)) (node (lf 48933166948361) (lf 136347495612488) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449747505) (lf 84667093172232) (lf 7449747505) (lf 7449747505)) (node (lf 3375485) (lf 7674593220167616217120) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138821) (lf 327691) (lf 1044949473497317408) (lf 1138821)) (node (lf 125905692565667) (lf 8486484144393913319452) (lf 125905692565667) (lf 125905692565667)) (node (lf 981897982156300426) (lf 8486511192379956658252) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1859795) (lf 792724797103849480) (lf 1859795) (lf 1859795))) (node (node (lf 112710479093893) (lf 125351036878859) (lf 792726997603581994) (lf 112710479093893)) (node (lf 103915728511117) (lf 819749693805723692) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839151171) (lf 1130511268005314572) (lf 5839151171) (lf 5839151171)) (node (lf 3293443) (lf 6272586616372495335436) (lf 3293443) (lf 3293443))) (node (node (lf 10182836931262867980292) (lf 16643981352) (lf 127557845057606) (lf 10182836931262867980292)) (node (lf 135802505322647) (lf 123151745237044) (lf 135802505322647) (lf 135802505322647)) (node (lf 17248821465) (lf 1130514568150859812) (lf 17248821465) (lf 17248821465)) (node (lf 3375405) (lf 7231817312605183361044) (lf 3375405) (lf 3375405))) (node (node (lf 4228128799) (lf 123159932829786) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933327044768) (lf 1035933474257109050) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16644907236) (lf 720652908340805640) (lf 16644907236) (lf 16644907236)) (node (lf 3359067) (lf 882787995034877974) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409359877) (lf 1138774) (lf 7674638258362913259556) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 94565113888808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827885064449117683724) (lf 1117012562409242714) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7986798647) (lf 972874282441244680) (lf 7986798647) (lf 7986798647))) (node (node (lf 81605370723245044590002182) (lf 105560230330379) (lf 1044939578966261808) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 864785690750566444) (lf 7449468971) (lf 7449468971)) (node (lf 47834326425623) (lf 1130517865612050452) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195149) (lf 7453205258689818394636) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 15033172020) (lf 1269787) (lf 1269787)) (node (lf 1414164371814563866) (lf 1026932871938015284) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15369789603) (lf 1130507971483648042) (lf 15369789603) (lf 15369789603)) (node (lf 3424567) (lf 1044925283435839508) (lf 3424567) (lf 3424567))) (node (node (lf 53328528777233) (lf 918820090991149084) (lf 53328528777233) (lf 53328528777233)) (node (lf 55530505183301) (lf 1117012562409111610) (lf 55530505183301) (lf 55530505183301)) (node (lf 893005) (lf 792714901499052040) (lf 893005) (lf 893005)) (node (lf 3408231) (lf 7969714100451206758426) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1105927) (lf 1008892087498440732) (lf 1044946175230820388) (lf 1105927)) (node (lf 1400875) (lf 105557411708968) (lf 1400875) (lf 1400875)) (node (lf 1062963875027648652) (lf 137998641561608) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 141303956185273) (lf 127556502716424) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2214731785) (lf 123152416636939) (lf 972885284000301124) (lf 2214731785)) (node (lf 12886352016) (lf 1035922479140896812) (lf 12886352016) (lf 12886352016)) (node (lf 50033349713947) (lf 1130493676758532122) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227927) (lf 7453250294686092181516) (lf 3227927) (lf 3227927))) (node (node (lf 981870491076804746) (lf 14630469690) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 96111964126363120197550110) (lf 981884780365168694) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 130307497435301) (lf 16845832262) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506497) (lf 936830091722801172) (lf 3506497) (lf 3506497))) (node (node (lf 1008911880453079196) (lf 819740897981153308) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 98530627489893313900199942) (lf 112155958018120) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909391) (lf 882787994900283400) (lf 909391) (lf 909391)) (node (lf 3424627) (lf 972878684917268506) (lf 3424627) (lf 3424627)))) (node (node (node (lf 614411) (lf 864785690750451723) (lf 972878685722574886) (lf 614411)) (node (lf 11068532859376786292772) (lf 981896874993221672) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436465225) (lf 138002668584968) (lf 5436465225) (lf 5436465225)) (node (lf 1941693) (lf 6272559594774731063308) (lf 1941693) (lf 1941693))) (node (node (lf 3422724115) (lf 125354795368476) (lf 7969876249829001691198) (lf 3422724115)) (node (lf 34638307581975) (lf 981879283881033772) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101288655) (lf 1130500274231050272) (lf 15101288655) (lf 15101288655)) (node (lf 3277089) (lf 7969876222341210996748) (lf 3277089) (lf 3277089))) (node (node (lf 103914654638235) (lf 15301640264) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691389089) (lf 8265060179407863906358) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407277777123) (lf 138002265882694) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244363) (lf 7969732112650693017622) (lf 3244363) (lf 3244363))) (node (node (lf 11476983971) (lf 918820090991411228) (lf 11476983971) (lf 11476983971)) (node (lf 12101460473106039095304) (lf 1117012562409111624) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 202317522141232) (lf 87965628104712) (lf 202317522141232) (lf 202317522141232)) (node (lf 3473789) (lf 792721500045443104) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 936849888300892192) (lf 155653)) (node (lf 8338730055520019054755) (lf 85769021095964) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 126450951569480) (lf 58829979623499) (lf 58829979623499)) (node (lf 811091) (lf 747687700647411720) (lf 811091) (lf 811091))) (node (node (lf 1155085) (lf 100059182432267) (lf 882796791127900198) (lf 1155085)) (node (lf 103915728511147) (lf 123151745466408) (lf 103915728511147) (lf 103915728511147)) (node (lf 53331750363153) (lf 666609718516678668) (lf 53331750363153) (lf 53331750363153)) (node (lf 25636552766) (lf 666609715362562060) (lf 25636552766) (lf 25636552766))) (node (node (lf 10134659219) (lf 426024) (lf 1044953873557159998) (lf 10134659219)) (node (lf 105015777091763) (lf 1026915280154820652) (lf 105015777091763) (lf 105015777091763)) (node (lf 123159933730974) (lf 1130514567882424352) (lf 123159933730974) (lf 123159933730974)) (node (lf 3211559) (lf 7969903243938975268876) (lf 3211559) (lf 3211559))) (node (node (lf 103914654638229) (lf 119860458373196) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557171377) (lf 100062672371766) (lf 106115557171377) (lf 106115557171377)) (node (lf 1108016365787996386) (lf 936859781019861066) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3490125) (lf 7674593214670058078230) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335431) (lf 12214919222) (lf 7969741127546529169444) (lf 1335431)) (node (lf 125355399856260) (lf 94561490010152) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132727140427) (lf 1026940568519524438) (lf 51132727140427) (lf 51132727140427)) (node (lf 958565) (lf 936839987327189000) (lf 958565) (lf 958565))) (node (node (lf 7527046280383705464964) (lf 9328721978) (lf 1071957877793341482) (lf 7527046280383705464964)) (node (lf 8707709976289488486564) (lf 94563771777068) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698569923) (lf 1130488178797658132) (lf 14698569923) (lf 14698569923)) (node (lf 3482023) (lf 693631313126834188) (lf 3482023) (lf 3482023))) (node (node (lf 85771907383428) (lf 11543429164) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 1026926274868150324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 141302345441489) (lf 101166210785318) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178801) (lf 1044919785877618708) (lf 3178801) (lf 3178801))) (node (node (lf 10805829783) (lf 126458870415456) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 7114129466) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 855760899175186440) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539291) (lf 127553415725078) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630618117) (lf 15436144742) (lf 101166076182564) (lf 4630618117)) (node (lf 100066766635142) (lf 4832264232) (lf 100066766635142) (lf 100066766635142)) (node (lf 130306155323595) (lf 137998105485324) (lf 130306155323595) (lf 130306155323595)) (node (lf 2039929) (lf 114361557975048) (lf 2039929) (lf 2039929))) (node (node (lf 1302667) (lf 981896878281670732) (lf 972874282441424944) (lf 1302667)) (node (lf 35737416622121) (lf 94565114003500) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332287348809) (lf 1130494776001740822) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211535) (lf 7010501415318493364236) (lf 3211535) (lf 3211535))) (node (node (lf 50031738707987) (lf 12214288438) (lf 50031738707987) (lf 50031738707987)) (node (lf 105565801250972) (lf 1008926169741606964) (lf 105565801250972) (lf 105565801250972)) (node (lf 13134604257418382426148) (lf 138004279935018) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3473723) (lf 765693305211404308) (lf 3473723) (lf 3473723))) (node (node (lf 10625756967207516225552) (lf 774704901304713244) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15369543875) (lf 918839882200711232) (lf 15369543875) (lf 15369543875)) (node (lf 15906676941) (lf 909808493555515400) (lf 15906676941) (lf 15906676941)) (node (lf 3441003) (lf 747682205236772890) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1237127) (lf 3489988615) (lf 828755801064947750) (lf 1237127)) (node (lf 90068884532267570048622602) (lf 7114014760) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5302214727) (lf 137999715434504) (lf 5302214727) (lf 5302214727)) (node (lf 1153058410315055288) (lf 972888576092618760) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 5436219409) (lf 10469310492) (lf 15570763846) (lf 5436219409)) (node (lf 3959873587) (lf 8265060173910305767468) (lf 3959873587) (lf 3959873587)) (node (lf 14698569931) (lf 1130507970409906202) (lf 14698569931) (lf 14698569931)) (node (lf 3195163) (lf 792710504929165324) (lf 3195163) (lf 3195163))) (node (node (lf 15944730714125) (lf 12885491776) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565935550622) (lf 7527136373262611120182) (lf 105565935550622) (lf 105565935550622)) (node (lf 1062977070777794724) (lf 1130511271360757822) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3342661) (lf 1044949472692011028) (lf 3342661) (lf 3342661))) (node (node (lf 2617548835) (lf 8412535038512355262492) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964805) (lf 112157300195400) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040902862) (lf 127553415331848) (lf 16040902862) (lf 16040902862)) (node (lf 3424633) (lf 7674755346455666966554) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 286731) (lf 3539327) (lf 7674728328156437577760) (lf 286731)) (node (lf 55528894275619) (lf 8486421093999130017820) (lf 55528894275619) (lf 55528894275619)) (node (lf 99740291179273090748661770) (lf 112157300277324) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056439) (lf 882795691481792520) (lf 2056439) (lf 2056439))) (node (node (lf 81000833945388945089052676) (lf 105562444922932) (lf 936839987327451174) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 1035947767908483112) (lf 95119232770189) (lf 95119232770189)) (node (lf 123159329751244) (lf 1130491476795719692) (lf 123159329751244) (lf 123159329751244)) (node (lf 3162371) (lf 1044916486805815308) (lf 3162371) (lf 3162371))) (node (node (lf 10403111059) (lf 13690830888) (lf 7969903274725300846660) (lf 10403111059)) (node (lf 135802505339063) (lf 918834384642424884) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332555800609) (lf 1130494776941264932) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326247) (lf 5903633724897170210836) (lf 3326247) (lf 3326247))) (node (node (lf 846764701413228692) (lf 136353133035596) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 141300197695665) (lf 8486511180285328752694) (lf 141300197695665) (lf 141300197695665)) (node (lf 1108016365787996326) (lf 1071971068376105040) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3342673) (lf 7674638250666331865110) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597579) (lf 12885426187) (lf 7453250307880231714852) (lf 1597579)) (node (lf 25841275035683) (lf 94562832187432) (lf 25841275035683) (lf 25841275035683)) (node (lf 51132458688525) (lf 125351439925334) (lf 51132458688525) (lf 51132458688525)) (node (lf 8121147495) (lf 936842186350477320) (lf 8121147495) (lf 8121147495))) (node (node (lf 385041) (lf 119856096297018) (lf 882806693846089776) (lf 385041)) (node (lf 8707709976289488437388) (lf 819749694074175532) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14161584277) (lf 1130496974890811412) (lf 14161584277) (lf 14161584277)) (node (lf 3178761) (lf 1044919785340747788) (lf 3178761) (lf 3178761))) (node (node (lf 10256777044239291965446) (lf 11543593004) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16644513974) (lf 123151745351732) (lf 16644513974) (lf 16644513974)) (node (lf 1859683) (lf 137999849930790) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 7231844334202947633172) (lf 3309873) (lf 3309873))) (node (node (lf 12819095707) (lf 15301689444) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 1026932871938015290) (lf 14161584323) (lf 14161584323)) (node (lf 13355929156955920744490) (lf 972854491231649800) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3490145) (lf 1044953870872805398) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000375941) (lf 16644104312) (lf 1071957877390688292) (lf 10000375941)) (node (lf 1035927981061849222) (lf 123151745187880) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323589) (lf 137999850315814) (lf 130306155323589) (lf 130306155323589)) (node (lf 206716307144792) (lf 104458302767112) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1695903) (lf 123151745466379) (lf 1044953872617635888) (lf 1695903)) (node (lf 4362477609) (lf 8412580083304722071596) (lf 4362477609) (lf 4362477609)) (node (lf 1549291054346977352) (lf 1130507970141470742) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3326223) (lf 7969732107153134878732) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897410068490) (lf 123157516910646) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592315) (lf 1035951066443415604) (lf 4362592315) (lf 4362592315)) (node (lf 128108474425541) (lf 138000521019440) (lf 128108474425541) (lf 128108474425541)) (node (lf 3277119) (lf 936849887495585812) (lf 3277119) (lf 3277119))) (node (node (lf 123708011454623) (lf 8264916049926136627228) (lf 123708011454623) (lf 123708011454623)) (node (lf 15369543813) (lf 918839882871832640) (lf 15369543813) (lf 15369543813)) (node (lf 1957999) (lf 693636807732150280) (lf 1957999) (lf 1957999)) (node (lf 3375473) (lf 7453250302382673575962) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9740205138888510980100) (lf 105557411561483) (lf 7969786164642314584102) (lf 9740205138888510980100)) (node (lf 94569476931722) (lf 1008911876090232872) (lf 94569476931722) (lf 94569476931722)) (node (lf 1712335) (lf 16845832200) (lf 1712335) (lf 1712335)) (node (lf 893021) (lf 127557845057544) (lf 893021) (lf 893021))) (node (node (lf 11879587985) (lf 10469457948) (lf 127556906319946) (lf 11879587985)) (node (lf 1387172460461703204) (lf 1008900880974135340) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1126020317460381850) (lf 936833392740794394) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3375389) (lf 101164465569804) (lf 3375389) (lf 3375389))) (node (node (lf 51129505521685) (lf 125357211287616) (lf 51129505521685) (lf 51129505521685)) (node (lf 175926223028272) (lf 864791191127326774) (lf 175926223028272) (lf 175926223028272)) (node (lf 56631493189671) (lf 1130517868430622782) (lf 56631493189671) (lf 56631493189671)) (node (lf 3260743) (lf 7969687076654419230742) (lf 3260743) (lf 3260743))) (node (node (lf 6644097059) (lf 981870486714007580) (lf 6644097059) (lf 6644097059)) (node (lf 48933166964745) (lf 125351037157448) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040902862) (lf 792718200033984520) (lf 16040902862) (lf 16040902862)) (node (lf 3539321) (lf 1044925284241145888) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548899) (lf 136348502523915) (lf 972865486348402720) (lf 548899)) (node (lf 55528894341157) (lf 85769021210652) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410282221763) (lf 981896876067078220) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056419) (lf 972867685371379720) (lf 2056419) (lf 2056419))) (node (node (lf 112710479126669) (lf 119852807651339) (lf 1044953871946547238) (lf 112710479126669)) (node (lf 103915728511141) (lf 1035951066443415592) (lf 103915728511141) (lf 103915728511141)) (node (lf 123159329734800) (lf 1130500272888872972) (lf 123159329734800) (lf 123159329734800)) (node (lf 3227907) (lf 7969669056758351577100) (lf 3227907) (lf 3227907))) (node (node (lf 14161240211) (lf 15301640232) (lf 972891874627551302) (lf 14161240211)) (node (lf 105015642841239) (lf 1026920777309929524) (lf 105015642841239) (lf 105015642841239)) (node (lf 1585320401323032608) (lf 1130507971080994852) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3244331) (lf 6125012668180596998164) (lf 3244331) (lf 3244331))) (node (node (lf 1302559) (lf 15435874390) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595545776) (lf 918839882200645690) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136355080093924) (lf 666609712007053320) (lf 136355080093924) (lf 136355080093924)) (node (lf 3227993) (lf 972878684648833046) (lf 3227993) (lf 3227993)))) (node (node (node (lf 7158066364012550996100) (lf 13691314252) (lf 7010555471708161441828) (lf 7158066364012550996100)) (node (lf 30239724199971) (lf 1008900880973791272) (lf 30239724199971) (lf 30239724199971)) (node (lf 51132727140365) (lf 1026940568922259546) (lf 51132727140365) (lf 51132727140365)) (node (lf 974935) (lf 96761721257992) (lf 974935) (lf 974935))) (node (node (lf 385055) (lf 136347495383051) (lf 127555698294832) (lf 385055)) (node (lf 7449485359) (lf 8264961094718503436332) (lf 7449485359) (lf 7449485359)) (node (lf 14094467220) (lf 137998641971220) (lf 14094467220) (lf 14094467220)) (node (lf 3293449) (lf 7010483400919983849484) (lf 3293449) (lf 3293449))) (node (node (lf 100065692762246) (lf 589876) (lf 100065692762246) (lf 100065692762246)) (node (lf 34638576050203) (lf 112155958018100) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913024035) (lf 1130534359494672422) (lf 6913024035) (lf 6913024035)) (node (lf 3473717) (lf 1044923084412551188) (lf 3473717) (lf 3473717))) (node (node (lf 1564831) (lf 16643981418) (lf 1564831) (lf 1564831)) (node (lf 1017928978064244931) (lf 1026940568519524410) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 7315742797) (lf 720657306387382280) (lf 7315742797) (lf 7315742797)) (node (lf 3424613) (lf 7231844337501482516506) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221666949) (lf 85765799510027) (lf 936838887815823396) (lf 13221666949)) (node (lf 26940786647049) (lf 918834384642424872) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062963875027697860) (lf 138002668888144) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 136905775456441) (lf 107756837699592) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214731789) (lf 1008926172627337306) (lf 1071961177267748926) (lf 2214731789)) (node (lf 12886352044) (lf 918828887084433452) (lf 12886352044) (lf 12886352044)) (node (lf 16644833497) (lf 936831193717538838) (lf 16644833497) (lf 16644833497)) (node (lf 3277077) (lf 7969741114352389636108) (lf 3277077) (lf 3277077))) (node (node (lf 711654513434574986) (lf 589882) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4228341815) (lf 100060390441014) (lf 4228341815) (lf 4228341815)) (node (lf 130307766132933) (lf 138004279984176) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408193) (lf 882786895523250196) (lf 3408193) (lf 3408193))) (node (node (lf 123708011454609) (lf 981870486713958428) (lf 123708011454609) (lf 123708011454609)) (node (lf 47834058006599) (lf 981890278997311552) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449960495) (lf 765694402843820040) (lf 7449960495) (lf 7449960495)) (node (lf 3482023) (lf 101165405093914) (lf 3482023) (lf 3482023)))) (node (node (node (lf 106507) (lf 136348502523944) (lf 101166210400294) (lf 106507)) (node (lf 26941055131661) (lf 1116998268757737512) (lf 26941055131661) (lf 26941055131661)) (node (lf 1958095) (lf 16844898312) (lf 1958095) (lf 1958095)) (node (lf 2056381) (lf 5903624713299868942348) (lf 2056381) (lf 2056381))) (node (node (lf 1204243) (lf 10469687324) (lf 1071975470918910040) (lf 1204243)) (node (lf 1499191) (lf 8265123224305089069100) (lf 1499191) (lf 1499191)) (node (lf 6510321741) (lf 1130493677161185312) (lf 6510321741) (lf 6510321741)) (node (lf 3178785) (lf 1071957875780075532) (lf 3178785) (lf 3178785))) (node (node (lf 10478164980977407000588) (lf 13690830920) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691421873) (lf 100062672257078) (lf 106115691421873) (lf 106115691421873)) (node (lf 65427854647335) (lf 138001863196740) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490121) (lf 6493992586751244533782) (lf 3490121) (lf 3490121))) (node (node (lf 11476967587) (lf 864776896133988380) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 1008926169741606984) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315529777) (lf 972862187813158920) (lf 7315529777) (lf 7315529777)) (node (lf 3391869) (lf 7969741125347505913888) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204357) (lf 11543830572) (lf 1044953871543894048) (lf 1204357)) (node (lf 125905692565637) (lf 981870487788011548) (lf 125905692565637) (lf 125905692565637)) (node (lf 981896882577490058) (lf 1008918473831350348) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859763) (lf 101166210138120) (lf 1859763) (lf 1859763))) (node (node (lf 112711552835717) (lf 7113965579) (lf 7969786166841337839658) (lf 112711552835717)) (node (lf 130304007577741) (lf 94561892728876) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839151123) (lf 137998105100300) (lf 5839151123) (lf 5839151123)) (node (lf 3318163) (lf 6493947545257412608012) (lf 3318163) (lf 3318163))) (node (node (lf 1243008891726479364) (lf 11543150636) (lf 1071975465952673862) (lf 1243008891726479364)) (node (lf 7010591510958326464662) (lf 7114014772) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272225) (lf 1130517866685792292) (lf 15101272225) (lf 15101272225)) (node (lf 3391789) (lf 693635711173345300) (lf 3391789) (lf 3391789))) (node (node (lf 2080595991) (lf 125358956118106) (lf 2080595991) (lf 2080595991)) (node (lf 9445602263833815416992) (lf 105560230330426) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61030211084363) (lf 738667307118723080) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391835) (lf 7674728322658879438870) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483101701) (lf 14630469639) (lf 7969786163542802956324) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 1116987273641295912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344827939109294114947084) (lf 1026943867457142880) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986667575) (lf 127555160375304) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187979) (lf 112159514787912) (lf 882802288686039088) (lf 1187979)) (node (lf 4228243495) (lf 94562832302124) (lf 4228243495) (lf 4228243495)) (node (lf 65426780905495) (lf 1130534358286712852) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244301) (lf 7674566187574735667212) (lf 3244301) (lf 3244301))) (node (node (lf 32437539397651) (lf 15301640244) (lf 32437539397651) (lf 32437539397651)) (node (lf 1414162721943142426) (lf 1035940071326974004) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007363) (lf 1130511270018580522) (lf 15504007363) (lf 15504007363)) (node (lf 3522871) (lf 828753600833699860) (lf 3522871) (lf 3522871))) (node (node (lf 53330676293661) (lf 1008892084880736284) (lf 53330676293661) (lf 53330676293661)) (node (lf 11953832472922519257092) (lf 1026943867054456890) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 892973) (lf 101165002031112) (lf 892973) (lf 892973)) (node (lf 3424615) (lf 1044923084815204378) (lf 3424615) (lf 3424615)))) (node (node (node (lf 73735) (lf 85769020735499) (lf 7969930278730879074340) (lf 73735)) (node (lf 25841543503907) (lf 112155286781992) (lf 25841543503907) (lf 25841543503907)) (node (lf 1695823) (lf 82471224000520) (lf 1695823) (lf 1695823)) (node (lf 141303956054201) (lf 114354578571272) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3288473609) (lf 1117015861950873696) (lf 127556503666756) (lf 3288473609)) (node (lf 1466419) (lf 94565114118188) (lf 1466419) (lf 1466419)) (node (lf 1558296054712647754) (lf 1130494776270176282) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 3277079) (lf 7969759128750899150860) (lf 3277079) (lf 3277079))) (node (node (lf 981871590588432522) (lf 15033172026) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691372703) (lf 1008906378532044854) (lf 106115691372703) (lf 106115691372703)) (node (lf 1062977070778040516) (lf 138002266783818) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3522881) (lf 972858889278636052) (lf 3522881) (lf 3522881))) (node (node (lf 8265006124671624773776) (lf 7084369465202851627036) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217785703672605851654) (lf 981896874993221704) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909359) (lf 82468069883912) (lf 909359) (lf 909359)) (node (lf 3506547) (lf 7969849208440028119066) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1155211) (lf 94567328710700) (lf 127555698212902) (lf 1155211)) (node (lf 11068532859376786292748) (lf 1008918473160097832) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 53331750395977) (lf 138003205521416) (lf 53331750395977) (lf 53331750395977)) (node (lf 140754267504828) (lf 6493920523659648335884) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 5570207763) (lf 126454307012636) (lf 936853181466984510) (lf 5570207763)) (node (lf 65425170161687) (lf 9150566939844758159404) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101288607) (lf 138001058627616) (lf 15101288607) (lf 15101288607)) (node (lf 3326241) (lf 936825693676290060) (lf 3326241) (lf 3326241))) (node (node (lf 86322065875085) (lf 15435874376) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197744825) (lf 8412634131997808754742) (lf 141300197744825) (lf 141300197744825)) (node (lf 128108608643239) (lf 114357061681222) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342667) (lf 1044925283570057238) (lf 3342667) (lf 3342667))) (node (node (lf 12013854883) (lf 85767678918684) (lf 12013854883) (lf 12013854883)) (node (lf 12101460473106039078920) (lf 1026943867054456904) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 202317387923504) (lf 909815090625380360) (lf 202317387923504) (lf 202317387923504)) (node (lf 3506557) (lf 7969786161343779700768) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 286725) (lf 3441023) (lf 972878685319921696) (lf 286725)) (node (lf 1351717) (lf 918820091662532636) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 136347495776328) (lf 58829979639883) (lf 58829979639883)) (node (lf 811059) (lf 765702099425329160) (lf 811059) (lf 811059))) (node (node (lf 24740957888517) (lf 3892740107) (lf 7674728331454972461094) (lf 24740957888517)) (node (lf 97318390292621) (lf 126450683002920) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553310987325458780586000) (lf 1130484879725854732) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17249018081) (lf 7453151215494289850380) (lf 17249018081) (lf 17249018081))) (node (node (lf 10403094675) (lf 475176) (lf 936856480001867844) (lf 10403094675)) (node (lf 101717107957927) (lf 1035922479409578028) (lf 101717107957927) (lf 101717107957927)) (node (lf 15034073246) (lf 936836691275677728) (lf 15034073246) (lf 15034073246)) (node (lf 3227943) (lf 8781559983183671934988) (lf 3227943) (lf 3227943))) (node (node (lf 103914654638221) (lf 123158993305676) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557171361) (lf 8265123229802647207990) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076870068535266394278) (lf 1130517869235929162) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178833) (lf 7969741119849947774998) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597575) (lf 1105978) (lf 1044926384021225508) (lf 1597575)) (node (lf 1026915284114751620) (lf 819749693805658152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921869) (lf 119853881704534) (lf 44535388921869) (lf 44535388921869)) (node (lf 958517) (lf 972868784883023880) (lf 958517) (lf 958517))) (node (node (lf 7527046286980976582794) (lf 112155286781963) (lf 7969876238833885413418) (lf 7527046286980976582794)) (node (lf 8707655931444491223180) (lf 981879282806980652) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569875) (lf 1130491477332590612) (lf 14698569875) (lf 14698569875)) (node (lf 3514795) (lf 7453178237092054122508) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 119858310889516) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 105560230330420) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622460577) (lf 138001058676774) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211569) (lf 6125039689778361270292) (lf 3211569) (lf 3211569))) (node (node (lf 12819112095) (lf 15033253984) (lf 12819112095) (lf 12819112095)) (node (lf 5570617411) (lf 136347495497786) (lf 5570617411) (lf 5570617411)) (node (lf 13355938164705535475786) (lf 76970511663112) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3318163) (lf 7674755344256643710998) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 15435874315) (lf 936849888569327652) (lf 2483200005)) (node (lf 126455045701766) (lf 112155286732840) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912724082829) (lf 137999045009434) (lf 114912724082829) (lf 114912724082829)) (node (lf 1693419988264583256) (lf 118759604551688) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695883) (lf 1008918475777507404) (lf 127555160555568) (lf 1695883)) (node (lf 35737416605737) (lf 7527136367765052981292) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769431) (lf 1130496975025029142) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244303) (lf 738667309400621068) (lf 3244303) (lf 3244303))) (node (node (lf 85231410240267290920763402) (lf 105565330604086) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 1026940568519524404) (lf 1564735) (lf 1564735)) (node (lf 13134604253569890156580) (lf 1130534359763107882) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3506491) (lf 7969786154746709934100) (lf 3506491) (lf 3506491))) (node (node (lf 10625756967207516209168) (lf 774704902646890524) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15369609413) (lf 105558888218688) (lf 15369609413) (lf 15369609413)) (node (lf 15906676909) (lf 936830091722391560) (lf 15906676909) (lf 15906676909)) (node (lf 3457387) (lf 7969741122048971030554) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1368199) (lf 3489988619) (lf 828759099599880230) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 918839882200645672) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 137999849668616) (lf 7449731147) (lf 7449731147)) (node (lf 1121531562716496056) (lf 127556905418760) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10805715085) (lf 94568469331996) (lf 130854232637510) (lf 10805715085)) (node (lf 12282388643) (lf 8412634126500250615852) (lf 12282388643) (lf 12282388643)) (node (lf 14698569883) (lf 1130511268944838682) (lf 14698569883) (lf 14698569883)) (node (lf 3244315) (lf 7453277316283856453644) (lf 3244315) (lf 3244315))) (node (node (lf 51129237069845) (lf 12885606464) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819284126) (lf 864791189785149494) (lf 12819284126) (lf 12819284126)) (node (lf 1892455) (lf 138001460543550) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 1044953870738587668) (lf 3162439) (lf 3162439))) (node (node (lf 2885984291) (lf 819740901202378780) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 1117004865827602504) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958118) (lf 720660604922314760) (lf 1958118) (lf 1958118)) (node (lf 3449251) (lf 1044953871141240858) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548875) (lf 1105931) (lf 7969876233336327274528) (lf 548875)) (node (lf 29140078370853) (lf 918820093004709916) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291233317385855918090) (lf 8265123241897275113548) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023651) (lf 90164651393032) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017446539126980612) (lf 4832264203) (lf 972868784883286054) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 119853881704488) (lf 130303739125925) (lf 130303739125925)) (node (lf 1008921229322190992) (lf 1130493675819008012) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3187075) (lf 8781316788803793485836) (lf 3187075) (lf 3187075))) (node (node (lf 12013723795) (lf 704552) (lf 7969930296323065118788) (lf 12013723795)) (node (lf 101717107859607) (lf 100061329932340) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555735073) (lf 1130496975964553252) (lf 53332555735073) (lf 53332555735073)) (node (lf 3457321) (lf 675621312663830548) (lf 3457321) (lf 3457321))) (node (node (lf 846764701413228684) (lf 14630469718) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 141300197695649) (lf 1008906379203444790) (lf 141300197695649) (lf 141300197695649)) (node (lf 1108016365720846502) (lf 1130534362313244752) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359063) (lf 7969786155846221561878) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335443) (lf 1105992) (lf 7969759141945038684196) (lf 1335443)) (node (lf 30239321546787) (lf 918828887084204072) (lf 30239321546787) (lf 30239321546787)) (node (lf 51132727140421) (lf 8412724223781565628506) (lf 51132727140421) (lf 51132727140421)) (node (lf 8121147479) (lf 127554757672968) (lf 8121147479) (lf 8121147479))) (node (node (lf 647185) (lf 7114014727) (lf 101166881488944) (lf 647185)) (node (lf 3288719403) (lf 7084369473998944649260) (lf 3288719403) (lf 3288719403)) (node (lf 14564237461) (lf 1130500273425743892) (lf 14564237461) (lf 14564237461)) (node (lf 3211529) (lf 8781343810401557757964) (lf 3211529) (lf 3211529))) (node (node (lf 84023517546408279781031942) (lf 136350985551916) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136352328261814) (lf 125351037042740) (lf 136352328261814) (lf 136352328261814)) (node (lf 6913040483) (lf 1130514568285077542) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 720657308937617428) (lf 3375413) (lf 3375413))) (node (node (lf 1302683) (lf 136354743648356) (lf 1302683) (lf 1302683)) (node (lf 15235326147) (lf 1035940071326974010) (lf 15235326147) (lf 15235326147)) (node (lf 1941613) (lf 127552744161288) (lf 1941613) (lf 1941613)) (node (lf 3514795) (lf 6125039693076896153626) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 85770966990876) (lf 7969849213937586257956) (lf 11074117765)) (node (lf 26940786663461) (lf 100059450884136) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724033677) (lf 138000118751274) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303956300009) (lf 936853181466918920) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 927828394321723526) (lf 7114244107) (lf 104465953243198) (lf 927828394321723526)) (node (lf 91880723694654925561987088) (lf 8486367059599694495788) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1549304248956297302) (lf 1130511268676403222) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3178773) (lf 1044925282898968588) (lf 3178773) (lf 3178773))) (node (node (lf 87421711769747) (lf 125356540198966) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362592311) (lf 1117015860944044084) (lf 4362592311) (lf 4362592311)) (node (lf 128108474425509) (lf 1130514568956166192) (lf 128108474425509) (lf 128108474425509)) (node (lf 3309887) (lf 972878684514615316) (lf 3309887) (lf 3309887))) (node (node (lf 106113677893777) (lf 774704904928591900) (lf 106113677893777) (lf 106113677893777)) (node (lf 1026932878448541828) (lf 8486421113790339317824) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449960551) (lf 720658405899026440) (lf 7449960551) (lf 7449960551)) (node (lf 3408241) (lf 7674611231267590848538) (lf 3408241) (lf 3408241)))) (node (node (node (lf 79791760605864921497911300) (lf 123154362794024) (lf 1044931881713664038) (lf 79791760605864921497911300)) (node (lf 11476942986) (lf 1026926274868150312) (lf 11476942986) (lf 11476942986)) (node (lf 16040730831) (lf 138001460477960) (lf 16040730831) (lf 16040730831)) (node (lf 208914994790492) (lf 130857453862920) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 14027071633) (lf 105563585773596) (lf 972891881070067792) (lf 14027071633)) (node (lf 1387172460461703188) (lf 1026915279752052780) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510321755) (lf 1130517866014703642) (lf 6510321755) (lf 6510321755)) (node (lf 3473693) (lf 936849886958714892) (lf 3473693) (lf 3473693))) (node (node (lf 51129505521677) (lf 126456722931776) (lf 51129505521677) (lf 51129505521677)) (node (lf 175926223028256) (lf 918834384642572342) (lf 175926223028256) (lf 175926223028256)) (node (lf 65428391780423) (lf 1130522266477199422) (lf 65428391780423) (lf 65428391780423)) (node (lf 3293511) (lf 720658408449245206) (lf 3293511) (lf 3293511))) (node (node (lf 3422904355) (lf 1026906483658801180) (lf 3422904355) (lf 3422904355)) (node (lf 48933703852101) (lf 126450683002952) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040902862) (lf 101165404733448) (lf 16040902862) (lf 16040902862)) (node (lf 3187075) (lf 828753601639006240) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10470088732) (lf 127554086813728) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 8265123215508996046876) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8043708269824413548682) (lf 9150566957436944203852) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056403) (lf 127554354970632) (lf 2056403) (lf 2056403))) (node (node (lf 112711552868493) (lf 123151745187851) (lf 1071984265803972646) (lf 112711552868493)) (node (lf 97318390243469) (lf 123152416636968) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 138001058463756) (lf 1728595) (lf 1728595)) (node (lf 3252619) (lf 6051225687487578062860) (lf 3252619) (lf 3252619))) (node (node (lf 7748434236364146507923) (lf 15435874344) (lf 127557308121158) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 5771837492) (lf 100617327796375) (lf 100617327796375)) (node (lf 12986944727638820388896) (lf 1130511269615927332) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3260715) (lf 828747003763834900) (lf 3260715) (lf 3260715))) (node (node (lf 2214846491) (lf 868438) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595545760) (lf 105558888153146) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15638249700) (lf 675616911396012040) (lf 15638249700) (lf 15638249700)) (node (lf 3277145) (lf 127555698081814) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1089541) (lf 1106006) (lf 792723699068698660) (lf 1089541)) (node (lf 56628540203047) (lf 1026915279751708712) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928820162573) (lf 9150612001129799385178) (lf 59928820162573) (lf 59928820162573)) (node (lf 974903) (lf 909823886718533640) (lf 974903) (lf 974903))) (node (node (lf 647199) (lf 918839882200645643) (lf 1071957878195994672) (lf 647199)) (node (lf 3154468903) (lf 8412535047308448284716) (lf 3154468903) (lf 3154468903)) (node (lf 14497120404) (lf 1130514567077117972) (lf 14497120404) (lf 14497120404)) (node (lf 3326217) (lf 7231844329804901122060) (lf 3326217) (lf 3326217))) (node (node (lf 100066162565254) (lf 13690830900) (lf 100066162565254) (lf 100066162565254)) (node (lf 1414164371814629418) (lf 981896874993221684) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504023779) (lf 1130500274902138922) (lf 15504023779) (lf 15504023779)) (node (lf 3522869) (lf 738671707447132180) (lf 3522869) (lf 3522869))) (node (node (lf 1318945) (lf 85765396955164) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 1035947767908483130) (lf 1613893) (lf 1613893)) (node (lf 7315742765) (lf 738671705165299720) (lf 7315742765) (lf 7315742765)) (node (lf 3457381) (lf 720660607472500762) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221798021) (lf 864776894657298443) (lf 972867685371658276) (lf 13221798021)) (node (lf 1333091880732508196) (lf 1008906378532012072) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1062963875027697804) (lf 137998104625160) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136905775325369) (lf 936856480001851400) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3288473613) (lf 119853881704455) (lf 107764488126532) (lf 3288473613)) (node (lf 11879678096) (lf 94563771940908) (lf 11879678096) (lf 11879678096)) (node (lf 1794139) (lf 1130534358420930582) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 1044926382410612748) (lf 3162391) (lf 3162391))) (node (node (lf 8043492070650799079562) (lf 13690830906) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228341807) (lf 918834384642457654) (lf 4228341807) (lf 4228341807)) (node (lf 130307766132901) (lf 1130534360165761072) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440961) (lf 7674728321559367811092) (lf 3440961) (lf 3440961))) (node (node (lf 864779649745649808) (lf 1008892084880834588) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 56630151028807) (lf 9150566950839874437184) (lf 56630151028807) (lf 56630151028807)) (node (lf 909415) (lf 792716001010696200) (lf 909415) (lf 909415)) (node (lf 3539313) (lf 909828290133966874) (lf 3539313) (lf 3539313)))) (node (node (node (lf 221195) (lf 94561490010123) (lf 909828290939273254) (lf 221195)) (node (lf 24741897609229) (lf 112155286896680) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 111058526748680) (lf 1712209) (lf 1712209)) (node (lf 2105581) (lf 6051198665889813790732) (lf 2105581) (lf 2105581))) (node (node (lf 1543675923) (lf 119857237147676) (lf 130857454469230) (lf 1543675923)) (node (lf 34638307680279) (lf 8412697176895033917484) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510321693) (lf 1130494776672829472) (lf 6510321693) (lf 6510321693)) (node (lf 3211553) (lf 7453340366678639755276) (lf 3211553) (lf 3211553))) (node (node (lf 88521223397525) (lf 704584) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691421857) (lf 918834385313693750) (lf 106115691421857) (lf 106115691421857)) (node (lf 13208400242012121219142) (lf 1130522266879852612) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3162443) (lf 738672806958759958) (lf 3162443) (lf 3162443))) (node (node (lf 12013838499) (lf 8486367050803601473564) (lf 12013838499) (lf 12013838499)) (node (lf 12101460473106039095364) (lf 1026940568519524424) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 202317522370640) (lf 127553683800072) (lf 202317522370640) (lf 202317522370640)) (node (lf 3416479) (lf 1044926383752790048) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 11543085067) (lf 828753601907441700) (lf 1335429)) (node (lf 94569074278532) (lf 1008892085552283676) (lf 94569074278532) (lf 94569074278532)) (node (lf 981897982089117834) (lf 9150593979034708475980) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1728691) (lf 855775192826560520) (lf 1728691) (lf 1728691))) (node (node (lf 112711552966797) (lf 136347495333899) (lf 1044931881982099498) (lf 112711552966797)) (node (lf 103915460010125) (lf 864785690750517292) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794259) (lf 1130517865075179532) (lf 1794259) (lf 1794259)) (node (lf 3326211) (lf 828747003226963980) (lf 3326211) (lf 3326211))) (node (node (lf 1243022086335799300) (lf 105564659515436) (lf 1044953874765119568) (lf 1243022086335799300)) (node (lf 9076653869361651925158) (lf 918839882200645684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248821457) (lf 1130534359360454692) (lf 17248821457) (lf 17248821457)) (node (lf 3440941) (lf 7453178241490100633620) (lf 3440941) (lf 3440941))) (node (node (lf 4228112411) (lf 14630600794) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 112155286896698) (lf 1597507) (lf 1597507)) (node (lf 61030211084331) (lf 747674506507681800) (lf 61030211084331) (lf 61030211084331)) (node (lf 3440987) (lf 7969876227838769135638) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630585349) (lf 14630469643) (lf 1044931881579446308) (lf 4630585349)) (node (lf 88859811120685952419553286) (lf 100059182432296) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 100344827939107644646129676) (lf 1035951066711900256) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16712130791) (lf 104465953177608) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187975) (lf 9328836680) (lf 7674728336952530599984) (lf 1187975)) (node (lf 7449468967) (lf 918828887084318764) (lf 7449468967) (lf 7449468967)) (node (lf 12618104419557713788998) (lf 1130488178931875862) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3260685) (lf 7969714092754625363980) (lf 3260685) (lf 3260685))) (node (node (lf 50029725442067) (lf 15435874356) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953559213) (lf 112157300195380) (lf 12953559213) (lf 12953559213)) (node (lf 15504007331) (lf 138000118366250) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 747678906701889556) (lf 3359035) (lf 3359035))) (node (node (lf 10625612834976808796176) (lf 1026906483658653724) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 97926681079912863791333380) (lf 123152416636986) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693645) (lf 855765297221763080) (lf 7315693645) (lf 7315693645)) (node (lf 3457383) (lf 738675005982015514) (lf 3457383) (lf 3457383)))) (node (node (node (lf 188423) (lf 85771235967004) (lf 1044949473765752868) (lf 188423)) (node (lf 58827831877675) (lf 119852807700520) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 137998775795720) (lf 5436465227) (lf 5436465227)) (node (lf 136904835801273) (lf 118753161953288) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5435957257) (lf 125351439925259) (lf 1071964475802632260) (lf 5435957257)) (node (lf 3691421747) (lf 1116987273641525292) (lf 3691421747) (lf 3691421747)) (node (lf 1558296054712647706) (lf 1130496975293464602) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 3293463) (lf 1044928581433901068) (lf 3293463) (lf 3293463))) (node (node (lf 1286173) (lf 15301640250) (lf 1286173) (lf 1286173)) (node (lf 105565935550622) (lf 1035927976698921014) (lf 105565935550622) (lf 105565935550622)) (node (lf 1062977070778040484) (lf 114361558278224) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3547567) (lf 127553281507348) (lf 3547567) (lf 3547567))) (node (node (lf 1008911880453079184) (lf 7527091322972686172188) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 98531217821732469624815622) (lf 1008918473160097864) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449960551) (lf 909809593067159560) (lf 7449960551) (lf 7449960551)) (node (lf 3252619) (lf 882790194058133530) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1269899) (lf 94567060389932) (lf 1071957877524906022) (lf 1269899)) (node (lf 11068532857727317475340) (lf 1026932871938015272) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436448841) (lf 15570214920) (lf 5436448841) (lf 5436448841)) (node (lf 7986864191) (lf 828743704692031500) (lf 7986864191) (lf 7986864191))) (node (node (lf 1812127763) (lf 10469851164) (lf 972881979022819390) (lf 1812127763)) (node (lf 65424633159703) (lf 8412724198492798189612) (lf 65424633159703) (lf 65424633159703)) (node (lf 15034171598) (lf 1130507970812559392) (lf 15034171598) (lf 15034171598)) (node (lf 3178789) (lf 972854491232124940) (lf 3178789) (lf 3178789))) (node (node (lf 103914386186389) (lf 868424) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691323553) (lf 918834386655871030) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805726957799) (lf 138002668585030) (lf 135805726957799) (lf 135805726957799)) (node (lf 3375437) (lf 6494001593950499291158) (lf 3375437) (lf 3375437))) (node (node (lf 15235080355) (lf 981870486714122268) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 1035951066443415624) (lf 1663051) (lf 1663051)) (node (lf 958563) (lf 936836688792256520) (lf 958563) (lf 958563)) (node (lf 3539325) (lf 855785095008075808) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 548869) (lf 3473791) (lf 127555698163744) (lf 548869)) (node (lf 29139809902627) (lf 8265060165114212745244) (lf 29139809902627) (lf 29139809902627)) (node (lf 58829979607107) (lf 981896874993303628) (lf 58829979607107) (lf 58829979607107)) (node (lf 679987) (lf 792723697592205320) (lf 679987) (lf 679987))) (node (node (lf 42334217805837) (lf 9328607284) (lf 7969876236634862157862) (lf 42334217805837)) (node (lf 130304007577771) (lf 1008926169741606952) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085573325) (lf 1130485979237498892) (lf 123709085573325) (lf 123709085573325)) (node (lf 17249018049) (lf 7674512144379207122956) (lf 17249018049) (lf 17249018049))) (node (node (lf 12013707411) (lf 12885426216) (lf 972885277557702724) (lf 12013707411)) (node (lf 105015777091751) (lf 1116987273641803820) (lf 105015777091751) (lf 105015777091751)) (node (lf 14631420062) (lf 1130517866417356832) (lf 14631420062) (lf 14631420062)) (node (lf 3260711) (lf 7969930265536739541004) (lf 3260711) (lf 3260711))) (node (node (lf 103914386137229) (lf 125358016593996) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557105825) (lf 981884781439172662) (lf 106115557105825) (lf 106115557105825)) (node (lf 1071984270166999206) (lf 1130522267282505802) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3211601) (lf 765694404723032086) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1204363) (lf 475147) (lf 7010528450110397169700) (lf 1204363)) (node (lf 125355869642884) (lf 94561892663336) (lf 125355869642884) (lf 125355869642884)) (node (lf 51132458688581) (lf 1117012562409111638) (lf 51132458688581) (lf 51132458688581)) (node (lf 2023543) (lf 127554489204744) (lf 2023543) (lf 2023543))) (node (node (lf 7527046286980775231620) (lf 5771837451) (lf 936842186350706730) (lf 7527046286980775231620)) (node (lf 8707709976289488486540) (lf 1008900880973856812) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564352197) (lf 1130493676355878932) (lf 14564352197) (lf 14564352197)) (node (lf 3547567) (lf 7674539165976971395084) (lf 3547567) (lf 3547567))) (node (node (lf 10256632915856606773254) (lf 125355869110316) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136902151184567) (lf 112155286896692) (lf 136902151184567) (lf 136902151184567)) (node (lf 141302345375905) (lf 1130507971215212582) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244337) (lf 828750302298767380) (lf 3244337) (lf 3244337))) (node (node (lf 1319071) (lf 136354475212896) (lf 1319071) (lf 1319071)) (node (lf 6644359235) (lf 981896874993221690) (lf 6644359235) (lf 6644359235)) (node (lf 13355938164705535475754) (lf 909804095508938760) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3408225) (lf 7969930271034297679894) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630683653) (lf 868363) (lf 972878685588357156) (lf 4630683653)) (node (lf 1035927981061849222) (lf 5771788328) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886871749) (lf 137999447662624) (lf 130305886871749) (lf 130305886871749)) (node (lf 206716307161204) (lf 15570763784) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1302663) (lf 1008918476045942860) (lf 7969930285327948841008) (lf 1302663)) (node (lf 3288703017) (lf 864785692227010604) (lf 3288703017) (lf 3288703017)) (node (lf 66526426882121) (lf 1130500273559961622) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260687) (lf 7453223273088327909388) (lf 3260687) (lf 3260687))) (node (node (lf 85232590831888008332066826) (lf 12214403126) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 1117012562409111604) (lf 35738356244535) (lf 35738356244535)) (node (lf 107598678076771388835266596) (lf 138001058758704) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522875) (lf 882806691967041556) (lf 3522875) (lf 3522875))) (node (node (lf 106113677910173) (lf 7527046286976412385308) (lf 106113677910173) (lf 106113677910173)) (node (lf 13758931077) (lf 981890277923422272) (lf 13758931077) (lf 13758931077)) (node (lf 15906480301) (lf 972858889278226440) (lf 15906480301) (lf 15906480301)) (node (lf 3539307) (lf 7231889373497756303386) (lf 3539307) (lf 3539307)))) (node (node (node (lf 40134926016521) (lf 100059182333963) (lf 792724798580326438) (lf 40134926016521)) (node (lf 94569476931722) (lf 105558888153128) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449731143) (lf 138000118136840) (lf 7449731143) (lf 7449731143)) (node (lf 1153058409375531192) (lf 972891874627551240) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 11879456909) (lf 10469408796) (lf 936859785516154954) (lf 11879456909)) (node (lf 12282388627) (lf 8486421102795223040044) (lf 12282388627) (lf 12282388627)) (node (lf 14698504347) (lf 137999044624410) (lf 14698504347) (lf 14698504347)) (node (lf 3277083) (lf 7969786150348663422988) (lf 3277083) (lf 3277083))) (node (node (lf 51129237069837) (lf 119859653066816) (lf 51129237069837) (lf 51129237069837)) (node (lf 1581121) (lf 8043645207327418089526) (lf 1581121) (lf 1581121)) (node (lf 61029808365639) (lf 1130514569895690302) (lf 61029808365639) (lf 61029808365639)) (node (lf 3211591) (lf 693636810684973078) (lf 3211591) (lf 3211591))) (node (node (lf 2886000675) (lf 864776894657544220) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852103) (lf 119852807929928) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040902862) (lf 738675003700232200) (lf 16040902862) (lf 16040902862)) (node (lf 3473785) (lf 738678304516898848) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 286739) (lf 105562176487435) (lf 1044942876427452448) (lf 286739)) (node (lf 55528357437477) (lf 9150503880653881835548) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291233317385788735498) (lf 8412697194487219961932) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023635) (lf 909817289648668680) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017453136398098442) (lf 112155286732811) (lf 127554489466918) (lf 81000834017453136398098442)) (node (lf 103915460059277) (lf 1117012562409111592) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912791199888) (lf 1130494775330652172) (lf 114912791199888) (lf 114912791199888)) (node (lf 3195139) (lf 675616914617319436) (lf 3195139) (lf 3195139))) (node (node (lf 14161207443) (lf 14630469672) (lf 1044949475913236548) (lf 14161207443)) (node (lf 135802102669479) (lf 981884780365135924) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287299617) (lf 1130500274499485732) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162411) (lf 7674521155976508391444) (lf 3162411) (lf 3162411))) (node (node (lf 846763051944411276) (lf 15033172054) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197630113) (lf 1026920777712959542) (lf 141300197630113) (lf 141300197630113)) (node (lf 136904835916005) (lf 1130534362850115672) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490135) (lf 101165136658454) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597587) (lf 589835) (lf 1044928583044513828) (lf 1597587)) (node (lf 30239724216359) (lf 94563771711528) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928820162629) (lf 1008926170412744794) (lf 59928820162629) (lf 59928820162629)) (node (lf 8121147447) (lf 101166881308680) (lf 8121147447) (lf 8121147447))) (node (node (lf 253963) (lf 7114014731) (lf 936849889374634032) (lf 253963)) (node (lf 3288719399) (lf 819749695013699628) (lf 3288719399) (lf 3288719399)) (node (lf 14497235140) (lf 1130507970007253012) (lf 14497235140) (lf 14497235140)) (node (lf 3227913) (lf 6125039685380314759180) (lf 3227913) (lf 3227913))) (node (node (lf 819742003734659206) (lf 475188) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16644571321) (lf 126450682888244) (lf 16644571321) (lf 16644571321)) (node (lf 7181475939) (lf 1130517866820010022) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 7674566191972782178324) (lf 3391797) (lf 3391797))) (node (node (lf 12819095703) (lf 15435907174) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 112157300195386) (lf 14161633475) (lf 14161633475)) (node (lf 893035) (lf 675621309442588680) (lf 893035) (lf 893035)) (node (lf 3375461) (lf 828750302701420570) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221601413) (lf 85771235426332) (lf 1044939578160955428) (lf 13221601413)) (node (lf 22542605918217) (lf 864791188308672552) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323533) (lf 138000521404464) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303956299961) (lf 972881979022753800) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1187857) (lf 136348502523990) (lf 972881985465417790) (lf 1187857)) (node (lf 106114751766673) (lf 864785693569187884) (lf 106114751766673) (lf 106114751766673)) (node (lf 1549304248956297288) (lf 137998776188950) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3195157) (lf 828753600296828940) (lf 3195157) (lf 3195157))) (node (node (lf 120407194837147) (lf 12214681654) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362592303) (lf 136347495776308) (lf 4362592303) (lf 4362592303)) (node (lf 130307497681093) (lf 1130517867491098672) (lf 130307497681093) (lf 130307497681093)) (node (lf 3350935) (lf 127555698065428) (lf 3350935) (lf 3350935))) (node (node (lf 123705863938193) (lf 85766739230748) (lf 123705863938193) (lf 123705863938193)) (node (lf 47833655337027) (lf 918839884214009920) (lf 47833655337027) (lf 47833655337027)) (node (lf 909419) (lf 738672804676943880) (lf 909419) (lf 909419)) (node (lf 3441009) (lf 792718201510559770) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9740205152083120300038) (lf 126450682626059) (lf 855785095410728998) (lf 9740205152083120300038)) (node (lf 1417261) (lf 1035933474257109032) (lf 1417261) (lf 1417261)) (node (lf 1695947) (lf 138001863180296) (lf 1695947) (lf 1695947)) (node (lf 2105595) (lf 5534689831825006821388) (lf 2105595) (lf 2105595))) (node (node (lf 14027202705) (lf 10469572636) (lf 127557308973136) (lf 14027202705)) (node (lf 11363716796102272647188) (lf 1035922479141011500) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6241869901) (lf 138004279803930) (lf 6241869901) (lf 6241869901)) (node (lf 3490077) (lf 972878683977744396) (lf 3490077) (lf 3490077))) (node (node (lf 51129237020685) (lf 12885770304) (lf 51129237020685) (lf 51129237020685)) (node (lf 175926222913568) (lf 100061330079798) (lf 175926222913568) (lf 175926222913568)) (node (lf 65428391780391) (lf 138004280098878) (lf 65428391780391) (lf 65428391780391)) (node (lf 3342663) (lf 7674566193072293806102) (lf 3342663) (lf 3342663))) (node (node (lf 6644129827) (lf 85769020981276) (lf 6644129827) (lf 6644129827)) (node (lf 44535120437257) (lf 7114244168) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976913) (lf 855768595756695560) (lf 7449976913) (lf 7449976913)) (node (lf 3219847) (lf 747685503771656224) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 1105960) (lf 7969930276531855818784) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 8412697168098940895260) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 927853687049044106) (lf 8412724216084984234060) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056371) (lf 765703198936973320) (lf 2056371) (lf 2056371))) (node (node (lf 95118293049477) (lf 123154631229492) (lf 7010555475006696325162) (lf 95118293049477)) (node (lf 130304007577765) (lf 126450951569448) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107619411) (lf 1130507969470382092) (lf 6107619411) (lf 6107619411)) (node (lf 3260675) (lf 6125012663782550487052) (lf 3260675) (lf 3260675))) (node (node (lf 1220629) (lf 868392) (lf 1071971067906097222) (lf 1220629)) (node (lf 105015642742935) (lf 119852807700532) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272273) (lf 137999715713060) (lf 15101272273) (lf 15101272273)) (node (lf 3309867) (lf 7010456383720266088468) (lf 3309867) (lf 3309867))) (node (node (lf 2214846487) (lf 16643981398) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595480224) (lf 981890277923356730) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16644907238) (lf 693631310173929480) (lf 16644907238) (lf 16644907238)) (node (lf 3342681) (lf 855766397270605846) (lf 3342681) (lf 3342681)))) (node (node (node (lf 872488965) (lf 704523) (lf 7453277329477995986980) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 1035922479140667432) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114947140) (lf 1035947768177016922) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986798679) (lf 936845484885409800) (lf 7986798679) (lf 7986798679))) (node (node (lf 647215) (lf 1008911876090232843) (lf 855780690921766960) (lf 647215)) (node (lf 4228243499) (lf 819749697295401004) (lf 4228243499) (lf 4228243499)) (node (lf 48934106488855) (lf 936830094205911060) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178765) (lf 720652910891106316) (lf 3178765) (lf 3178765))) (node (node (lf 819742003734659206) (lf 704564) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1414164371814629402) (lf 1008918473160097844) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789635) (lf 138001058709546) (lf 15369789635) (lf 15369789635)) (node (lf 3359031) (lf 7674584206371291693076) (lf 3359031) (lf 3359031))) (node (node (lf 53328528793629) (lf 819740897712603164) (lf 53328528793629) (lf 53328528793629)) (node (lf 55530505150531) (lf 119853881704506) (lf 55530505150531) (lf 55530505150531)) (node (lf 893029) (lf 747678904554258440) (lf 893029) (lf 893029)) (node (lf 3539301) (lf 7674566195271317061658) (lf 3539301) (lf 3539301)))) (node (node (node (lf 882795696851353733) (lf 85771235688476) (lf 127554355249188) (lf 882795696851353733)) (node (lf 1333091880732491784) (lf 100062672109608) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1062962225558880396) (lf 81371712356360) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303956185305) (lf 972885277557686280) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5435957261) (lf 1117012562409111563) (lf 936856486981271620) (lf 5435957261)) (node (lf 105564995944592) (lf 1026915279751938092) (lf 105564995944592) (lf 105564995944592)) (node (lf 51133398212635) (lf 1130491477735243802) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211543) (lf 7010528436916257636364) (lf 3211543) (lf 3211543))) (node (node (lf 981871590655615114) (lf 704570) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4228341791) (lf 100061329965110) (lf 4228341791) (lf 4228341791)) (node (lf 128108474179749) (lf 138001461477438) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473729) (lf 909808493555925012) (lf 3473729) (lf 3473729))) (node (node (lf 1008894837821505680) (lf 1026906483658752028) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 56630687899719) (lf 1026926275271098432) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927727) (lf 101165136265224) (lf 7449927727) (lf 7449927727)) (node (lf 3359091) (lf 936849887898239002) (lf 3359091) (lf 3359091)))) (node (node (node (lf 352267) (lf 94567328546860) (lf 936849888703545382) (lf 352267)) (node (lf 26941055082509) (lf 5771952168) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523156041) (lf 138002265882632) (lf 44535523156041) (lf 44535523156041)) (node (lf 2105533) (lf 6124985642184786214924) (lf 2105533) (lf 2105533))) (node (node (lf 1812111379) (lf 123155772080156) (lf 882809985267433534) (lf 1812111379)) (node (lf 30239992635415) (lf 8486484153190006341676) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241755165) (lf 1130496975696117792) (lf 6241755165) (lf 6241755165)) (node (lf 3244321) (lf 882782497476739084) (lf 3244321) (lf 3244321))) (node (node (lf 88521223397517) (lf 15033172040) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389105) (lf 8043699250522946633782) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400242012121219110) (lf 1130534361507938372) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3195211) (lf 7674584207470803320854) (lf 3195211) (lf 3195211))) (node (node (lf 15235063971) (lf 864776897476165660) (lf 15235063971) (lf 15235063971)) (node (lf 12101460469257547055112) (lf 119853881704520) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 202317522370608) (lf 101165807435784) (lf 202317522370608) (lf 202317522370608)) (node (lf 3441021) (lf 828759099197227040) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597573) (lf 1105972) (lf 747687702794911780) (lf 1597573)) (node (lf 125355869642914) (lf 9150593952646429409308) (lf 125355869642914) (lf 125355869642914)) (node (lf 1679437) (lf 1026932872340865100) (lf 1679437) (lf 1679437)) (node (lf 1126035161941164210) (lf 882796790993436680) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 6346382602072256233604) (lf 105557411708939) (lf 936849888971980842) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 94562832252972) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728707) (lf 1130534357749841932) (lf 1728707) (lf 1728707)) (node (lf 3350935) (lf 7010456379322219577356) (lf 3350935) (lf 3350935))) (node (node (lf 10537312403) (lf 11543314476) (lf 1071984269159415896) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 981890277923356724) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101206689) (lf 1130496976098770982) (lf 15101206689) (lf 15101206689)) (node (lf 3457325) (lf 7674539170375017906196) (lf 3457325) (lf 3457325))) (node (node (lf 4228112407) (lf 136354072559706) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 5771952186) (lf 4765294659) (lf 4765294659)) (node (lf 61030076801099) (lf 792710503452475400) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473755) (lf 936831191234428950) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1409392645) (lf 15033491552) (lf 855785095276511268) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 3892740136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114897932) (lf 1117018059967381604) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16712130743) (lf 107764488110088) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302673) (lf 119856096297032) (lf 7969876242132420296752) (lf 1302673)) (node (lf 7449600047) (lf 981879282807029804) (lf 7449600047) (lf 7449600047)) (node (lf 12618104419557713788950) (lf 1130491477466808342) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3293453) (lf 1044923083875680268) (lf 3293453) (lf 3293453))) (node (node (lf 50031738724379) (lf 868404) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559197) (lf 123151745466420) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 1130514568553513002) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 7674593213570546450452) (lf 3391803) (lf 3391803))) (node (node (lf 10625756950164884652048) (lf 1035913683047612444) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13758931139) (lf 125351439925306) (lf 13758931139) (lf 13758931139)) (node (lf 7315693613) (lf 882786895388639240) (lf 7315693613) (lf 7315693613)) (node (lf 3359083) (lf 7969732114849716273178) (lf 3359083) (lf 3359083)))) (node (node (node (lf 319495) (lf 94567060045864) (lf 1044953871812329508) (lf 319495)) (node (lf 90067113590792198824411146) (lf 123151745237032) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 137999044263944) (lf 5436465223) (lf 5436465223)) (node (lf 1153058410315186392) (lf 15569829896) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 3288604689) (lf 1117018060974129252) (lf 114361557975110) (lf 3288604689)) (node (lf 3959857203) (lf 918828887755554860) (lf 3959857203) (lf 3959857203)) (node (lf 1558296054712582170) (lf 1130500273828397082) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 3326231) (lf 828759097855049740) (lf 3326231) (lf 3326231))) (node (node (lf 18143888236565) (lf 868410) (lf 18143888236565) (lf 18143888236565)) (node (lf 12886466742) (lf 100062672142390) (lf 12886466742) (lf 12886466742)) (node (lf 1044961022799544484) (lf 138002669437008) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3178821) (lf 7969903248337021779988) (lf 3178821) (lf 3178821))) (node (node (lf 1008911880453062800) (lf 8043600157037493141532) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 98531217821735768159698950) (lf 1026932871938015304) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960527) (lf 936831191234035720) (lf 7449960527) (lf 7449960527)) (node (lf 3375481) (lf 909811792090808346) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1400971) (lf 1008900883591462956) (lf 855775193363628070) (lf 1400971)) (node (lf 11068532859376786243596) (lf 1035940071326973992) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6510223437) (lf 16846225416) (lf 6510223437) (lf 6510223437)) (node (lf 25636552814) (lf 7010429357724455305228) (lf 25636552814) (lf 25636552814))) (node (node (lf 3422740499) (lf 136349911810076) (lf 127556100079678) (lf 3422740499)) (node (lf 11437512784544503578662) (lf 8486511174787770613804) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123159933730974) (lf 1130511269347491872) (lf 123159933730974) (lf 123159933730974)) (node (lf 3195173) (lf 127552744636428) (lf 3195173) (lf 3195173))) (node (node (lf 103914386186381) (lf 16643981384) (lf 103914386186381) (lf 103914386186381)) (node (lf 141300197744817) (lf 1008906378532274230) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407277777063) (lf 138003205521478) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391821) (lf 828753600967917590) (lf 3391821) (lf 3391821))) (node (node (lf 12013887651) (lf 1008892084880998428) (lf 12013887651) (lf 12013887651)) (node (lf 50033081294923) (lf 123152416637000) (lf 50033081294923) (lf 50033081294923)) (node (lf 974947) (lf 972865486348091400) (lf 974947) (lf 974947)) (node (lf 3359103) (lf 882806692772347936) (lf 3359103) (lf 3359103)))))))
set_option maxRecDepth 524288 in
private def p37593 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd941838d1123cb351c1298c6aa37f19cc33780bf01ca46fa68acd1518c60f9468b4a6184ba17745304d9183660d921eac6730ce2364490a807b07aa46b48f282a3243b07e4136520d86ee4766183835ea35b0f5468e8d33235a093c64051ad87aa347469981e300be364413791ad015202cc0c991d91a12480c6aa836506c246be1798367243545ee8bd82cca35b0f5468e8d3303c6017c90a807b241a36448d68d55050a351403b82b5235e06cc1b2836105e60ddc11b87050fba472436280cd08b602e28d7d1ad1aaa480c68480d9190146b61ea8d1d1a66078c90a807b1b2209bc339867105820a8c136802d23f233c403a91ad2356037c68491f51ac146b690a807b04da008c906845b036603328d5c2af00be02e48e886c506ce1a541af870505e608da1eac1b3242a364414a8d5505163514156807704de19cc33783d502ba47f467891ab235a0d941b08307062e0d9c1cd8cd500ba066c8d751ad87aa05749068d61235a34241bc81d4a35b48546c882951aaa320406d828b1a8a34cc0f3805f23560f540ae91fd19e20134906807b01420ab403b826f23b246b41af8367059a47343918d8d0d1a1134222868b0e1e35dc6c4825f007a0e8409d8014a3db47b438051af8cd247348a88d8ca35748546c882951aaa46ac03281f1235e090a8f4c19b024d0f561b083d523d147de0bb91fca35b48546c882951aaa09441458d4503ce0ab417991f72359486e166917b046d48663f6870087ab06d490a8d91052a35541458d450ce619bc1b0839b07aa32028f2c1b323ca0d8290bc7ef0dc548568c98d9123ca484e3398671054e0aac907c07f241d48366c886730ce202ec05f8361059e483415392118556483e0f9826ca41b364405f8361059e35541b391c7018202ec13786730cde19a404a80e901ca10646c68d09073632046c491d9060e016c03c8d33055e09448e6520b88de141a904c7ed0ec9481e37192058fde1b0a901c1a506fa0d826c8cd911ac1480637981bea3ff0d84066836708b606f405c91cf0de547f633491fb80fa055a8e4c6170c16018c0328321239136468fa8d911aaa0ddc1b080bf05a147d60d2837906c136468f18d451b2209c468e8273193e013403d82ad0cd234248ec8c8107aa057404f80bf238e055c1798309060e33c466a8d3301fa079c8fa43d583660ab403b836506c20c1c1b38d3303ce0f528fcc1ab23690f5612880df23b2017c0de86f30dee1a3434a86c10e021abc05c823900de0f546c051f780be08dc380868d0d56036c8ec91f5000601a28fac05f04a2049c11b91f38db61f2438351f1824e01a48f7c6d523db1fb435551eb8fde1b3a8f4cd0906f235828f3c8010fad47961bb8d60a3c701fc13451e1888a10628efc69b0e111f063fa87c0a3bb0c2409751db8e1202e434d86c8a3a719a48e9421f843e007411351d9832619a40ca819719e233548ebc07d23a502c605980b123ab079c11b51ada35a33528e9c10b02b5474616680b90e46473e3f686c0a39b038c16687230d1a1b0405c845f1b01472e025809ea393031c1b251c7817e0d928e2c065238307c412151b784a224028d5d1ab1a6536466c891c1236e19746b051c380ca07c412247d18bee1a8e35187d0a38324b48db84c1068a46f28dfc39b06c146f63148681237744c432251b7923e363c8db8d80a373007c018821ca36f0fac64046a98ffe1aa43f8c7f10cd946d633491b380fa056a8d8c13f19e144ce3149132a35f0c1c6b051ad861235828d5c25119011ea606583608e77132424087a88d4f1a9c39d518fa31e1cf28d4c1fb03fa187a8c3c33f230d469e3158644a34b18a434151a38fc246863fa872e8d431f8c350875506d5467e31b83d70979467624e84b0a32706cc1b045138cda144c8c987f2a33718fc34383270cc51a963d586a50eb20db28ccd16500651d463548750a32f07cc0268220a32b18d4341473790021cda8c9c7f50f4d46463ff918f90021cb28b3c2ed0e6319b48b38730a31b17541eb9116a317044430f479990021e623ecc1d10a511e76304879d0fca1f623c6c8010f1946263f28730a30f0734049818ca30b170c1e28452a3071344342865ea30319fc2fa87ff10021f2a3d4c645092714443f187e50f51122e24580c1092545fe3428666a2fb048c0168222a2f71c043f68722a2f302fc06084fea2ef0cf433d51758182032c0eb517387ce397a8b8c7c90db545be06280c9006545b62db916b8c4615248b4c66d0f66459e3f287f6a2cb07d40fb861ea2c702048b0c46f0839457e23980cc83bf069c27f41d983be02fc0ec515d8a3e456e2358490a2b303ac1c482d88a4f149c33d51578a3a19ea8aac46b092202fc2815153834e07540eb914d8d1219ea280c0810752453227ec501019613f28a8c1a70a3e453e2358502a29b11042348414a29719b41b587f30fea1d4a8a4c3410cf5451e30a9145867e19ea8a1c4db0cda1e648a0c8010fe1099e0fc8266a27f18843238543227b1f843d8c7f50f6144ee336871f0fa61fe289cc615226f171c33d513589da1372899c6470d0244c63ef912f90021ffa896c11302a944ae31084c90c951926310862f0c9144a624f84a10065174e2e885d30171449e2dd82c90bf5092e0fc824aa24b13b4891c49709b544868908b6f09922dfa890c4c5098e2dc2322c6210c89) (ReplayFast.packedGroup 6 0x4bc636480b8a5df338c8df8ccaa5db480c9094cc999924bae8df8ce0a5d3189416f82eca5cf10746b352e184da34e296ec36725c24b72972d2e117354b8e1bb8ce0a5c30d4c1a58b6aa5bf0dac3a8c7510e794b761a68b5ea5b707441cb52d9a4a6178e2b285e2a5af18cc34152d585be0baa969c07d04d14b460d58364a59f09641c491f70d22324c13a8d0ea37f06a48df52cd80fa19a401b8039192e32bc082817b02b14b2e1718353066d48b6072922ca59311b42f447ff90021ffc8d252af8d9e1fbc35640afa55a0f5405792aea58f33742d18ce8815f0b049568d47015e34941288c6aa55b11cc2f4529988da03328eec2ad055e347a8e5c4730a0546de9618364815f02bc160924f08e602bc16085e9249d46ae08291f8a2f702fc06191ca988331048bd8c8502be32228bdc16902c2328a620cca519ae058c64542278c4a4a62057d17b015e47d48f18673251e089c00d91f9245e46dc8d58251255a31840268051031a315462c816911c9218603181af23b9089e8f1886123f248bc05791f5251e45ec2e58345236e46ac12892ad188231fc30a9133125a197411392c58aae12ba8dbd1b718cd46ae0f392c12355218605788612587032c2f44861805a02bc8fa928f22f60abc02f836106ce0874956886123a24b0622d85e8a2f747d415791e3032602a495e836506c20bcc1848367251646d4016801b043a4ab48bd80b0a557340c0cb8cd0a5330b7c94c40af8d1a02bc0c982af00be478c33492ab15f228e45618251255a05046338c7f18be079c8da8261005a006c01780f3020a1c4c110916318b21f742ab8c770d2631bc1d0804700294a2e9458cbd032a32fa95ec19319ee06540cb8cdd237e3312955c5cf07a91a36160868ca47348e42f05289824e03f407a8ca28bc3017c36387070172178411f4b0584c202e490287108e1f1fb43874691a5564a24648468da5820f54927868d0d22119c639469187aa493c960868d01be017c1598d472586319c03b80b9257a1b0c3488711258a0b1c309860b18e615c42c68b04a58b079c03b82b304de484c13085a318ee478491a52c380fe09a4136826f24260a2c01681e1255a47e48d5807518bd1a3612888190d1a177c48b4695a52200dc034468d84a2037c02f82b301721b04362868d0d2a1aac3828069122e00142ee8238a57b017c15980b90d8a1a5438292bca583493c1ea8d470c26182c8fa8c6104a216346808571152f173c54b52bf80fe09a4136826f03c246aa95ec5d524a54aee01b808aa573079c2b8823ea56f017c8ea823d0ae234f295ac7dd0e094ace0938cc4a563036c06a8c54a55f173c51c52ad849a094463152ab84ee09cc68652a98be2341a953c6f7252b1f74357413580c604d2943c05f04a24a1a927d24f035e0c241b2524f9a8e493c95383d50cd2330c94a819719ea4544952524f80e201d403b8cdb1a3e06ac92752a781b6319294acd47198601741ea929f056602e436086c50d1a1a5437986d9252a47d467a52a58be234ba94ad29500ba19a409382f306be0d9c0e192a38a1213f2950c5a31a594a7e2338d2aa53b017405c923f02594a5607980fd25294a6e07180b8a5330bac8c78336a52f200439e5295a3f2336a949c0cb06c94a4633480810832326c2228d7ca51f037c06d8c60a51b189417591a30c8d4a2e0cb819b19ad4a261388c8ca50f00e403452858c2e182c0d291f506420d92941cd2d0ae235e2940c7ef0d7149fe17991d4a4fb336c2b88ce6a283182433691410fad1aa63548682a4f7188435491a4a4f344bc3d751e78c12479c3d7527781d249d6026809ea4e71fbc388523da47a1c12938c1d1073549be02f9252960b173c582526d832a0584935c0b9011649a636087ed0d6d499e2e78bc08ecb00dc34d806d04721aac009868d0eca0f6a8f0c46923c148c623284671af11a7e3b780b90d3e1b2a34dc7010e121a3434d86ab0eda48c2932c6c50171498e05c86c10d8a1a3434a86ab0ed248c6918806ca4c302e41ed86c524bf1f743b4525d851609a292dc7090f4a1db292cc05f00c234aa92bc2b30be219a46978d7d24a6119c384869b0eda0f6c1d1920b1b0949560f0826ca4a7079c11c51e180f619a48f052518cd2141a927d1b5249b00b4136524b80be08dc8ea81e104da34d290ad1f719f1474e2338d4aa37f01f48e94d47a37e484c8f192151a8e34da924c6d9024d351e90a86730cde351c1cd9192a46f03f491d4d479a8e0f548df92152426069491b8c94a48f01a40018126a46f01941399247249248dc066524981da17c46af5247810222042d18d5aa48b022416686b90e4b1fbc3924d47a42a351a90fc08108d2033290ac3071b2146fe032921503e2487c0d991bea48748fc05c523ba47602e2920c7dd0db129c62e78a70a47f1b6491ec7dd0d8948ee3639239a2e2049a8dfd1bf00f601941ea80cd1a8e48de2f8846b1abd48d62f88c788e571a6c39552338be233b2918c00707b548be03a807719b948ae026821ca42b01ec90e806507aa19cc33781b306c20d941b38307062e46fc1cd80cd23ee48549158d371992351c67082b9033601d422d805d23a2036c635522b9a8e48ac688522d80f606048e5522b84e234da914c7ed0da9489e02e803b01b2489603492238172473e8e786aaa443019490fc30704851b9e3e486e6a42b)) (q (ReplayFast.packedGroup 6 0x63402d8193263e345436a87ed0d561b6c3e487070476093c12886d90fba1b9407e815d028a4cd4687825903664bfa99ad319263a34340d993351a2508ee06c81930196016c8f88069055e0ad415e80050076343c11d93190aca17b46a2531f81b206b40c9931f23e20abc15a8cdf2632337298fc1ad04a2093c98f5351a54606fa98fd31f19bd4d3e33981b5035a06340ae80d9024a064c06580c300b619a466d807501fa345436a86db0db21fb43e487dd0d561b1c3728145028e4d3c696841923c211246958d2f1a520fa401e806aa69f01d40c986170c1606cc1928d2725ba0d2420280b8a69b0adc1568d48a6970adc6b25349857e35129a3d2df1a1a470606391c0a68b1594122534386ce0b629a0c0cb24ab15fc2f652478186475411b925519ed47c602d92470f4a1c2411b800f000a47c2923c05b0d661b74923523da47a08f299fc66906962d6299eccf7259e33ca99dc0bf01b20344679931119154ce61b3826f05a14cde6a482f9198d4cd607e819b00ee0ccc17c81451a2a4904372520fa5ba2e6a902c0150172481434747178f4a1c5a687cd0f241e34d2999c103265d4cb69968cf0a59f07cc967413380c604ca998c41d1a314cbe03181b102614cb61998d44a64f018c0819326a65707cc153486182062182994c063264f068c098476f8e9e1dba992c0e72632347c15b8d2726370ddc16c531980f60a14134531588b64a7c2f48d32a4d349a405c531383e60872983c6c30171481e19980b9240e0512957c03900b603640af806b255e046297fcd350666352296fc07f243932560ae816124ea3252967c07f050209aa944d2a7037948861838396a3f307c491051e586660512653c0370072329c64292751959469694a86ba9a2b03f40934ca58666097a651c4ed092e13725a7c1ab06c11f8e2f48d54844f01dc12f4157a5ee1cbc11387e302ad2c965838b1b84aa1c343f347e3a37e01f433986170c1619c40d091f725da1f8c18f4b078c424bfa423d1b5020a0642113c847044e3444113884702ae1cbc0d092d31a1a24fc49592cf2631211e39792f7108e08748df86170c1600b40f891f906492b3e162836e908f01f4339866900360144026815902b606840c847e3864a48748ac82a6844f089c0ab473d86960daa113c917044e188497f87e30fca1d5412982050e5e46fc03e92f7036a068439e91b523ee00b458d92d3108e08341b78b25259e0e2469a48478e5e01f410281a123ee46d40168b1b1255089e48b8253040a1cbc8df807d25ee055c0da81a1236a47dc016873d108e083458d8ac3160e089c1938ace963719cc338826d0551211e97b8b4f16360c9c592836f0696328a39ec6170c160c7c90191e4844f0d2c16f8227066e094c96f42078bd234220abc72f035a4bdc944873d064e0d9c02d872f00fa0bcc3348157236a0574079810512be24fc4d982df040e0d546528d15108e049a68ac19f234a0cdc401873f8fea1cfa423c0390daa1fb4366811a86ab016c06c8197037a049c92086f6840f4a2439e872f127e211c4af91bf122e19cc3378cbf01b2081c663839704a60d1411342078e5e46fc65f807d0cd2055c0ae92f706ce245c30b860b06ee4bf419292ef198206641aa8207041a48740de8cc526361be239ed2890e5e46fc03e92f70ce619a430b860b0cde0e6c18f91ab0356055c97e819101ce185c305872f237e4bdc18f91c90642245c8fc802d048a00bc00d807d0cd206ac0ab83450cde257c49f82df066e1cf440087df260e26cc330858f12fa26ac16a8211013a0f3468a53078c4a4bfa944c917251225bc983836b04a64c6449f530792be328e3a9875b0fea1d7439f880b066e18043414c45817e0b62397d2f7122e19cc3378c4519be1cbc62f825119c2336c1838ce3072e4a22397cc5f262a311466f891704a63364677872f194601441288cdb03e23384111855719ca00f497b931319c60c3465e819f0562016c42381a70a364c1a98acc4519be245c1298cd919de1cbc651805104a2336c0f882230aae18542574c4598be4c5497193150e5e311497b86170c164c9418f832712be26cc49f82df05da1cd43ae87eb25fd4c9698a872f1946040c97b89170ce6185c3059325063a336c1c4824f19b20144091818d01ce4c42992d2f7061a3382991c0eb05b14c568c99314a6431c5c3d286bea63f336498ec0e7052a0b42989c30724064c4a98dc7c90e2a098293ac07b01ce0a5493a5317a406337a397c93f262e1cbc98cc95f12de0d2c11353178e5e245c6708c5f04a6093c66f8cdb241a4c56671928992be0d2c4b7472f98be4bdc6708327022e31144af8847127e26cc39787f50fc24bfa397c2df00b6311497b82f3122e1cbc39f82eb066e0cec103820d049e0d541ab826119b61c4c18687dd197a1b64944531399b6094466f46998e2e00543d28698a6230a5416a530f8c8e4c3633687e10fea1fca985c3c50ac14c26399870d8fa61c32983c6690a06454422d8ced19ce03741f491cf8172473c03552f792be4bdc1a9894ea60b018c0818132a60717a466a52f7a5ee257a980c37706bd4bde97b894ea5ff18a432352fd80fa19a40ad81570ce600b400d8105043a0a540c8524fa49e348297dc8030f371fd43cd52f98b1e15722c2c5cb0b094bde8ca88030fea1cfc96552f585960daa979c7e50fc5) (q (ReplayFast.packedGroup 6 0x174e69982bb1ae108ee8ed8238840f081c0d686170c1606cc0d88325199632f4661823b04a2093c6638cc1259e331419992c319aa174c11885dd16bd174e10381b1198608ec1288cc7258606b465e81b31996093c66092cf198a0ccc2e986130c1616345e045d38362081c96185cf19a908ee10381b1198606cc66581a7197e185c3058325019608ec96e93112606174c0d68cbd00ea0aec06c81930196016c35f87090f4a1b2435980b9080a1184233869519a11afe15d834d046d08ee10381b11986174c0d98ccb0576032c02d823b047215942f68cd50ae2333a2e9c0c303c2079c1368cc48477016c10381b10366332c0d68cbd034e32fc06c80750c2e182c1928193019619cc33787090f4a1b2411d839725ca174c981423b8362081c0d38cbf01b206b465e8075198606cc66582bb0326016c38487a50d9202e438287dd0e261afc065823b198a079c19982650bbe4c0a11dc1ad036232f403a81a7197e03640618269263209bc9a98c86840f064c02d823b1ada29349ae82bb05f24cec992820701a2069c36d924719161c1498c87dd19ee1d24970420783260be415d933b264a01d4065805b034e491c38487a50d9202e4103933d88ce340236dd325068a19cc33781a7072e1b6a992c1ad26494cee0d69325049e094417c82bb0326032c02d8075034e33e499d933d03ce0ccc1ac87490e961f743e487050bc208fc2f18d08a6bb08ec9ac4a4d847629349acc1a7036633f2526c3671ada08ec0d686db26491c561a58a4c8db701d417c82bb032602fc02d81a71a2a1b6c3e487070e2a491c128824f19f24cf4168935583ce0ccc99fc26f04bd4cd63ee86d91a294c960d38cd6a62b14942484b57869a2d5a988c34d267d2d9e3348b6706a62e5a6b6c23b034e33d211dc1b304751c9e02881228dab09bc8bd46af80b6093c01d806884774c5406c81ad0326016c357872726ae08ec6718d4901fa34541aa86d502ba05843f68d6d192e1aac03592750076344a11dc7270d5e049430b860b064a4c540d680cb0476055c2f485cf19e108ee0c980d9057647c412781b50196016c33986690cde01d407e8d1506aa1b6c36c87c90fba08ec3638749072e02e41ac85e9066604fc98f85d1170d1c9e35781ad262a03640c9805b19b6349c07e8d1526220d5436c8c8f02ba057c3ee8ca90e9245ec3938d1f056e4b8619983588d5f06d409281ad0c2e182c192931501b2016c3578cdb1a4e4c44647932502ba4b8469386730cde0e5c97292c30b9e34ca393c26f00b64c641458d211a160ac4129803b059a01a494a8726a64b4c4464781ad19b64c5406c8193018606f495d86f906a20ccc3e48d1f0e5209b4134931903e609bc6908d0b04a60b32988c1ad19b601d498a80d90326030c0b081bd25761be419987c91a3e1af4134826f006e0222970c0750326032c98c92751a3e342c15b833303ca4aec0af8ca922f609bc12f85e90e2234cc3f7929f260d4aee07e8075269e0512357c1b5035a03640c9805b0ce619bc17c8ce300ea03f495d815d031a4cd40de83970dee1be498c87dd0f9234e435786d90d8e0ad409480b925c201ac1e98d64a5c302fc01d93111a254aee0d682f919c601d495d80d9024a064c05f80c300b635b49708d6b26aa00d401b803b007a325c6898d63013e028493a826f08924cdc6b38251055e11748e8531581b204940d68193017e030c02d8367262a0bcc1af932505f2338c03a93351ada4aec9708d6b26aa00d401b803b007a325c6898d63014249d422493371ace0944157845d244601ba9aac1ad19c603f403a80d90196030c02d866900d61aac3f6868b002a0e7420e8d6707463592970cd6d035a338c07e807501b2032c061805b0cd24d5403586ab0fda1a2c00a839d083a13f46b3850925c14d5605f80c3006a00dc01e8c9726b6358a970c1ad19c601d406c819300b601ac35586af0fda1f7434586f7002a06fc1d0935d1ac54aee06181e103ce4b826b6c66926b235ac95d8d6307e235b428b84fca57706b467180fd00ea03640c980cb017e016c9aa81290daa1fb435b86f326ba06fc284848d083e113495d8c96a6bb02fc061815f02c232bc64b804b26b7113405053558cd24d6c27e5335835a0bcc1af82f919c603f406c819300b619a40ae9355037e1bdc3ee86af0db24cd409484fd26b235ac9adc5171ada12dc6b2535987d235929aac66925454cd633981b5035a06340ae82f306be0be4671812501b2016c035806f0076094499a9336a69f19a437187ef0dea4d42992c367262a0bcc1af834d1a4d4c561b380d9035a064c05f805b269e08ec66d80751a2a1b5436d87ed0f921adc35586c7262a02e49ac8d0b007601a41298d211a4a0b44992826f26aa323a9acc0d9017e030c02d935900d200d401b8c8f24ea027c690828b23b94d660d68cdb00ea0d9c06c80bf0586348493a82d1191e09bc9a9c03726a908ee0d68193017e4d5c11d82d919bd08ee0c993570476036402d80751a2a1b5436d87ed0f921aac3638707188a324c9a98037049e01a29abc0d904a20abc8f8535582c2022298fcd45259e347211dc0d9032602fc02d931f00ea345436a86db0fda1f2435586c70e0e08ec128824f05b24d4e0c980cb1a1e079c15a80b9047e474c2b285ed1aa94d3e1b381b5035a19cc0c6934f263e01d433981b5035a) (ReplayFast.packedGroup 6 0x31042ce8333264a052c00780f704be32c4137804f013d167667b815f1955082617a815d041206b410392df245e1f8c0c9805b258632f405c86c70f921d2c36187ef0e221b8c17d80bf018616741998a7102963334008800f1932097c137809f266a0fa464e459d82ba08240d6820725be48bc3f1819300b64b0c65e80b90d821fb435582fb1a8233dc1f48161192249d4686803b00d50bd60ae81ad040e4b7c91787e30326016c9618cbd01721b1c3e4874b0d861fbc38882fb058204fc5388ccd05ea001401d8ca71a1a323436a825e85eb08240d6820725be48bc3f1819300b64b0c65e80b90d821fb4355933d0a1206c42ce82f51a0e314e1f4806a85eb13c409e81ad040e4b7c91787e30326016c9618cbd01721b143ee86d902be4cec650849705e91676104933d0362142410392df035a48bc9618cbd0fc6064c02d80b90d861fbc388813f05f61b143ee86c70f921d2c5388ccd09e204f40ae86d90d821fb43c280bf018632646438cc109720bd46838c8b07d2028420f848485eb08240d6820725be48bc3f1819300b64b0c65e80b90d8a1f7436c86c10fda1bcc3558d1500d6070c17983e925ba36346a08c530b3a168417a533d8cd213f299dc15f1a763282660c1ad040e4b7c91781931a76321e6628c87198245ec8e0c1e5267d34ee02d8128999b058467b8cf303ca09d412f4c99840e4b7c9618cbd0fc60bec0d6922f032602fc0638053009632449928c9894e3081c96f8cbd032602fc06381f1267908260d6820725be48bc3f1819300b64b0c65e80b90d8a1f7436c86c10fda1bcc53892e7267634fc0d38cf7199a331c1d186c30fde1ddc34786c10fda1d7c35587e305f606b410392df245e02fc061805b02ba057c93a8cab1a1a012c01d91c1014234ec20f83e508120ef4036813d0412005299dd2c314e24b9c0d6820725be48bc3f1819300b632f405c86c30fde1c44199934304be09bc99d5343a58629c49738333035a081c96f922f0fc6064c02d8cbd01721b1c3e4874b05f602fc06381e125be32f499ec24305e64d0c1ac533b85f64ce605f82d4a66b06b410392df245e1f8c0c9805b258632f405c86c70f921d2c36287dd0ed20bec05f80c707b61594998c24905a20bcc1b38358a64b016c05c86c70f921d2c36287dd0ed21b0c3f7871107ca0e7c1ed8565048a09240f082f304be4ce41ac5303803a0912973c20725be06b4931c15724934b1c67852318b46103a8e0c0bf01864d6a6a9c3312281331e0d6820725be33740c9805b198d333610392df19ee06b466e819300b632440b08cc78362331468a92bb068e06f265ec2b7269129c63f192c3035a081c96f922f0326032c06380c300b619a420c841d0882478420f8a711a8a34ec15f8cad017129c61ce803114e132b636287dd0ed20e74018805b07ca4d141ed4a71834e06b410392df245e1f8c0c9805b056e02e436087ed0ebe29c467f803d07ca0eea538c1b1056e1f8c0d6820725be48bc02d8a71199a321c65e803d24d929c60d6820725be48bc3f1819300b60adc05c86c50fba1b6436087ed0d56031c5388ce5007a0f940354a719a2a0bcc12147e3a586081c96f81ad0326119c22f8d6d19e235141ea8d8d23c235c40d381b1193e0ccc6848cd502c24aea3a4d2950f110bee10382fb0e9235246a393411aa51d2617d80cb0e92474c3f14407856e0ccc00880130296101c1324749835a081c96f922f05f634d415b819300b602e436287dd0db206b417d8cdf040e4b7c69a83330326016c3398671034e33e40d88cc701fa049c95d82f302ba057c0b08cad19264704151917a85f7032c2f482fa8d93016c93142fb8d924d643a4820725be351c35f86c9035a48bc0c9805b0ce619bc9188a710172069c3628cd719ee0e5c3ee833317361da42d182fa8e931b243a49231834e34223a4c05b035a081c3648d4725be1afc9ac922f03261d2491885a314e202e436287dd0ed20bee53880cb0186016c33485dd034e340c20e8d01073a0ea41ed83e519fd0bd617d82f522811d26917872f0e9248c60d38cf68e93064c19987490e221fbc36180b914e3069c99e474984c60b1453146db840e4b7c69c81ad245e032c061805b0cd200ec0f2801504c20e742d192e68d93081c96f80cb018619cc334866f0ce206d42f48d47072e1afc53886c906d20b2c6b88d391aae1b6c01881f1083a0a8c6b385a314711b6e10381ad19c64b7c9178193018e016c12182f3061a35946658467246d1b2610380cb0bd2351c3378673036a0e5c53892df0d7e06b433886c9246233c46a286db054607c410392df035a4cb46788193018e016c1218d6105e60c341ac8cd5266a1d22923c7dd249148c60d6820725be48bc0c980cb018e030c02d86690bb24744129923104864d1c972803103e2168c9985231835a081c96f922f0326016c2ec80b90d8e1f243a586c10fda1bcc33482f306b2173c3978bd3027e06f2364c1ad040e4b7c917819300b6338c6b885d901721b248e84a71819617a416482c7246229c46b85231858e0b2452c82c70592032c2f481ad040e4b7c538932c8d93094c3628d130d921f748e08ccb0db20bcc68a4d6da46236042318d88998706c46654a4d8d8202e236dc36906662ae2364cd131aae0c348e046bfa69a0ac469c4695a45e33740f3823a8ba7174c15e82bf1a4d)))) (q (q (ReplayFast.packedGroup 6 0x1d40ce805b01721b0c3f787770e221b8c19986130c1616342b68c4ba506499a2b6c5cb0c16184c2c68333056e067403a84d909ae101c2d1840b04ca2f0413185c103ce07bc0f6856d1896450299ac8030cfd4c0e9a3935b00ca085415b8075033a016c05c86c50fba1da436187ef0e221b043f68785066602ac3349335198634c42b2841f0806109498188b104c6141c13780c108e6028c64f5347a68e4d6e9568d88a68f085415b8075033a016c05c86c30fde1c4436087ed0f0a0ccc99a80ab0cd234c420182650a0e079c2398d32a66b02ac334850724bb11ac2398d8c9a6319a41f492a30909085610a86691a5302ac9054215a68a35b492e82bf033a01d402d80b90d8a1f743b4821525be34fc69e86fd8dfa3142689cd131a81314605592508dfb4b7c2358d410ad317546614215a4ba0afc0ce9353027a34a46bc819d00ea34ac26c84d7057e016c05c807f04d209b413781e103e61b143ee87050d821fb437e82bf00b631446a58d1704a200ec10b8215047208dc2db82dd0ad134a603f82bf00ea067402d80b90d8a1f743828cb31a5a4a0c9a38d4c996701d402d80b9074632346908ca980fe1b0c3f7868f0d821fb4355807500b609b40f081f31a1600ec129801500da03dc1f583e5195234c42568d28991b01fc02d80b90d8a1f743b480ab0cd215c4661850708d609b46a781e1196504f603f807500b602e4967931904d209b413781e1027a35e436187ef0d1e1b043f686b700ea016c68b8c9b00764cd209ec07500b602e436187ef0d1e1b043f686b7191a00ec9ac8d2d191e0e8c09e535980b615c4127823a991b1b0c3f7868f0d821fb435b807500b6346464683a3006e04f609e8088a6a70afc03a819d00b602e436287dd0ed234fc68f8d3d26a302ac3348571198635049a7c46b0a0d49769a28d6d1a8a01fc90e8d33068a174c0ce807500b602e436087ed0d564c7c6aa82511b02363e055866924ba0fac1f48d8f1b1a11ac28b8502a4bb01fc02d806d006e00ec64f925d1a394c7e36287dd0e0a351403f921d1a660d142e980ab00b64c7c12781e304da08dc011802d05e60be40978cd4a6970be48f8534985620aec690534784da09440f08238a68b19a4055934388e6141a99fc0fd05f24a7299dc58d0adf15c45e045698ade15a48a053359a1a0224200813d827a005217ac27305ea3432992d17b2406341a927d24f1a494b9e6b292bb86c20ddc6ac522b815635de6938d7706c147961798364a2f70204334917aa383039c22c517b88d203bc653cca7083935de1bb8d249ae30f546b84d6380b634cc6c08d551aee094401e83e500d9344e2f88d349a1b00dc0464cb181b2036c6588d0299ff030416c4ccd8be23532661c45d00b60e8c6614cc780b6330e1f483da998315942f24c9381b60344649413b827602e2659c251047532c69018d4c8fc701fc13680230ce619c403f826904da03340f987e2995b016c0f0801303ce0f6c9a28d2c994f00940664ca184e202ba538c4710bd11f8e07482aa8d3301fc13680310cd211c420e420981ca033209dc6c5252a01b2055c0cb035a04ec06880dd0156322467691e10bd24b9a055c1a70155081e64f91e11b1902ae09d80db01b2081c67c80ab241a33ea055c13b01b2034464580dd1a0e4784681820725be33dc9618d090b4619a467e80ab06660e845db8cff080211345d740ab827603640688c8b01ba341c8f08d03040e4b7c67b92c31a12168c06d8cf9015606b49178cfd066606c465f80fd041233cc0f882952455082602d803b03ca1a64132413b835a04ec67381a70411167666a8d7101fa0ccc0a542098fc64b0c09d80cb04120bee6c08d011ada11840b0929084130824103813b036629c417d81ad25be48bc0c9805b01721b0c3f787110b393266003806a990f483469b4c41a5be34da2cecd6506661672365c6cb01711f8e0d881b3027606b410392df245e064c680934f0fc529c69a592df1a791f8e6678d3d1aca03f48f246db997a32822cec15d1a02057c0b08cb3193649d48bd91c11a2d082610392df1a7a04ee0d6820725be48bc0c9805b25861f8c09d8cf119ba167415c80b882770824961820725be19a409d86db176e06cc69c8d711882168c6b346db8276321c10481930db606cc9ac92bb19951b6e538813d0db529c61048a70827704ec10487e3258606b410392df245e064c02d8c99017206cc650cd39057235c264cc209032619a436087ed0de64d449ac4c87841204940d78cc2988306b410392df245e1f8c0c9805b04124b0c6b88d39057202e406580c7018619a420e8cad0752358a09dc20902761b6c538c1b526b11b6e0d9815d04121f8c96182fb035a081c96f922f0326016c69c8d7119fa0ae40af8161017232bc64b86c324ea45ec3f78d1304de1a3c38886da84131f8c96181ad040e4b7c917819300b632f405c859d034e082236ad159063d16763f192c3040e06b406580c7018619a4973841d195a0ea46724209835a081c96f922f0fc6064c02d92c3197a02e436287dd0db21b043f686f3041216746638cf68b3b08240d6820725be48bc3f1819300b64b0c65e80b90d861fbc38886e305f602fc1998145001e097c13782d485eb107c20c4209835a081c96f922f0fc6064c02d92c3197a02e436187ef0e221b8c17d80bf018e030c0ae82f50412) (ReplayFast.packedGroup 6 0x16c05c86c30fde1ddc3b48d7108de359c1d192568ed3101c96f84730db601d402d80b90d8e1f243a586c50fba1da436187ef0e221b8c0608065027a1bf4199814b0022003c663825f0aca09bc99846fd88de1b143ee876925be4c7c37e8d3e992b355c032830d048600b409b44078156101c22d9250880f314464a840701564aea67dc0ab06c20ddc9018cfa992b101c055836106ee480c64a819519f53256239840707aa02ac1b083771a4a02ac203836505e60d841bb8367240601d402d82bd0ae202e468c86c1049e1fb467d8d110de632540de4d19a47a02e268bc2b523a90bee334845b0156140c09e81390ce635b46be91e10a02454428b818d1ae60bec6bf83f113f9101e2038c51027a19a4309860b08d611cc92e8ba11aee34ba203c40708b63142203c4071a4e02ac3348507027a01d4239846f1aca35c46b385710746330c92b8c9b8ece1b263f78776880f101c22d845f08c217a46c04407815619a42038506883301fc066440d81021062203c19d027a01d402d847308de174c05c86c10d861fb43f787850eee101c6958d2d1a660e8c8e48d30880f01d40ce805b01721b0c3f787770e221b043f686b708de031409e840707d231246bc8d17081a10242d180071935101e03a819d00b602e436187ef0eee1c4437186c10fda1aac30584730c26163423780c9027a1b246bc8d17080e1022364c075033a016c05c86c30fde1b8c09e80ab0cd21b24199814b176a03cc07e857102623352364c075033a016c05c86c50fba1da498f93530ae24b3c3648cc3049e3462933c05b01721b043f686ab00da001411d5257a462102469c84252632325a64dcd3d263209a464d826f0119345e15d80c1018a01d420f8421084a35cc64d9319009e34f49aa80a2880f067403a805b000e101c0368d3d049e4b3c68b522b9a4e356c6b84ca78102329a8e4d231084a347c98c8c8e9933016c64c4d778b1a356e2b885cf186d081e02d8c9907b104f60558207027a033c06c80db01a20374666935d26be480c1b0807b1a0e0ddc23581429a6f17a46b84d01817248fc094413d8cd202ac09e8506999b19a46b5915119f932ce09c8195251633f418b83649923039c9b04c8b8cd245449018d6a978319a454bc0810839050e8e480cc827b081c2398d71027a2e840a185f11a95050e055820725ce04f610384731ae211ac309860b027a35ac0a18d4f1a8e34bc2c6857104a22a5a0a1c0ab040e11ac09e8d6b06c20ddc6af413d840e11cc6b88143027a351c2f88d48827b11cc2358143040e35c409e82b907d211bc22d807500b6184c305858d0ad2098c05c81410baa499a2b4c0ab00b63534696928304a2495a131c6c50fba1da46458cc28287081c2378c910286359c9068d5a8287050c10384731ae204f415c80c100ea168c13185d51781098e2b28cc30ece0b543f7826f0e22098a0a1cc9108de081c055813f028615a46b3836506c2480c179831706ce340c1aa8cd08ad3116c03a820708e635c409e82b900b6050405c86c50fba1da42b44c91840e04f423780ab192232cc6b3836106ee356a659c4730c16184c2c682071ae202ac2d18bc10ae235da648c20708e635c409e82b908de116c03a80ab00b6050405c86c50fba1da4382922b03ce15c4661823f23ca359a09ec473040e04f464892df1a8e34e2648c47308d604f41038d7108de116c309860b0b1a344c643814124ce322e2b885f11a41321e3c38cb319991e1e15982bd1a4104f6103813d25be321c69c413d840e11cc6b8846f08d6116c03a805b0c26182c2c687871896324409e93191a72347c90182bd26a24af434f413d840e325c09e9203032a322a648c6710106109422a8baf0bba2eb23c3c20708b601d40558141027e1e1c10a813d263234e41b083771a6d04f610384731ae211bc22d8c91027a323a3c3c20708e635c4237845b1a7e34b409ec2bd0279085601b842501161ae43f787871a61081e334821501b203741038d7d22a23402905c2f91aeb168c5af4ba188d635f2103c21501b2034406e935f00f6036c9ae935b0666033c05586690c26182c99d850326c217a490582070b1a478420c8d071a5e112428d85711aea2e829b0c06501994cee237933aa6bf19a464e91511915482e33486130c1617a42c6920b22a2340c6848cf50b4615ba905cd851b1a168c905535d8cd233e48a88d4ea6b719a49a3915119ee4c646455347993a4c646a0533b842a037406880db015a016c235925d1b0a353c64e83a32632350419985a303da1fbc3b3933b0baa0f6a99dc06714c507b637187110eee07b2905c6130c164cec6974d7587d60f946ba42158cd202ac9058214a67f0fbc24251c1810219a420e83a9004a1064338917b2382033210ac0ab0cd20854981c45b0a0d15b61b48b9a842b085415b819d00ea016c05c86c30fde1b8c38887770ada4c0c0f68d78a60715b46c3c0ab0cd231242834cad833a01d499f4c4988e636022b6c0ab0cd215b42834c4387d60fa46c385171b0915b610a82b700ea067402d80b90d861fbc37187110eee4c0c0f6856d00ca1b143ee8769066611ac6c283e9195a097c1378ccd03df030416a41ed86660adc0ce807509b2135c20385a3081609944588263083e170400781e503de07b4137867d028a057404391411886312402680a68adb4c0c2e58215056e)) (q (ReplayFast.packedGroup 6 0x98e1318407825e036c06e80d926ba04bc06880dd01b24d6a17dc6691a9e35ac6c6934706662edc2d18d8508de1da217ad2c9025e037406880db1a9e35ac9a38263866604f43348958825f04f4203812f04c615a41ea8d470dc64a7c12882f484c704bc203813d0ce619a433787230ad21b8c37e826306662edc2ef9151072e34241b48b9684c704bc2b4826305f635c23f1d31116cd1c8e0978263080e04f42b486e30dfa0bec33986690cde35c46a2807f243a454469983971a1209441b48a688dfb04bc1318d8d05f7119c17d46e3a3a635522b4d2c1025f101c09e8c4b025e4ab41ea8d470ad20bd633485cf1519097e02d8251196504be6258263080e04f403a805b15ee04bc96f86bf01721b0c3f786e30e221bf439182f51aca2e8435f8af700ea19a41998bb71156052c0a487e3001e03dc0ae825f04de09cc138929111521dde2d18d7885eb1c8c37e826315ee01d402d8c4b080e04bc96f86bf01721b0c3f787770d821fb435b813d0cd22ed46b58d711996359c04091e108d20bd464b4bb58e461bf4131813d015619a4199934f0fc522a665d8c9f1a3a014464747e38cd22edc2e78d8c8e47314409792df04c611ac6a046fd84c62bdc03a805b1896101c09792df0d7e02e436187ef0e221b8c37e87231ad611b42f6857f1add1c8e131813d00ea19a419988ab0296052400780f702ba097c137827304e24b2465c8c9d1a3617a402880c1013d1bf696f8d4108da17b42bf8d42825f098c57b8c4b00ea016c37e85d301721b0c36287ef0fba1b8c38887050fc61c8c6b2813d04c62e842e98af700ea19a41998bb70296003c12f8273252204bc2ced2a11a6504be1318af700ea04f4199814b01e619a445480ab00b609448ea925305e61754097859c8e471f8c6b287e31a561f8c1318af700ea016c37e85d3189604f41288bb50e4617546c04bb58fc634f2391c07f01721b043f687231a3208ec17981e1262209ac13782cc8fc7098c57b807500b61bf42e980b90d8a1f7438286c30fde1c4437186c10fda1aac625813d190e1f8c5da83331a4e35c4128857124a52ed630586130b1a101c09e80750cd22edc455814b02922ed400780f702ba177412f8cbb1ac609bc1398053193e323e074809e8fc7182c37e86130b1a04f4334922b027a098c37e8c8715ee01d402d85d30172312c3f18d1f18a211a465483a31a591f8e09e840704c61bf4643860b0c26163457b807500b6174c05c86c50fba1c1462580ab04a2323c3f186691a8a4adc2b883531769323e09e82630dfa11ac643c60b0c2616343348d2f1ab6363237ec2630dfa2bde0ce819519991bf657b86fd080e4d34625813d00ea016c33480b90d861fbc3718711190e349c19988ab02960524007815d04be09bc1398271191e49dc6854c878d8a1f74382846d00b6094496c46fd9896098c09e86691a5e1bf46b54af7a5922bda620c41f091d2bde62582631a5e35046b582bb00fe09b4134819d03c209bc6204a8b9a96351c6908d550ce619a4309860b0ce215c42c68c37176a2a2c1278d0f04b2168c12e8d4d15ee47841534c4b880e098c6a7846b18a1098e131845f08c2361a37ec2510df915a6128924e84c7098c2b44c4180ea016c05c86c50fba1c1409e825123a208dc179931084c74ab413185f11b0115a62038d4b04c73144203813d04c64b7c2398d47188215a40ce8c868ad304f4203826325be11cc6a38c410db60fa403a805b01721b0436187ed0fde1aac37187110ad2312c1998c878be235c2625c13d00ea016c0a58003001e01b4163825e988319a497f8c951aa915a669a85f11a89098e1f48475080e04f433486130c1611cc2c6878704c606746b885f11a923484620857108de30dc2d185689883016c6908d0f188215c4127869a84c7101c239878700ea02ac02d80b9190e1b143ee870504c60d948d682f32572493a131c40708e61e1c643825900ea016c05c860b0c2616341f4813d1a62344c6938d3308de0ccc1318c4a9a63182c309858d0cd2348497f8d550ae22ed2689c07500b602e436187ef0dc61b043f686ab027a04e4128926700da15c40018d71265a052a3c3c5d30f0e46b2643c6710ce6101c062847508e6344c134826d03e60aac018807500b602e436087ed0d5634c46ab8c871a6609446c74d578cd2106c22485f11ac5344e6898d449a6334846878d5503c64d62659c0c504da09a40f0826f2435322e8ee82b51a413106055836505e603146908d0f049e492a37ec33314b9101e055840708b61bf462085e905f5310637e845b08c61da48bd85e91ad91da68e08d848dfb116c22f845d238235e2203c40701561da437e819d191632ca37ec6fd0ed22e8462846fd815619a428386fd080e1da496f813d00ea016c23983d508d611bc6a08d85057202e466586c90d851bf66288769080e4b7c03a805b08e61b6c05c86fd08d635aa37ec6c30fde1ddc3b48473080e04f403a86fd08d611bc92e8ccb1b091da662884070ed248346ac8769080e02ac1b08367068a480c659813d00ea016c334847307aa11bc62082b901721b0436187ed0fde1bcc3bb84fd0a12332c0e18d0299970e8c9184c41880e483462047698ed2359420392df08e61da409e86691b0234f41998c958b9e2eda3b4c40701561da40ce819b192a332a3b4c40725be11cc36d813d00ea) (q (ReplayFast.packedGroup 6 0x2c6128806719d2050c10a80ab151633741b282f301621c242f485e50f4a11b42b2876d19da330c6734143842a050c2e882f50bbe29c46a345df842a050c2e882f501560d9418b82f306c20d9c96f80810cd2480c2ef91fd02b61c8c203815d01e611c445582b907a9177e0558143042a17443b482f48ba3085405580d901ba1d949928b6685eb050c04080ab0cd2098c17a815b005e107422d84710f0e1b0217ac14304c60854033805b0c26182c66d8ce719be094415782f507aa163423385710d2a21bc95f4143842a019c0ab80ab0cd2174496f836106ca0d9c17983170286177c658876500fa47f40ad8b6702ba03cc90192c91156168c1ea4143842a17440558365062e0c1c1b092df00ca19cc33781430db201f48fe88a91a8e2bde1cd81cd22bd22a633486d900fa02ac0ad80f323fa057410a836505e60d841b39203080e22ac15c877788e60f5236cd2ad1515050e10a85d101560d94183836100ca016c33986690cde1ddc03e91fd02b603cc391839b039a033422d86d9017201dc03c81428db30854055836505e6016c36287dd0db2049c10a80ab06ca0c1c0338cc88e4719a403e80ab02b603cc01691fd02ba08541b2831705e60d841b392df00ca016c90184071156030422d807723fe02e43918cbe8eef08542e880ab0ed30d94183806719c1174610a86170c1617443b291bf16ce2d3c968837706411d9606d80d9042a019c98b8cd68ba3085405586690c2e182c2e8836106ca0d9c179876500fa46fc8fe815b250a0c840ae802d01e60ddc1368c8b11551d9610a80ab06c2019c66d82af25c6337a2e8c765042a019c0ab87690ba20f523b4d2c10ecb1d94360c66900fa02ac0ad80f3005a47f40ae91bf042a016c1b08365250a09b41b382f3115601dc05c86c10d8a1fb43ee86f30db206f40938cbe8ecb098c10a834500ce337c6748cdb0eca116c2328d368ecb09440338ce900f20854055805b01724afc3628cdd0fba1c1493f836484c7085403380ab0c2e182c1b0836506ee4bac190421580ce02ac334821519c601f40ad802f15ee019c10a815704c6349c96f8d390b464ab46b8472380b61dda131c07900ce08549778ce30cd201f4055815b020a32bc8fe815d04c62d9c9668d49250e1ab43f786b90e46065c67e8ccd23ee325c212808a8e47098c10a8d4900ce338c334807d0156056c0828caf16ce4a1c35587ed0d820abc03c805b0e034c0c05c469f94e219a404080ab0b3a02ac334850700ce33c466f8469246508563348d29042916760ad802f22c10bd603380ab00b611c434c8bc1005e0ea48da8ce519be339c66d8cdd007a0f9406d825100da1aac3f6870125b1085610a8d79255a0bd410a806702ae4b7c6c085a31a790bd610a88a9237e0bd40cf8cce85eb4ab42e98263042a1da44544215a55a098c03381570b3a4b7c54591bf16ce2e5c3918a8b0cd201f4055815b020a32f46b6805b042a34fc65a8077007202e436087ed0d5601ac1f48c430d3e140a10ac6690156141c65e805b00f202e436087ed0de61aac03381570cd201f4055815b020a47f40ae846b0d3e0bd410a85a30eca2e861b481bc8dfb1bf466a4b979a9a34d42d18d548b3b4ab413185d3172e31442ce869e8ed319a403e80ab02b603cc01691bf16ce141c1368768972f35b4033866919e22a2c66f8ce919b62e5c0cc8cd722a248ca5cbc07900ce337c06d8c8c944f28a41a58a2696cf02ac06c80db242a324a35fd34d0d7e34d217ac5df00b632ac6a0803918a5098e0338157015619a4956826319c635c403e815b005e0bd42d18af7a2c2359a17ac2f504c7098c62844078ce619a42034a8b80ce498a131c2630d3d22ae662835519ed1a7e062806702ae02ac334846b24ba11bc6768d8502b6168c016826d1a81098e34f82628eef090c36282f3248d098e062806702ae3124237877704c51da622d806702ae016c455807701721b143ee86d91516168c696876919a12a2e02d8cd50ed234ca455c45b018a016c0a18d1f198a01e417c80b9247e4aca454c06719cd1a7e06480c5255a019c0ab80ab0cd21a7c8df815b005a04141368cbd0b3a09142b2846f0e460fa406e845b018a016c0978143196a01dc01c91ce8b3b031433480ab02b600b413680f3237e019c0ab846f0b3a1c8e0cf8cd519a21bf62d18cc48b3b32f406e845b00ce055c02d87230dfa01dc05c86c50fba1b642ce805b0ae233543b4c2f9024d1c8e06e845b018a016c0978d891a5a050c3918cd08ecb34248fb8c9e8e4701dc0f382f924711bf66a285711a3d1a7e033815719e21a7c96f86fc8d3f019c67882bf07d2037422d815719b615c434f86fd88de4b1a34fc06700b64b3c98c8cd91912093c3b2440780fa47f40ad8021020a101c06645df80ce02ac06c80d101ba341c64e91f719d9101e07380eb03210bee90486aa85eb019c055866919c634e409ec07d0279098e03380ab0cd2339c09e8d3c8287019c055866919d234fc09ed24d02b504be02d80790d3e330a033c0ab027a04bc06780d901b603740338263192633e46a7807b151611b48fa814284c7019c09780d919f5019e20380ab027a04bc06d80d101ba0bd417d866904c6325c6b891e11ace168c546840705ea35c4055813d025e036c06880dd05f6325c8f08d670b4619a40338bf68ad31f543ae875b06dd) (ReplayFast.packedGroup 6 0x1a7e076848e87331e943a64391873219dc1c846958baa30da33ec74f0ef5085620280b906ee31141b0415b8fda1b8205cc0b90809050e03980d504ee010404440b98172050c033815b18ee31b403c81a123fa05d40ae91f7237e019c3348c6918ba4ac462a8c59056201740cf803f0cfa022435c87ef0d8608548a88c788cfb019c137827325a6319a0adc06718da019c63b80b902b64b7c35f8143237e019c634928f18ba31840cf8369035a019c8df8c5d00ba01e433491fd02ba06f437c87c90d8e1c020adc143237e185c30583250cde19cc05c83970651055e07a81268173055c0328143237e01f433486170c1602e40d0815b005a1b5412140b98172101a134c2a901ce0b6205cc15700ca050c0338c7704d2320405c84d980fa06b42b740b980ce4b7c6338465056e46fc62e805d18c2066403c80b101721b0c3f7868f00ce46fc62e805d00f201f433481ad02b64bf463980f3020a318c1d18c5903ca011400a426989b20bd20abc14300fa19a40ab81a102b600b4136814302ae46fc30b860b064a019c63681a123ee04e497b91bf04d210160338c6a84d30e243f180670ce2319463b8c5d18ce0be420185a304d23204964845482af101c0a191bf0c2e182c192815684d309a45b1415782724bdc8df807d00ce319463b8c6118ba0aec0cc82f902ae32042d18c6704da07b601681ad2369055e03c805f00ce4b2463c80b108ba02e436287dd0e0a330411f81e103ce09b4633414382864b7c0f681570bca15fc67741ed8cfa07b495684048cfb07b42cdc0eb0b360b622cfc1a30199166e033838918d513662bf85e483db019c636866f0ce607b41cb814325be13646a68d031a7e0da41998b9b255a173c6c444d9828607b43378673072e13622b6c0bf0182141a26cd2df00ce31a4956856c83db101c0f684d780ce31da0f6d2ad02864b7c917819d25be1b6c03280670cd2320463384650b460ccc4588bb7115a07b43f786c30ece02e4058856f036231746398465074622b403386690baa0f7c25b91550a2e31ea17ac06718fd050e2ce8143080d09a61a586948287050c17a840504d10cc619885d2880b1a442e9866922a20cc6033923484d30bd40a186730c2e182c33783970d3e09a46a68d891a060da40d883250b3d09a634f80c30cde19cc0a1839705ea185c30581b1064a166c13486c10516101467a8c4719f2342465f8cf305f2093438a8330880b09bc30b860b064a1f8c9a4819d00ea135c1b480df25ca101426c859f8b9e4b9226ccd331a3a017c12691d089af185c30583251a42313c6aa93370662173c96e43318fc6135c26c833125c9166e30b860b064a19bc339839726921b4c2cd8cf519ee342465f82f90cf9166e3f184d709b2067403a836901be4b9420286fd00ba02e436387c90e961b642d1859f0b36313468f82f9195a2d443198d528db306746998d4505f24b82369cb9725fe483a34fc14305ea4d240ce80750cd21a7c6968d4d1b12340c1b480df0da61b04283845b0db11b4e6a68d0306d236243378673072e34fc19985cf17351a7e0a182f50cd21a7c2e986c10da63424283846b25510cc62cf859b06622d42369d3490cd21b4c2838d3308d64a92369c0df06d2067403a86690da6119428386d980be01fc235826904de0a2c2f891d1049a346a369c369033a01d4334850700be01fc92e826904de0a2c8e6824d1a391b0603f86730ce24844134469f8cde19cc0a1839705ea1a7c2b6c0671902319c63085a3066615b234fd3490cd22e5c6908d3525fe1b8c6aa88ad176e2e6c1a681ed0fde1c0c95c8d4a85eb4b0c17a45d380ce31a22e8c6c70171085622e929a828716740338c6d00ce31dc34f85d3028619cc30b860b0ba20c940d38215259e4c640c6807500ce19a46328c5d190231846318c5500be0be4232804102c2034c4f2926d0806277a10ac6170c16174419282150d3f4b0c0a146958cd22d7c5ac840316a91a460338c808cfb0ccc6ba421580ce085463345d18362050e0a1859d80ce317a0a1c143080f019c6364143833a01d40a14331866219f48a04143a55a35b492c814300fe09b4011826904de4c6496784070adf03bc20ec46b0199101e0338c7700ce319463c8c6318aa0aec020842501ae098e934808c84bf27641a689e6842b0ccc0338c6518ba482c640414381564ab40a18157a4921cba0a1c0670c26182c6328c6d18ee320419985a30b1a15bc63940b180ce31840708c788157319c033c0ab042a050c0338365062e02c40ab9203251611bc20341578d3e02c6033821502ae351c05580b100fa01948fe83610cde19cc1b2830715ed055e058821500ce02ac1b2831725be480c20385d10eed02c603392df0db1019e0558669016202042ce80b10102098c0a180a90166085403380ab0cd2336c66f815719ba0d841b2826d06ce0bcc018825f0839055e131806719be336c12880b119ce050c05a80a9016608540ab805b0c26182c53883d50b1a49f45308a3724a6484c34d91e107d233b2058c0ab0cd202c403e815b005a09b433480b100fa02ac0ad801b005a46fc131821500ce055c9a283d5172e17448fb9213015e087434845df8f921b4a2e8c14300ce055c95e85a325550bd633493428163098c0a180a90166085403380ab00b6336c66f8251016201fc8f1826d04de0d841b281e1235d))))) (q (q (q (ReplayFast.packedGroup 6 0x17ea6b2c0e90145358e3f08b069ab716c469745a98b5e16a26abc49d096535561a583389aa716e43eb4d4f893a35361e284b29a971d048c492e88b53173c2d44d4983a20e526a2c7970ef9350e3d385109a8314e4019443b88fe16e421d4d3d824212ca69dc5390a6e00ca0b8c4f502e134e6164827a9a6f1fc416f9297067534d63c0879e9a670b7c19d4d3183e609aa694c07900e634a2697c07900ee349a696d2f30f8534ae98686449a5311fc21d417180ea01cc0dd81709a4f14bc2d54d2180be1db492f91df1a3f49940058238841301ec1044d1d80360872649c1bd1926022268dc04f014134662068a970752116268bc051044532a60768ca89a2b0f6c17d806c883b069c076841c9a2748a435b4d0f82d202221acc2b106d24bc41cc83589a1b00f41f283db1a170bec0354d099a0e430c1f890ba9a0f0f941f590be9a0711b42f34cfd8352042c0a94cfb8b8e115a67cc4e5115133de06085e899eb022464981be99e7067c17c812699df04140d0817502a533b60d7813099cb03bc16a4ce389aa13fa670c46b0a09337e26a850699b312742754cd785360e1a668d22d03020a6c6684cd580ee0adc9034cd18532149c1c381d8999f1494245438f86ee331a1c3c38f070e19ea62cc29b18b133361a082d0999714242484cc983c61abc8f68236998f03bc16c4cc58aae166265fc7d3197b00b40914cbb870619ea65cc03707de10c40358cb5a34a022a659d229240132c60d7837706120d72657c4ed0fad167e031859e995b107c0454cab81de123a654c51f03b53296199819d0289327e0d9856e993b06cc8af4c97873e0f6264ac1bf0116324e94086f4991f11cc2f54c8d89aa4542645d2a7037d322616f8334990f10c40454c8182c6046a63fc3cd0062088a63dc2eb23421d4c1b54c7981ca0752191c0e5064531de275850698e70a7c14e867a86f70dec33d4c6f80620f32636c775240131ae28b849098d31e3c0df4c6780460872632c26f0145318e8b2822498c3057408d4c5f80721b3a62ec39f07b5316622780a2854b1d6c33642a1854a19e41504c558b6e1eb23c2c7850909314e0de878f98861bda304c78f0c113146367806a989f06bc09a4c4d86ce0d72625c557043d3126074844d0145311e35d8c438da2046a1d6c66d0eb60db21d5c3ad0756187a5dac04d053e11440514b9780d247bc4ec4b678fee2d8e3d5851095ef0abc12680d5008209dc57b4b51820604c2380c65d0b2d0c8e2488701091d0c6e18d861106452d3e92d83da95ef01cc922426380e6098a11dc05f04752a2e02f8d188bc30af42f04a4d81a649b2097c463025d1a6e030869a9003065c91347fd80ee32923fdc0dd267d1fe603c8cca8feb03dc95747f380a245f20abc19702ad1fbe0cb8d3a8fdb065c9ab47e588be331a3eec0731a191f4e028821c8f930fcc8b947c58cd2458a036c05b00d901a602d806880d7016c035406f80b601ba2a2c6230a89151e3118546828b01d40a2423780be08da046c0730119098603b8260828f01d40a3414b80ea052a1eec06107b90f6e03083da811301cc044440b80f2102a1ecc06107b10f7e03083de829301d40a4423f80be08fa11cc05f047108f602f823c825b0174096412980ba04a2095c05d0255049e02e8126881301e4204408b80e6022a047c073011d0bbe31282ee85db189417642f18c4a0bc2175c62505d5099603b8264881f01e420746478c42191a325c6210c95152631185488a83188c2a045438c46150a3ddc7e50f751ce63f287388f671f943d947ad8fea1fca3bfc7f50efd1c6e3fa871a8d271f7434947938fba1e4a368c7dd0da11dd63f68a4c8d171fb4345475d8fda1dd23adc75d0eb51d1e3ae87468e6b1d7439a47218eba1c82378c75d0de11eae3d687aa8f431eb43d0478f8f5a1e3a3c1c7ad0f051dce3d687728ddf1eb437747bf8fa61f123dec7d30f791e063e987808ee31f4c3b847b58fa61ed234ec8010d391e5e40087be8e9f1d3c3cb478b8e9e1e2a3b1c74f0ec51e563e487948df31f2437c468f8fde1a3a3b0c7ef0ec11bfe3f786fe8cdb1ff433647f78ff619b23f9c7f30cd91f6e3fc866c8faf1fdc33646098fb6182234ec7d70c11005634e80148d2f1a5c00a46938d260052347c68f00291a2e34580148e47036402d872294c30ccc0ce82b706b1279e02f8d1693b303f402e91e88e3f065438f48ad8c4a4b52455c0ed22b910560408414814f01ec05340a380f6028a121c0650485105e04084168837020420d424780ca091a122c06504890926032824884cf01fc133426b80fe09aa275c66909d504de0318136814301ec050409f80f6027a052c07b014904c60318130915301f4896415580fa05520a9c07d02a5056603e815890df0ff410a426d80fe09b2125c06504951f8e0338c7a8f4b019c63c478780ce31ca3bdc06718dd1dde0338c648ed3019c631476580ce31823a6c06718b91d2e0338c588e5f019c62a46cf8d5a1fbc367811a8e4b170c33d4723a51201a238fc07501ee057c0a24711889a123a384c7330e0b1f4c38f470381b64a1a380c44f0a4d1bf61c6867b0b860882371c5c705451b8615880df06d20b3236dc7250e211b6619e91368dab171c22946d3833a017c17c8d148d8f146c0ec46c5834e141a361c65d09a51b0628d86bf834e141235cd1750a09) (ReplayFast.packedGroup 6 0x1946db80bd05760abc6de931b1b710bf60cb85d125e21be48ef82fc865b371c6dd865d00ca36dc62b81e303d607a46da87af0fbe155c2a2864511bd0bf60cb823f05e60cb41b381c283d307ac0f4869c820301946db80631b5e315c02c8811119e0bf41d282bb05f2499494e925f002203fc08083df0ae615ac9d943a598ae44ca17ec571057a499492f83df00220e9c1d2929d05fa0bdc9d9c6450d3a1f7a9d8c4b710694ebe28d851f1b8e0f9c6e253ad8a1247ca9d5c33f02454ea629785b10a854e9e29a855ca6934d2471353a58c960fec3b9c7730fd14e8e2cc85970a6a15829d0c0bd0b32171416a539f80ea29329cec52d0a814e6e15d934aa733155c68b458ba3420bc22c3c58b0c1a161a9cbc0c7017a0772878d0f107d6438a9cad0db07ca438a9c9d0df27230f9486b533ba66e4cea9c7c187013d4c662ab9318988f05a46234fb5a71e3ed40b18eb6a71f05a40af8ea2a71b48a4093538b8aa619ea9c4c6290cfd4e1e1278816a70b0a64168412b85f20aec09553838b8e027422c5381874610229bfc0c7004246ca9bec0c726f70dc41b153798fc24dde8d082eaa5174a2c3254de59b2e36cc6c981611b61365e6cb8d9902c637926cbc16902be365a9bac2130b7e1522623cc4701154dce9b68e409a2b004c0028d14a6e3018c6f1536f807a01ac1de87610d594a6e2df929a9b7f36fc1f483ef1ea536fe6e083e11b7d4db61f483ef21a94a9631f832725494dae240883e98f70b7463d536985960dba7b8c4b71ee134361cf8d0ca6cf01947109365a03e094c833536380ca0f9c1f98e20a6bf0194711902104a641a29aec24d049e38e29add27f05d50eee1cf83baa6b30be41b19100a3e703240638504825b08fc8f9812ca6af031c05e81dd067e075a9aac5e90b154d4e2ea867ea6a30d9c9a2534f86d64d363ad880aa693093471d5347802e008c2e185c70449361e1a08d86a68b02f416c533f908620b41eb8834a677019470d906504a6407299bc251049e40c2998c251102d4cb629a8588a64b3904990c24f20854c7e12890aca633005c0118222a62f032405e8490840f1ac43b583e9040d4c46157823a8d371a6c11c530f835204c2981c2bd04714bfe06580c103b94bf606085eaa3931124374c3a90829139627291b28d7b46a41214145866609cc35e81450006003c8e446bd8dd21b9c38b86bd0ffa00140444e2b84de09cc1358e2aa3930ab48e452fb8762187a977c107003a048a975c0bd01760ea40298032a5cf0ad411f52e582f635e2971c17d1af14b860c692dd832204148d952db8fb61efc2d2479f8f7e1e7a014c065048a00a406652d98fc21ec42a052d58d1245da968c63f0b2a197a966c60505dd4b1e2978540a58319e433a92daa57f069420c52bd8bca0f5295dc5c1010e1f6c3c0843e8f8716dc2e7852f0f86169295cc11f03214ade2e685310b494ace1a085c7013a0a9a958c04f014d1cc63128730a55f386c83883e520e54aae3d987cea55318f4952c6870cc14a863eb918905d54a7e2688662a537083c2a4529188fa17d2793d12f0d013c567938f1502c239f2945c7e123424ba2944c7350fd61912943c4f709e2230a942c5c50cf54a0e03d807f054e0a842e28eb2a4ff1ed4399527d85ba0bb293bc07b00fa063a92dc33f00f601f492d526d8c420d4c89946f18de219b2770c27504e23b82398c7311159213e163884ea4cf03140618504a0671f848d088ac9d873b0c1399032a4c718bc92ec621261d496e0e8818ca4b3171411152578a5e150a26dc40309b5494e66c924f818a030c2834f0b9e1239bc0b08f0a99b3020403e8cd8a49b01ec03e818ca49700dc03445798af2187a91cc7db0d4617d27d8c7bf0e851f463e887da9e530a9c05d82d89d6700640148222910316bc2dd88809d3f3acc74f46a78c5e1a9a759d2391e52058c7594e9f9d3e3ec278bc7351e2d1a9e18086450d4e1faa924c49108a9491e16f9166a48b00dc03591a50fb93a9e0b4815f1d4d490e05d82d4a47f1a8c3ed523d8c4234aa78bc7eb0c8d3a7e78b81691d3d48e60af81611cfd48d60b18ebca46707e41225231a3de049a917c04f014548ae2ff86030979489e2da825d0fe24a5c19a521d8cde07fe0ff82010c3d486e6b283410141485602f81e30d15484607382850145483e0d58152a41b18c4340520b81d60694066520781d648060d380cca3ff0e241bc90b6a3fb16dc6c047ff8ffe1f7a8fbc54923db44f432351e98a5e151a8eec5f723ab1a8c3f34d0b9a160f628e9d2fb09b9473e07680e51d0d473601b84250115472613980892642089a8e0c19b01fa05128d7c2730e0646940444cad8f561fda654c0d1006e32a428f848d02ba32b2628c3f118a146b607a80fd1ce145f608891b2a2f71a3c3564d0180ba34028b9c5570445458602a8032a2bb190430f46db855a0b3436d8226a2ab15842e185c5014d44c60d4810b026d04ae0cb9243025544b60d5835c90131e84404879f0f7e173c2d285ff0cfd363e14d8d8d81ce028a3aad1890ea936261a9864922621a0a6c3c09d032136161cd8c9f0a51360629685429aff1eac4044d7d8d0e19ea6bcc10502a535de2e786809aeb18642ad4d738f7e16a26b7c49d095d35b6268919c8de31bc40b947c38a821ecc3e14d6b9a5e351421c443d9a8a10f26b3c7db0d46)) (q (ReplayFast.packedGroup 6 0x85c971853f1fa20f340b0844d1dcd110e080881f025614841f5900b275a019401180db08863fcc9cc8197204600ec12980690d621be40e1836706d24204063806525c60d747e282f3172d110e095852107d6207c08083a5083e1104421844d04de208c22180791e05210e0958251020221a44214ccd8b7e084c1788873a4fe1522434cf5310d1210e128885e90470abc12883eb0046107c22084431d7a3c0c9cc846310023b2a221c25101b600dc439426388f2208c1f583e500ce032405e806500c60164011867b1b723e748438d070a3e110c06d82af201a123c8858197083e171c227846304d63be413190a490470fac1f283e900ce009400b8023223a4434863867b2732154c82d83cd0b8e114440d8f068a4304048f9881f025611e40118521065a15ac41183f107e644149cc938720a5208e1968067004a005c01190e122260fbc88393990a524154805867b0aa645641e690c30b8e114440d8efc8a43207c411852122311f4e15a926e8a4304ac40f882323e6040428f901301b2019484690e108f2019c9d680230a42441c01e88430d5e01a482a82510fa6345c68485c51e7e19ea421c0631f42147c809819701b2019484680c70d621be40e18367198e430c3f6836905e60d8c87e4823a3e6207c09584790192208c41a84c71096198c31e85eb10861754872482382560fc48f98101103e147c23c80671b5640548848ccd1b7219ec0318fa300ca423c411937d05f243fa6dcc0c9017a36e2666c0631f4601948478067019202f4010801705e61fb4862848f089619ec1c18ccd024538ae1278cc89b5704ac1f891f3103e147c23c8067275a032405e848f0a4240246d58d09198e36fe1c1913705a936ae0318f99032e03640329083017a032424780670fda094417982f921ee36ac1b38371038619ec37b844f252a492c77b4dab818e0d72131c03704c5148605e80c9091e107c8f98101103e04ac28f847900ce008c9cc844b089a19ec2908f53101e36ac1a0885f10d30b244344dab8202008400b812290fb203c06d8065203e3b4401d827710e71f748d28068901f0b0412893668a43019c33d8021002e4eac032934520ce3fe4771903501b200dc35786ad25021f74045826f0a3b05741a144798d1211e4290851d268a43041f990c28a431a241f483eb0a3a4d14863447980ca11e41f483eb101e1a2406380630a42147480b8fa70fda0bcc9ac480f8a3a424223cc4790a3a15aa23cc2af04a211e406d880f1027067c9a5480f8d0a36a4439447980c63e841f9851d1f3d04ae40f91f30202018c0118e291b7e3d740958e5d0ad6396c6ed8e5f07da394c9cc8e0d03c6204c34486850a424d146fc8e3301c2093443e8479101d21f69a28e3318e221cc2f891329027008c9cc8e0d004a005c294900b0cf6154c8ac83cd1c6611442e3881b1b4904ae7ae8e29004a005c011812b1cce39ac1f0845f1cae4e6470988130a52402c33d855322b20f3471c84510b8e36ac40dc2771035204e0328e2503c6018c6f080c700b21a243428521268a37fc71c819701c20abc126880f1c9e0d8c1798237256a499440985f12379203e157819700b20be41b48237101e476a095cf5d1c520194031802307ce0f8c7118ddf1cd2395425b93991c2221f434486850a424d146fe8e37049a21cc06f80590c522c1c3ef912f0cfe1a0c2338369101e04aa6d4c7ff160d21f60128017004614a4805867b0aa645641e68e3708a2171c43e8e2b1b51402e01080170306048a7aece411c8a0f9c7214dbf819202f46df848e9eb7054c6f84f379cbe0f8c72c4dbf903e36fc79b4f55817a005c9c74f538042005c9d54f3f8706331a79ec24d26213cde06480c71e6b12bc24e85069b7f04048f98441089636fc714c0c9018e49426dacdb50ba5385e0cb81c29c0b019415782ad1c2d36fe6df91569b8709cc13b8e049b7f031c97180c9095631da6dec2751c5136e6225848e84c709cc1314ca1994202aa6dbc0bd05a936d60648025178208526d9c65d00b2203442588350c5a2c1c3ef912f0f1a1a0c33f84bd05760be4230849b2475110e06480bd0886123a40fd1f30982134441a884b0c5a207c4128cb7a5124ba2635d00307d2400262bd00907d2402a46fc51721ad233e1a0887e8ae70be487d456b80ca42349b1908a893341541f99052865b44541f99118820304046e0832d1eb20fcc1f780dd1b7e15ac6e08f5b1eba3d2432e80651e7a212c4068059078a20d4420862d0c8a1f843ef87b10f1a48ac25e85450932126c01d81e322f61aba2b5cdc11eba36fc0328f3d004a005c1e68557270e3cd2196c1011b82032405e93170a2e147c7ad83f11ea620d4263884b1ada4dfc3888f1b1e5a06241968e828203032405e810107d20fac2b58f6518d63d8a2b5c101275a15ac98b857290230944436457387ca0fa47aa857326323cda2b9c0651e7e093c436456b82020fac1f493ad0ad63d2c7b0865d0a363cbc06c8cb700ca3cfc7a580631e1e016441a880d10960f5c25c84bb07a619143ef81e905fa0af415d91bc8ad703240638517074f467428343a5819202f4247432d82c22052080d3ad23e601946db80631b5e36ec0648059275e36cc0cb93b11b8e145c6e28dbf1b92117c1f080e10cba04041eb84b909760cb41d282fd00e601e403a8d931b8636c427391c8874b) (q (ReplayFast.packedGroup 6 0x2ed48a6931c904b04041fb829d0ae60fcc41280f526a2314a412c78700c63e844128fa298a7036401c819718a515ce14e8d0907ee0404032806321be422c7cf80f5268a0d9c1bb857306a9213614e8814904b19746d5481181ea317a14ecd090202031c010815d02be0a740a98fe0853b00840ae80c702020fdc1f78153053920063c38cba8e47008415782bb241e42da14ec15f02ba03643c380bd00ca018c02c80171f6a3f0c7e98f671fba02840cb844908a23f7c65d807908ba3f3c38182af24450a4e68483f7020203643c380bd00ca018c00b86790cee0a4c2948723104a05740af884d07de20447da8fc31fba028404f8449051e0a747ef8fd319763f247de807908ba3d9c40782b51001213677d8f5d1fc1209668482930a120fdc08080d90072018c40a884d1f3e20940cb8c8a909b0fdc08082931a1219dc29488150e46142406c803900c6204441280690d621be40df8197032a3d9a412c33f068202f47c34811898201940318f5d1da23a3c7758eff032e36ca391cd090cee0a4c294810102d2205419f84d1104a20a4425834b1b510a4e68483f7020200e408b900d10223a4c04181691dee062467a848100ca422c426872304a2319c14990c09d27342480688110202045c74981891f6a3bec762c48110b13a4e40886770cf20fdc3c381011d261c8c240886d101e0e2c7cc472381b200e4063806500c6422c7cf8fe120a6065c0af824f0e462e5c1b382f305f20d7487d481187ee01947ae8f971df63b442408ec510223b8a762c0651da219e43c380bd071621b4168824f05263b12806cd0926d6437a7cbc10102d23d7477b83f70072031c0108cf50902054c032908b017a008c1a0833f04d6429c7cb82d121813e5e0b480d9007246ba67ac19701b202f467a8859191609bc19f8f8785a2319c4074ef78202018c7c78f9f1d1e120477b4f5d818e00840bf81529def19e4031802302d221641a0826b10fe3e1c13982752019342606380631a12065c0cc8f8f1f2e3bdc1b883609def04043c38117262e455c77b8f5d03222052684c0c9017a34242485081a48203d40ab822d0d25407e8d28702a01b1e1c633908120693e6605e9384901f203c9b38f53849e40d2684c3f70202036401c8117017a005c80f86f7252a01a47a9900d1a12486c40a80bd002e008c6c382d5043a424a684d00d252a00e403280631a123e0407a8c429a1340343c38117019202f43818f99102a123c05e8d87089a0b546844f538202045c7a981911dee20527a9c3f70202036401c86f7252a1bd494080c9017a406c7a98c410115424e40793670d5e40d2633c01718cd420605e838b05a13d4e33c878700ca3bac76887031ea63b8a80dc0c70042057480d501f8a120fdc08080d9018e00840df815d201a406e0a98fb49def04041fb900d02d2406c6dc8ef707e2145c77e501b8f0e455a806c15d017a005c050844d088a40343c380bd002e028422681171f3212d2806c0bd02ba005c04f815f01b200e4063806500c60164010828f053a054c7ef8fbd1f923f747e18f6707421abc07a8f5b0d590fde1fb8834990305a46405009817a005c145809e9eb701dc0f3868e9903034c04543f782020fdc1d343f9807e32021d3c1170192031c1d343f7a012146c260900909a214640808e41201214246fc83f91cb603847ad878707ee19ea638c47d10650fde2d6884b0c5a31c408083f70c8a40343f0816b0f594036080804707f2396c07080631bb6065c804850901ea31a27adc0631bb6065c07a80651c42031c02c8f5b037e1bdc920815719e60bcc9bd8e4a9eb7031c010815d02be3d6a64ac16919293a4e00b802318e608721fcc3f91cbd369630784b087f304040318ddb2012147c6fc80f5022e032405e848f083e0fe425a844d1b4a311e01f80d3188d0fe623a8e410982197474983f8a017156c3b9c61909650fde322877307ed402698b936b1cb53fee72c83e11cd13eae9078dec9f33148c33d8f5d819202f4227848e9eab018c6ec83e11bbd3d4e1c58cc69e0f0be43f64c8b991601a2781c27701193be629293169d7b14d42ad4e938ee2212c3f3864a9b7f14947ff4daba74232ee9a2838b871632ea683c557044121a639a82f090bf36ec7a483e91e95210e32391a305d9207e06d8251055e1dd468086ab000601a2290c0c9004a2f048fa80b88a3b124496a82d488f33d74221c44307d60fa48764443a1c20fcc86f42d7a2120fc488c426387ca0fac888412b87d60fa488e4101820247cc40f812b08f214841f483eb04c60b5c87691590a510b5e1f283eb08f2019c05e8021002e110c6dc867b0a3a4eac16b4443819202f486c8cc71b7e123a131c12b0a4204048f9881f08f2098c221900b0a51110e08091f3103e04ac290826307d60f9403280632016110c80690d91f3a421c68380d9032e1fb412882af26960bcc9be90f89047079c11d4443820247cc40f812b0a420fac131900b00ca018c22190f12036424c7d590cb01b2065c3f68251055e4d2c179937d2205110e08091f3103e04ac29083eb04c60194031802308863e347c2939904a23de428e8f551d2609dc42f451d8042005c1a081228887040440f812b0a420fac80593ad018e019401280170046110c8358ffb273203640cb903b0076093c0f186af0d5a1ac437f86f9037e070c1b3851d04de) (ReplayFast.packedGroup 6 0x3240128447082d110e1d3851b08851a3e1a0881a8887040414983e90106110c273937e8ad736ac70c42f7832e03d4063806500b21a3c91d81c305e60d9c1b483631c3907ae070819708be03d402c92f10ad61a3c91d91df0d92070c0df82f70be617c4165815f02d64c4493781eb0f3e31d48a0479f8812102c26e879f0b4d2006070819708be1a3c91d81c305f20daa3acccad0a291c8e23e848111891c4627381548daf065c06f8d008d4f148c33d456b8dae15ac983468f8dee1bcc92087750ad70f4c094451d82d2034c6494499832e036407a870304a20abc3559295245248643f783d707a6347a23bc16902be3aa2221c1171b2e062440a43a7874e04021fbc36f0a2a1eac3ac43238c1e1874192408d811a0c8c2218478845f0d146d4408d811a0c8c721829308be04040318dd701ea019470d80c700b237dc406819701c212041fb924119e6055c71e82f3045e174437c8c4d038508be0328e1b045e205a1fbc0631bae065c0328e1b00b2008437b9265037e0aec0ae815f1f5638f2191c0c9017a1244031808d1bae0a4c9d885171c8908ae06480bd0e21023604680d901b6034414983e907ca101411590af21563b7c1918ff68457023406c80d105260f941f580c9017a08ac247849107ee11346df90d887ef3ac42928eee84570a4c1f4808d01a23bb406c8c6b080a02f416c8cd705a9023614983e900ca0234115939320ee43bc3579319208908ae080808d05260f9420280c9017a019411590710d5e1c0c82090ab05aa331c14b92d5092108ae0808039011a01a4202822b04664c6499d42339b72032405e851d198d08ae06480bd045643ac116c441091d08ae149808d0202019483d870321661abc82480631f2a03d4878803900d2016403c8463074608ac36b8ef9200e055c0cb9081045e4992115c0631f2a019483d80bd00b21a3c7ad822d0456428491d8281032e067c168900706fa4342046c29307d2040401c80c9017a0194031805900461ab494083f7272a43c483d8f9521de08cc29280f5091a107c220844d21d63bc41d1808d1eb609bc13590a087ef1ab41fb84770932040414983e900c63e4407a91eb250200e406380210d4e2094776811b07f205742b546a7818e008420f84491dda022c0ae81630ad7054c7eb449982020a4c1f480631f2203d403290770d5a47ac355803900b2009400b90e700f20e8c90a8f5b208a427c2ab83cd02360574804934708a911de1fb849904671aac91486ad020200e414983eb022e01940318059101a15ac23b90051f2641e462f8157032e03d48748463074608ca2b5c10100c6203435592290d5a0a4c1f4803900ca01648018f9120ee055c0cb80f502520f3c1e9823384661a3a23bc51723e508ce119877487ef0a4c1f483e507d6436446f829307ca0fa498b90d685270a4c1fb84438a3647ca1fbc3f708ee0a4c22184998a3e4c5a23bc29307ee040406480bd1002204423b849921860fcc86090c50ad6147c246456b8f0e0c8c77180d100ca419c20f856b0d5a1abc98c90348ad703440318f8900ca419c01c80212502022c98c815d02c6203c81a8fcf0e46332490782f9216d126623b8811052604041fb80390f0e21f407a8c430d4e0c8c2b58251055e1c0c35586ad243247ac98c849903c608e42b28825078a1652412c0bd002e318405046a78f0e032405e80170d4e0cb4412848d2436149a621c87d01ea032406380bd00ca310c1968eff211e1c0c35586ad24524a0467990ff06f232a262fd19d0a01310e06d8039115615ac12887030d5a4a0437f93190932310c77d83f31df9310e0f18025002e310c13b841f042e14fc1e64c4380460234781826f04e609ac814487d81b600e43c3806500c6005c0118f811f4209441f98f9f00d23e8c356928106463a3c1d2841f011a09bc13b8d071ee90c8e06480bd002e0c8c226921a909b11441e6481384ee022223bc3f702020a4c40088111df2204c98c880f0072018c62f80dd00d21aac914847726623e2407a8cf323fe213223bcef910264c64400803900ca419c03180651f0203744068059101e01a43558c4320fe0ac40cf877508ee1174419887d0892422262fc3f705263be4400806521164cc486048139002204c621c379109b146c9cb4813909a01948479115218a43fc15780dd04a2204a426c0631f45204614983f710220b5c77c884c90230a4c1fb81011886204432e884b0982045c32587df0f1a12cc24a88350c5a12f2629c2c906dd310e08b8ef90969213688483ef222920961968db905ad204640883f307e24412408d10707de444a400c38926891a9e196844d05ad0a760c2867a85270fdc080829320020a747fc86a71b6e0a6c40046a780c63db407a80651fde00e475b80d120361a9c35d808904de319c7f386cf0d5d1a9e80d80631eda15ce07a803918850a761fb829300ca4cc47f7429382020fdc01c806500c6342414e82930ae602cc0cb81991f1e3e047cf8f8907e61c0c1288fa11f461aac356865d243247ac08d800f01f208dc353884a8ae70fdc080806500c615cc8458f9f21822044381457387ee040406c803900ca018c24081bf0dee4a5436888250e0615cc7c0482580c63e242b9c0f502350a4e14e829307ee036408080390f0e045c05e806500c621342b98481104a41cc7c7900d26da065c6458191264a)))) (q (q (ReplayFast.packedGroup 6 0x12e623885ec8933345434d447783ce4b9a221c5af0b7216dc60f43d188ee48d47dc432d8baa173c601412b825639a43e48e6a825704ac19643a5a55617da149c11309c90a3e0f182bb046d0a261408557046707cc110422b835a35e210bc61f075607ae29e803283d318a40f441d78742108420441858aae0154110859905120a3432b867a82034d941288f528193066c65989d8818f11bc2738502811b175434088050e721eec17f86050aed01662de8540804b18ac29692d90c8d008e2de913e802f15c4981401580c6005c03280150526040401183eb1f0a1d341f48fa707ca3e7411993311f19008e031874d1bc20f9c1f18ddf1bb2378c6dc822b046636546ea931700c61d3428f91571b9a4c640b48dcf0d1e205200bc063002a1d340468293018e02f40328025002e0e940118059019237446e68ef9101e4e5c0eb81eb06ce0e240ae93711baa4c646e7867b15ee154c4268d948193018c3a680c9017a009400b83e9030a12340f58f6f1f520f34407938a830b032405e849107d20614031874d03d63dbc228880f0cf5061606480bd09220fa4031874d018e02f403281eb1f063dbc7d48e9126324e5c0eb865d1b563ddc1b3815d15ee3e2a02cc3a500c600543a6808d05260404032805900720fa40c2841f042e4c5c7c18fa91d2219746d58c81203e3e2a10bc185019202f4248841f07d2018c3a680c9018e01940f58f8308a2112465d8fa51f16118c1d187030d561d746718408830b03641f4803900c61d3406480bd00ca009400b848d03d63e0c7d483cd0cba14fc2ab8dab1eee3e2c12781e30d5e1ab494086ff074e085c6328e9080b3040400a806300b236540b481b500460e9408b80c9017a064476284911bbd016600a806318b60e94260874d011a0a4c080931703d6377c9b884810cba36ac46d8dd5030a016442c816b0c961f842f987ac830b4dc403180651ba2009400b83cd0aae373c126886c80b30054031808d074a4c5c6ef93710cba1d346d58dd50902027443f82c710d9008e1d280150526032405e8023076a0f942488f54804702341d2935700c600541498101019202f4032805900460f446e88dcd051e37640c28ddf091a08ac20f84411b2a377401f84630746320435b875d081213549bf8dcb149a0ad41368dd2830b005403180651ba20234149810108be4dc424080e12632373c02281e30886375415784991b2a3d740c28dcb0682057c42c4499890204040b48277119e3b12221c67900c61d3465d43d1a6ae19e4031874d00ca00e41f4931703d63ea47c193191eee093c7b780d90d5e1aac356928107a232ec7c543d1a432018c0328f8303c60abc11c83d1074e3a447ae8f6900ea03dc90a43a782d2204a1d2c5170749061614780bd00c6016400b8f5d0146027c6e58449030a03dc6ee8dcd07460654902428f80c6008c03b80731ba60a3c6ca43a5802a0e940319371052607ac1d393191b9d0e9e0318015074a02343a693710cba36ac6ea80651ba2093440b43a585260054031808d07d23ea432e80150526018c1f48fa90e9a02341d28dab1f150e9600a806305260fa403293311f0507ae0318f5507ca0fa47cd401585260e9c00a81eb07ca0e948f984430a36315a221c3a7011a0a4c0f583e507d200541d2910f0cba0194842810100ce016424c8dab21790e968f98517074d0bde0bb80a083d747cc00a83a7011a0a4c0f5884b0cba145c7fd41eb802a0e9c26082930202045c0328835267e12ec25986450c1e18643ef858d225e172c33f4015874e130404683b5002a07ac32e884b274a0e9c04681eb0cba212c00a84c1052620d425d86450fce1a8c40b865d0b320f142ab8833074a16e42fd82c104a24d7a0f5d3ad107e0e9c260829300ca134441a933f109612ec2c385cb03d346ec33f401598e204042218481101a03840cb829307d20234032841f05ee07a417a8dad1c4e11242288e65074607ac71d80150716011498e8e1483d7117c1f480f5055e1b5c1eb84bb097207aa00ac29307460fa463e80651c4e04040cb80e109020bdc6d682f5101a117c07a808d00b238ec1c5931d105238540f19215002a1a5c379867d22e206fc2058cf302d616bc8a542f7807e32520f4c3c50202110c1d3808d0cba212c3108481107e203407081970526117c1f483b5098203d402c8841106a0f5c1e784bb097219143f087df0fd61ec43ad852103d2011417b8519242a200437982bb06d6070a28ccdb500ca15aa17bc19700ca008c17e87771b3a114417b85190cf63814147c28f04d50bf60f18f3c83d3019402c8e030ed236ac0f48e07055e0bf2290c2050b6e1522221c29308be0fa41d3808d08861c8c29086c31c01148605e8025002e14849cb9357101e16441e6867b0aa617140518dac8b230de41c4852100ca005c011867b08a2111c2e185c71b3a36b46cf8da31b4e1bf432e859101c60abc0cf82f900f2366c2b2824d15151c8e2218293074e0234391851b074d1c8e1f480bd004a005c3b28e011b321c8c1e680a30142154c1a085190cf51c8e1f48d990892380432e84750e45110e14983e908ea0e9c221936b09a2146c7008dfb084a20cc391d1850b31110e1d38293011a0fa406480251782110c3cf8723078a206c9ab8e010cba204240dc67b0cb6203c408c3e90b323802391c4430e45203e1c693968f3f) (q (ReplayFast.packedGroup 6 0xdaa84fc07b010202ec06292488aeb14c42e68574a1270054416508f88fe12045935089823e12ca842c5310b9a169a840c46f0a093e9e2e78fa6a0ff24cc2618936a0cf24e42628936a0531884425501f89a612ba80dc4d309692cf62e08b3ca01b13142648974a01302ec06181dd249940164bb84c7131d3fee31291669ff3265420189809fef062c0c780e503b93fbe27984ed16ed345668a84569fcf11fc2798b669fbf0ea420b4cf199e244927eec05d246d3ee631985cf0cfd2d8e3fb84c316c53eae2e793889f4f18d48c046658b1e1992781c5af1e053e8e2ea918099b712543038cda9eeb0b743178f749f43183c253865e9f3b4d3c3404f9b841a0baa7ccc46d09213e5e24a84ae8f9f1f3c97986469f1747745834f878baa17d27c2c4c503d13e0e317864699b7336c2594f7788fa46325c2cb8509de2de27bac20525193dbe2e183c519013db6264884a9ebb08346d14d898c5e36227adc21322d53d561098efd8c523bf27a9c4f509e6283279ec3a908353c0e2dc85bb15d13bfe2dd85b716053bf6583913f0fc218149bb4efb842616ec8fb93750c024d6a77bc4f309da304a777c4f309da303a771c213042228ca60ecee309de13b460e4ee3986213cc60a4ee1a3124b3276fc44909693b46320853d0c3d3b1676289d509e22d0a762c4ed09ea274a462c62111893b0e23d85109d7b41dc1288e429d6f305c2778c2c9d27084c5184e8fa27a1912732c3b91ba538761d48e0580a60f32701c11724f923166c487d70c0223126fdc5310ae935ae1068a90943f35ac3ee4a0f9bf6283c2798a1e9bf713dc27a8c1c9bef37dc93e42fd81be0bf26fbc1172339377e27b89ba9bbb377459b84f713a9377627984f513a1275e59c84f713ad376602a805109651a8635086468927124c3254c7b869a31ea6e9c5b123da4b1a6e6c5bf0f5928a61098211145136fe8b492c69b6b1cd46da4db98bba18c433f4db7841e44fa6dac60105d536ce1098d809b57039404f4da98c4a4a822bac3d7098e19143f387bd0ae9310e29885dd188535062b1855d079235026b5d27f05e119266b586489b470b741754d9f875e4bea434c8690cd936662d88d989b3b16d42d98aa09b37366c2df85bd15d1366e58185c1183d36662da85b315c93656238858c9b1318946954d818a5e16c46bcd1690a8535ae16e93789ac714bc2d892da9a87110423484af093e127454b4d3d898e1912697c469092134b631e858c9a5306ec4d04d27a346192a68fcd7f0a21345654b846908b1343e0dd88fc9a130f1c69e4d07867a35f2680c105024533d69d18562908b18b44224cf3805a09b264ac0cb192933c63cd8d4299d3045c9744ce7827234ca66ec5b71095336e08b82ec99af0b741774cd58d0a19ea664c5b11a4d32ee3cb87ca997318d41a6868087630ec454b4cb3a31e3222656c625248d32a697491a3160d080610081f30ab932561368031152d324e63388cf919e2012645d1910d01321e076849098bf163c29a8c5e9903163c75e4c7d8f8231d63e685f498e319746fb4c6b890217d2633c63126a53196297843898c313048cd4c5f8c7a160a62dd18905e1316600f822298af0b3c1554c4d9a66463c45647ff8ffe1912621c3d70ae9300e2e781e895ef173c8de4a4d80aa116246fc3c911b7086c2b048cfa5e62c1a462d18905d9226e2ea920c9133068406648958f5a358a449c5b70cd9223e314925c910718a489f487f9a5a16a243ec0bf04da00b40a9486d8b9e49b242cc345072d21362db8c3e90974c343254845898a34aa420ce29197520fe06c8c8a828b0ac40a2483589ee4aea419c6351b1120a60ce8cd48193036406443a781be0e9a103c0dd040d20967708ec2903703640df412f81ba04ba21cc5b70871076e07581da87f303dc1fc42d780823c0a131c26305ad20262d78808902f035c6434815807e343a270c49709c1137e27684de902716e4694481181ae32e23fec2b70ff91fe623187f8901f1884899428980aa0a220ebc45d03ad031e0d680c6901b06b43884801807e32023eec5b123d11f26085930e8f3f16bc95b473983660d8a391c0e924351c0e0748c5882af01740ab469981a21f722f9c07500f233a4673807719ba4b7c66d869919e2184c30585f282b319a40ac802f23f6032c54b81ab01711bfe0d682928dfb06b467c46c3881a105c24e83a909651ade2b884988d2f01d403b8d328be715c42c688448bdb084c13e443d822e0bc221cc2110a850ce60da82c1073509ee13d85ed067222342d6807900e617142e388991136223c1dc843d1a5d0ce6446827b0b5a01e403985f3111e11f419c8889059221d42e2889911360ee46b5433984f60b042f9888f09ee214434b889525820d1403a80770872227458387e10e7e0ce444244398be6223c27b88510d2e225413d82c125820d1433a867903a20e6c2778893093a223423e85ad00f201cc2688327095e220c1da8439232a44bc3be45f38be609ea34dc4af0c1e198a34bc88d0b5a1204279888f0b86226444d8d2f0f821f34347c5cf0be917ce2e385ed90ea0b1c432427b9136173c2f688750b5a01e4039807704f61c643cb85a88bdb16b42e28899113634bc3e087cd0bed164610785bf1b0115ae016801b0445076e1c481da8a4307c412345198bf6475432544e581b6126225dc39f07b9) (ReplayFast.packedGroup 6 0x47429eac6850a514be629a92f89fef07e412140139fee068c0c5400d801a004c11d4433886609fa9a7c89b05964d3a9e9c965037623ca9e8ccff0bd54f3e1d48d9c9fb311842884f4d82d205847a6822b1fb14f3616085fa844b015411253cb8c56177433f4f558b763d52955c5cf18ea4ea202cc47d077217d49558058a79344a425753c78f7a201a9e2c5b70b9e4eaa9e1c4f10f59225631084f711294eae29787b50f7e4eac2a1535b8b9e4d6c1cb82c11f1531f663e85a4a783015477353bf8ae2438a272c2af09c94ef62d785b915014eee0bb81a102a60084104413b80b604ea689d1a9048d314623183a307b10e0601c8c5086eb0e041ba867a82af20046898156a76b4ed43a94cb78c5a32da9dcc64306554ede9a6933e897f13cc3d6449b81ea126c25f50d3a1a615c486653b58e7e4ec29d9c13f19454ec616f8336a75f03640de92a7a54e01aa66dd1a105be336c34e53ad9c3615c472053aba2f6081412c82a2a74b17149d0c7730ac14e5e16385bb1f150e9e01f83a6a6ef027467d52378b6248da8bdc5b122f5237e2e388dea58f16c4963530b8b864c2a16bc0d505ad20560698814902713cc409523b8b8a4dda685c05d24750d660cc8358969f15c45a780168fdf0fbc01e806a8e0f1c1c3588069000a08e2103c20707d245c43f780110006342a6e6c6231b994e562888d7f0d054e4e16780cca57313bc3eb4093a366024c95c538f81da4a628a0d141267d4e2613682a898af024462b538780f6020422b538584c639aa966c07d00f602ec06192cc828b03540a2537fa40602e29bec33f03a206424a1c34b12852966320912914b14dee2798844a6f3106c05c53778a7208642ae4201840209b29bac1a123654dc6837824f1c794dae2798a4499170d2c64588ac84f3097413c53679486132452553658ba602bc397535985be4d92215c42b0b4943061e28458a13708348604cf189da33c284bc3c3093e12ca815c2711911409e33b81909daf3b1c81b82732055209641290971dae09dc8134ee781024d6276dcedb21363b9c13a903a9db74d9c13882771db54d9e765827320592aae1a6834b15554d961a58336a6c7174c05c8ca10ed1211e33d884703194d7e12e8334a26702fc899535b868a203a057d1e3015e09cc05548178086205a8d5c1ab236534760168d1c9c5338a40c6819100fa07b408291ab00a602e49acc3a900654d5e20d8537075215829a9c0f5025132868f18ca084c3168c1305351978202e29a5c3af082933b61908ced06394d1e24e901e829b3914858825120f104560a6818b0346045299fc34b06d943068508755115942f671b90bd07ca4302252c4a502a24cde6ce84eaa5b3097496c52fb8c822966173861e949f0d2c5a9471594b21c54527500da5f6382499b901ca00b40348024255841a095299dc20d11594cd6190931b821e187a173c2e505cd31260278c48a5f74c6c97d42e785ce00ca998c46b091929661a6835314b1207e02f881ea64b1274275817b23394c76279847b0a294c6e129824d1c354c6672390b3233f094483d50d1892e467a7cad0071c8e3e5486890b31e0e41ea98bd1290066047c2585311813a1152987c61d063934de3128d3696af0d2c5ab530d86960cd2981c2cb14954bee83293371c5d4b9e17483aaa5b7041c084861ea5b322b41a58cb2a59b07740c4518da0662c1a65cd18d19714aee2dc8d66a56f120423f8bda919f233c9c452a18b9e4602208c4551a3210448b150a5869a4292946c923098e247a937c87305d52fde5f184ef17ed495e2e790f4a49309649245251893e0efc257524d933e13bc4c5524987fa16aa923c0bf06c548de29785a4994f11c465352358b9e47743254c758f6231d2915c5cf0749486e10783a489bb13743f8520d85923e728e9c633092e474c33f51ff87724a6a244c489090e0332422c621108914ee2778c1a83d714ec0f54f97876a3e5a8fec3bf096547d64678faaa3e7131449151ed822e3c9a2a3c5bf0a8d36de29785b11b6d1ffe31487fea3d312cc1da91dba6b61f722a3c62304261f5c3d9918905e20bac08b86050a8e12ca793c3b509691b6e07186da99bb188c66e4d3589ba1cb221bcd35086d1f2e79387ca874b16c416583a524ad4726319849723a61a0a8deca7b09de2a1a8ddc7b323f93a4e1088e92a35f04e40c551a78b9e19fc93c9256a34b11fc3ac4547876a151a8c8c5cf231f18cc7c3518da322368a8bdc52f0b4d45ae2e785a6a2cf08448b34eff8b5e3bfa8b4c20f1205459e6d1927f24ad4576109914da6b6495a2b4c5690bf544f689e836aa2831d541764db38a6218e42e682310aed366e3118db29b3336646cd4d818c4636022bac62d0ae944f63518756a267032c24651258596146288cc10f026529a616482c714d14446237840ca2170b1c2fb5103876a4e8a87fc469081943e62e78f8aa1ef0ff41da84528fa30b243e844dd8f321372878c2cb146143ae027818ea103420427550e98c622fb2865c2c90bed3e1e3d693349b3b11bc20b47139f0e47548d3422783ca1a4c3898226967b14d42af4aa99b3a2cf45544d2b8a6a4572300c66d0e6a0bac3008d2a96032c042d985b515c52c0660d85c1160142de31a86808793170c00f809907923452853c2c704f1023631a808ca14b173c40742ff85ba18bc17f50a1858a))) (q (ReplayFast.packedGroup 6 0x2140e286f7252a2b74374879324be1bcc1ff80c9095a01cc2678de11cba398c02e83a308c61d2c1ed856512fe466c4a382350492389237ec0d306ce142404281c50dee4a5456e879307fe06d406480830d1212b4284897911de0cfc1e981ad108e154c37e474b9bc23974731819708c61dd237ecde31cd6216472f46e98d1206d406484ad0d3214a2357d2db02451a4e8b28d168803010456e80690d5e04041f5906a87ff4ccc06443f98082050c6de808887a70cfc0c6411d88de139c37440c981a60214041937d019200fc284836727b20fe41ff88f3038a23fc37b86f50da24a0408d811d011203e447783d311c50ffe1b3850909a2466c37e93e11b96065407b878e87f314241b380d301924f6401f808326fa021447981c50dee1bd494a86d125022b74034811b07f2047404480f907a623fc268919b0dfa4f8460043d3898e18b432291a31f3503260da80850d12032429484d101064df40da86890a52130447988ff0c5a19143f091a111d64ba4473425b83321ffa064c08501064df406488ee83d3065c9d740c981064df443080d301064df4042807306ce14240f4819503821bdc37a86f3250203246e0803701160224137841f00b6065428b846b07a612c48ce8f0d269603f47ab88f508020ffc349877503c2096c1358f4281930214041937d0192145c1e98dae819303240f4819501a602141b3850903821bd4940803701120fac3a586890a2e11ac78e883f058e3d12064c06106ce034c042850903d206540e086f5242e1bcc041937d00e60f4c28b919d0a0236bc1f58f511ebe3c4423191c101920d443ba4daf9b8e36bc25b88f296630fac7b243d38a2e06c425884a1026107a66d88f1b07d6145c790408582ba05840b4808507a62cc40f486fd1e420fac78d41e98a2e07a234cc4410d312cc60f483d302ba05840b48db110c3145c37e43d3810a05740b083d3095a08ac4308371166237b2112c55704492cc60b08b3107d63f4a430c689036a12b40ae822b03d2021406981610a8e0f4c2358f1d06ce142433d839b08962184600819703861bdc94a87931bce37c46f98de9096e154c2668df58c8616626f3c053006e379c6f483eb0aa637d41e680312731379e01b80691f9e379c12891f91f853c761b9812487a707a40da83d3072203bc3448395067a0b5237ec6fd09613c26234848e9c2f0c14187882d8af6187a1e9c08503d205a40b0815d0a2e0f4c25886fd1e3636c41f58f2087a70574115815d0d1206d40f4808502c2151c235882d072e014c19e851706ce14240918d1d07a537d66f98fd1196e3efa1e9c0f302060f4a6f7c3cd005e048a6f4cfe507d637d21e9c0d300e6300402e819703861bdc37c9295248204a46f384b707a63f6c7e882b10ba1379e6f88fbd1f9e00dc65bc25300d130066e58f6b07d63d9a416c3830249151e0ac859c824b19ec2258caa810b021433c81e90d1206d42a384ad02da05840698509024a30041cb839b10c232dc6e58f6b15ba1ac43ca84cf089611ac4164cb78a8e014c0ae8d00980307a4042844b118b11ac65541258a8e12b4029815d06ce1424680812490b312dc265482d8cf216b4247927b01de2162092c197024a058406988c503861bdc94a879315ba132c25b8df0810b034c0b0854702ba08ac2ce92d503d20d9c284808515ba1ac437c81c3032620b2598c15d1e9920b64188f1d105a1222042c0850d12034c0b08547095a0574115859d25aa19ec029816906ce14246f98b310332070c37b8793099618b46008cb71bd609cc13b8de92626379a65bc59d196d33761d1846307b5300655d8c01153d32de1c58dec98033c5c9744b319bde0dc46f6408582c2151c0ae822b0b3a4b541b3850901092b7601b806a810b12b4029816102ba034c091802d0206231478e891f1266133c1e280850f2a08944bc86b1042601ac6f348c581a637cc7b58037032e4a9c0e1454782d205b43a58e17096213042688cdd25aa32dc1e288c515ba2cc42a38c00918b3c24462923d0c5a2ca2784c5bb0b6e2b5a65bc169232249a47848b9d196e2c9a784c087157632dc54f4cdd83d2385c25884c102da112c7848f1d0b8a33744bc519197b2021c56a4f1d92e6021c48f4f0b817e032c2474e17836a034c0b4816102ba020c1b3850909421bf46d8803700d61ac437c8e1703863c2c0c981309e1305a40b0815d1e3a13448cd84b127c21bf478d8f091e4225d625b89749e3b07a4225816902c205745f28c050d32145c258919d0dfa2fe42018f1c8d3311a47ef41e982da06d4344852909a212b40f491fb0b5a1a645f893db15ba021c5f283c523214f6e2d685c5232330046028623232149a656e808717c91a660da86890a52134425681e923f605a40b0815d0d3206b49ed85c50b8e49a29edc1b50d1214a425684d103d247ec2d6816d076a4f6c1e289ad1366188c6df51fb82d21d2c0b0815d01064b544bf8699035a47ec273845527b7262c043892ca4d3054c425c01b27b51a6678d8f1f07d236c20f4c1b50d1214a425684c10c4205a40b680d300e61ffc0f4884b0332176c2ec85ef0b7616e46e2869900b649a29f1c1ad02a54f860d88134a7bf015401983c304494f7603b80751d3115462a88224a7b303d49ec53db805e0f32973c031005e4b9a9ecc19702d200fc3c7c78f03854f5e03b82ad04e2) (q (ReplayFast.packedGroup 6 0x15fc30f8e831d1a119c8b08d0d252a3a0404783eb094e3a22987ce8b1b26036473f93411d1a3a0c0c982bf08ce06b473891ad258301d468552a79fee01dc73c527b85020b5209dc0dd027549a61208d90a2830ae474682ad1cf6479c8a04137835e04da92cc2b1057e39ec74680ef08da4d82922cff71cf14856121802d02650e86075859e847f11741d0840a825b067c02e82f9025a499494e92b5001e08fa096c009001604b28fdc10d263545060778e8722823a0c0758e731b26065c03b805b01de3a1c06783e9011e1aac3ba82b923ef323c746424b9fb6092c8f3c57f1d15469673c91a385020b4a8c8c15d02a5459e0cc82b10ee9458603b82b724c93f3e2368fcea283117c741510d87564582874d32f1cdd42863e48e70a13317c473d506d86ee39f2829c5f11d1901b606e806ca04b0fa46c94fe5861a39f27edc3071cf9208e03b88229fab0bcc7e8d12d1ce13f3e28b85049f8709446c940e381c60af41288f1587d21ada370d2331cf115f60c98134810b1b841b48199010915e62be85789caf17149d14091868202440c84b5da1421d547cd4ab99572395c1f4910c95730f841f28e66955b08d478a486190c20d341a58b5c95572aac556835315713ef606c81bc9f77007405082a09f6b03d46854fb381a249124a2d23323860aa21fbc4f507ed250e4a189449f5f244448381bb11c53e360888152949f0d345274f89948228a45364f6b8c6643a274cc34b2295234e27991a4904b0d2c41248c78b86231a394c25d010201ec03f807d010e3b6474c8403027e22c21e8c3d10e51231e1e293869187234c46384ed1185234e27784f311a53d9e03d807f0cea19dc1544f65a38a0a826b1c6231ac53d7e2e391489eaf04fc7ea45838c22186c2c14f5185be450227fc0c50186336426884fe9e9b171496a4eaf82c63aba265cfb50995209603d807f10493d161a986a89e8705840df4f3385b20a826a0c5c31a813cc62e793969e5b170c2ad4773878a1dcc9854f2b8b6613dc3d64f258b62459a251c02f09463c8e9f184ea9d1f3a3c9634f2188b2115478ec3b507fa1f0a78dc3bf082633ea77bc669176d14ee77b853b185d236e2e283cb11b53c6615480e701413c5e29c821926153c4e2d7923c9e2313d43d64f0da76a4cfa784c4e703bd3bee3178f171b453b8e2248d1a9db7292c5a4820f154d35ae7718d6b15f90bae30282ea9daf16dc77e4eb585f63142758c44501d23c2274ed1e70a8139ae2268d1a9cc703743f74dbf8b6236fa71ac941042626b270cc6410649383e16f825d067537ce108918c84ab4c2412a4df185824eaa6f5c20f2751349e08b8d269bd30c7419081af266a04c2693d2e90982349a6f3c22b09d5378670883eb20a531be00e8c6e9bb7084477e4dcb8a6a371e2e183c50ab5161611485849b8717142ae4dc188fa17ea6dec3c5095d36c623992069b5f32dc9a48e14996f32dc128824f207932de812825320d931a602d8c68995719cc33882a326c531a602e80611bb5310633c818c980319a433d4b9982d200fc06980890b8220025b4c0f5032e31a25a7c04d1ac92c4e9a883a90171273602984ae89b70d4c171833484cf125c26d4235939a08d413345638b86158a55ac07f271d27360b4826691e305a40af8e9691cf183c987486197320d4c5b446b788ce1ada41fc19901c21b2a3e7d0492166093483d47938f26058c0af8eb48f273a840b48fb28997132c74143ff87fe39da394ce891e42058479846e99e32058479544cb9e5a058478d43f988ce0fe21ffcf1302c23c921fcc39f07c62d3a133ceb102be3a7211ac1631f5d07167998e8b02c23c8a0e0c16902c63eea092c7cf0bf503260648b13041a2ad2064c211041e2a62057c03b196d023e01d806a810b070437c872880830ffc0da8689019212b4294846b010a034c04183670a12071437b86f50de64a5494086e9046a0494115804104ce023c05c85d3242602ba047c3f909961a2496a81b501a6021406483ff06ce14240e286f70dea4a043748235024a12b4294846b0de64a54115804104ce12ac2758053197e023a3c7c2510e0d023e069808f0f1e107c3c9478f81061e3a047c08f011227244e680370806383a3c9c08b006e370c703478f91ea239476b88f1080623f2200c249048a0c3c8d443f989964b54064812500a6048c016826a84cf1a24256852901de11ac1338c41011d099e34484ad0a5203bc2358117076a123c1e288eb11ce23e42dd82df028721cc17740418082022c20f8cab00820224137814300e61e3c20083f91bd638d4719826701fa0e8c90a8e18880309d41378205010610041338edb07d64262265c1250dd206d426580c88f1f3e346ea83eb1f1100ae01583cc89971a242568529095608ac27584ca8dfb00dc04444cb889611ac2b6848e824b1a240da80c9095a047c04183d30a5211ac19f81ad236a0494423844b00a6132c2e283cd00621bf43a5c26d05411bf6018925889971a240da80c9095a047c04183d30a5211ac19f81ad236a049442392c1073612ac22583650b920c2c181854f0c3d04a607e8128846b08d437e80d306ce142404281c50dee1bd49408793036a1a2406484ad0a5211ac04183b511de047c19f83d3126606b48da8847024a16b496084cf099618b48fb8efb00820222267c3450ffd08d606983670a12) (ReplayFast.packedGroup 6 0xfac74141fda432178c3e940159b2603b423681fb00fe2ad42cf80151cde3a0c77c8e89096e01bc17d8c511d0a12e42b286990975052e2368c8501de04b62478e7d01de331c1c585c705a902b600689e6804303bc94c40179ce6364c01080171cf60ccc05680b700ca39dc73e80bd05f238ac73a82d5052e2102010c12d03f615bc010412d81023a142318e82802f02b405a81fb00ca39dc3f68f0704a200541798e7f00de1ce435883670df2070c2848016804339ec7398d93004239dc22d81fb0a0a364c28b8e89191e15fc7418b3112e9008605680b5016e07ec3f68f0705e639fc39c8367002e14240e18c8f0df215943c7401788b61412006c1fb004e00840178e83002e39c4006845b08c6117c7428e8709ce105424480c6801b005c738814b1cde479c0798021004e07ec11d800d1d1a07f423980cd025a3a1c8e784d91ce61b5c73d412d840e04b473942079d060d6473b9025004e00840068e8d1b6239ec1038d9319821392103c00d1d1a0d6473b8021004e04b47398db11b26094473d412d84ca08ec741814b040e39ba006c2650476005c7388e83029639bc010800d1cf61364743812d040e39ca096c00d1cf608ec0a58e6f06b239dc13291e71d0615c4096400d9d060d6473b857104ca08ec0a58e6f23ce00840138fc3001a065c739841d1b26038c743423b84ca3a0c0a58e6f096e3a241ac8e770042009c11d8197033e39cc73f851b071e364c746841d1d0e038c73d920706fa4bfa11dc1fd06b239dc2e88e7d05e61b1c73f8e8303f61b4c11d8fc30bd508ee1ac8e77002e39c40a58e6f00ba479c0168823047639e40f1826b225a39d4967826f06ce474473d45d183fa1742363c14b1cde0d6473b91e701e60be40fe8d0a8ba3052c73791e70dcd0f7e2738506871f11cc360436388de3c22199c38f1cfd04b609686dd1cfd07f6016807703f90036690800d07bd005e1998e7f004e005c73d802103f61b1c06683591cee052c7418e6f06c6117c8e78d931ce647943f64363866639fc0fd91e500ea0d6473b814b1cde066c00b8e7b26360d8c2b291e71f862a2a199c0171cf60d6473b814b1cde0be41994017802e3a341ac8e77029639bc0cd80751d06479c0798021004e07ec2e886c7019a03bc743845f1cfa342c17982f9260239fa363c0170e150d8e00b8e8d08e607ec00b8e8d004e008497e80cc86674c6c1ac8e77005a0d8c19981fc86c73a0c0a58e6f0042009c0fd845b08be03348e78d931e0e39ca00bc2651d06119c1ac8e77029639bc0cd807500ba479c97891df06c639ec7e180171b2600149124363829639bc1ac8e770fca39f417c8e7f0d8e07ec1b147e59d06119c0a58e6f0336479c03a86e781e6342a363ce8308ce052c737819b00ea479c07982f31a160996010802703f609921acc35926250e667ed824286b33a2c2bd802f00360084013802d190a296412143339d06052c7378075033603cc8f3929d096e3a2402e92f107324c1c90b8ca5066629840ae835906ce1b1c73945eb9cf60d8e1bb836286131604416414b9d0617ac7468309004e00840fd86e7019a033c0a58e7f1fca39dc0858e7123ce15c42338c4f1ce606543f24c4f819e473c81286b71b251f9603a8a8b05e6313a184c027004207ec37380cd029639fc7f28e771f8639ec73e830906ee491a2f5c6e71d16043c0868c850af217aa373c14b1cfe3f9473b86e71f8639ec6588e7c8dcf3a0c2358e871fca39dc6798e790dce1c2e2398e8c8dcf079c00b85710e161dbc37383a308de3a121c7c38f1cf91b9e3f28d928297052c239814b021e043464286e70af23a2a373c5eb02951746010802703f6033c2f080cd08da3a1a0a5c021004e07ec0a58265819e1784066846b1d0d07f61368e7882973a340858e71033a3f9473b805f00ea479c079802f005a09b473c81e7066649cc13285a31d0a07f42e886e7029613548b1527380ea479c93981fd260d3f967f2930ea62700b4122530f805a090a8f3d1e7005a090c8f3930f1d1a0afc989530fa3ce00b498751e79cee0ad46798e788dc3067c94a805d0bc2458473c86ab00121dd415d8e7723ce48ca008c19f00ba17849a093990d564a549049229024e0044741845f0fca45842b286e0a73317849c7c06b26930fa47415341833e001c001803b024e39d436f91c30ede1594960c7e51d0546b602f8e7900ee1aac3ba90a19cfe067c737819d2141279e0fd8130928b036403546dda0da4c8a130c2b904c1164e2b286d31cee092416c82d5067a25142e28593064e39f2369c5650ae247da0fdc1fb1d05178606e8d92851f0f8464b41fb8bc20a3c743845f03f639dc0c981a71ce603840d981ad1cfe39c48d682bb05f24b02103c2071b250a3e6c9828f036639fa147c28f0bc306c4737428f83f639dc14786d3035a39c2147c1fb1cee0be40c980cb0dba45c48ef828f049e094473a8e7b1cfa33948ac82811ce639e406c807703ce11dc2f085650bd63a32147c1fb1cee0be40c9939b051e279c06d8e751cf239ec1408ce4a66b07fc1365133888244ca98dc0db1b25485606d80ae83f707ec90a8e7ca6273f6c73f41fb9cde06cc0d381fb1ce54c3e8f38244897712ec7405215861a48520fec4671d0507ee7458d9301b239fc0c9805b190a4c3c17991c504863fdc1248e7503fa07ec73c85650b02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4473f80071cee000c0568e6f1b26001401480cf001a07e40048e71172e00d401d8e7505020872008c02901de3a1c0038e77000602b47378d93000202dc05980cf057e4d0474680690d561b849c64009a41e024413540079cfa02b47378d93000a00a406780071cea00ec00082bb1cfe0abc73d8377056a39e4001800d05a60a0c19482f3172e39c40c8920e800f000415d8e7f055e39ec1bb82b52349000e0008d93000639dc15782bb056a093c73d8e7f1cf239d473e83772345000e00080b7005202ec6c981fb000639fc15892591cf63a1c00880b4800b000401480eb1cf60ac473f82ad1cf20acc74682af049639da000c0011d0602b4737802908be119c74391cf002e3a32000c009000239dc001cfdb048649a41244001800600240568e6f0052033c6c9805b190602bc73d80bd06ce000435586b10d66038c37c872b1ce60b340cb8fbd038616ec3ba84f500ea1bc2000c0030052033c6c98069000e000400240e386f239f205ec00903f60d82003c029015a39bc0cb8e73239e033c0038d92800b02bc73d8003015a39bc01480cf1b26016c3ba9265244a207c35592b5000a01bc11c83d71d0502be0018009015a39bc01480cf1b2603ac739819723e239f41798377015e01d47e840af815a39bc01480eb1ce6065c0778e87019e364c02d87750d56001e9a4806e800700240568e6f0052033c6c9805b04a2093c73d8e8b1cea39f407780eb06ee3a1c7398197017a1dd493286ab24be02bc00380031a1608c496040bd815a39bc01480eb1ce6065c03a8fd501c502be01480cf271e364a004c0ad1cde00a40678d9300b639fc0cf80af1cf603bc74380091cee0be47158e8b028239d2004c0af1cf6002473f80b59b26471473a803b005202b473780ef1d0e067c067805b1fee39e48b09295273102be0048d93015e094c12880bd1cea07c473b40af8052033c6c980ad1cde39fc0cf80af273639da057c0091b2602bc01d91c51ce902be0568e6f1cfe067c6c9805b0052033c91280091cfe02b473780770002002c73c80af1cea07cc05e80b50d56486409791c51ced04be17c8236817b364c12882431ced02d601480cf00d2364a057c009015a39bc73f8d9304a602bc73b82f910cd02be9538009815a39bc73f819f0052033c05e8d93001a0bcc0fe8e77016a01dc03c80091cf23a140fc812f1d024f0473a82071d0e03bc0578e7a8477146c1b140af824e47bc057412f816a002400082f3015a39bc0cf8029019e364c0978e7b01de3a1c1f7923100d504be05a80751ce201dc73c800905e602b473780291b2600340fd812f239e39cc1b4919106a904be745812f246502d617980ad1cde067c01480cf1b26016c3ba92650de6490410380ad1cde067c0148d93001a07ec74391cf01de39cc73d89d906d202d2116c1f12219081e0088d9283fb0bcc0568e6f1cfe067c01480cf1b26016c9cd8e2b04a239d47458e7b01de3a1c0a0c0e30eea342c3558003271d038e01480ef1d0e02b473780cf1b2601dc0048e79024e0a248b88e810d621fba014c0291d05018e234822c8053038c7438029002b005474640299b26018c0148e7701c63a1c157825126361adc1f58e89025b145c8ad40e3805239dc6c9806304a20abc22f931b07d212642b280e323ed00a603280632636364c02d81fb190a00a4743921f1d0a01e4741812d08c60e8c1298e8b002a39d473e8e8d238647e48e2830d060a0c3c15985650af639fc737861f033e499492f83db07d60f9474484a71d0104b60148e8700ca07ec2358419019a39e400a812c80533a2c0318029025f15fc829402980c60b040fd90990e1600a2031c0631cf504b674685a310e1018e6428207025a081c741826503f63a1c17d8e85028239e403f841926c239dc1c780631cde364c0fe812f05760cca0fec197033e08ea0a0ce8304ca364c74382fb1d0a330c3b691df05b2050473b82b508ee0d6409782f30afa39ba0a0ce8304ca364c74382fb1d0a330c3b386c9040e3a2c0fd81fd26c23a3403e82b90b461fe4738812f028222c217dce8705f60b621c7c1fb268a106217dc20703f602049b08e771d060bec2f48e8c86b3117c6c985e100b639f41bb8e7f21420be48b092b508ed0bee22f8d9307d21784132805b057a0bec1278e751cfa0e241bb8e731cfe066493d8e79235a458492f8c9907b50cce8368e7e85f7364c2f08f14852f3fdc8e282a8840f0b5422d8d9300b600340fd826f05f619e416c8287052e39e473a807703ca39f48ac83771ce6064473f80d903320adc97887170ffa081a17dc2d9190a0e2c73e406d87d201b211dc23b1cfd099674585931d0508f68d4824484770df4739420782a639c20a5c45f07c2317205acfbd232239c2008ce7d05e60c341838e6f002239fa00acd93029639ec745846d1cfa005492a8e7704a20abc98d8d030aca3a0c05a8e890cba1664103849907ca3a042ab8e7503c608e490c86ab015d081e006801721d102d67458e830aca364c0a58e7b08da005492a8e7704a20abc739931b0b9611d4641820700de1c1c27286ab0d661be405a92190e5608ec11e836706d20bcc39c8e7e84770b342dd81c30a1648e200ac46d03f603b46c9801504a239dc0fec57f005100561328e89263611b400a823b1cf21aac0fe92551ced0996076846d262908ee6c9806f040f) (ReplayFast.packedGroup 6 0x12c2594ed188e61412761c54b0c3d1a960dd89768cfb0b24515440f8cfa103a28ac6a50a293afe9ba81909d7719148ea8e729d5747ec0984ea585ba045c4214e378d120cfc9384e119c4638441268e36811b08c40464e8f9ba624fa746c62f02493a2e1278f7c9d13460c2688da49d0f3fac700824f1fe93a162e2914888730d0415142eb8f62468417584389d070d0404e85c705553a061a085c519a902a6054806a9cff18f433140b78b5e02da73ec2531c4939ee02990ea9cf3186c30886170c3a1af42c44e7785c60b7c5884e758b860f14805442f885e17d2739c5b9252139c629c81f10ab935ae6b58eda9cdf39bc0b181611e5d39be000815f1d75226603e88989cd73bc40b490068e431c8413c4e6580e601e47524e5580ea3f72271c4e308de4d2a42ec5cf10b9394e09f91c89c5701dc03980791db138a689484b29bbf0e7c6dfc06108ce4982539d0f30be242c251dca3b059229ca6d8c1a70a5105060a080b89b27191c3f087c10dc209c42d34d85809a088a6a9c4f31bbd35261eb84ca8e5703043954d3580fe457a5bfcb7117160f5c5bf4d21817e032c248442f885e10842d24d0fa0661912494d32f0649248649489231eee2482679d0f5277e41ea674c2d3215d330e03b82ad24c933060778490993725d464d8c5099634c2412b422b8dfe08ac2584bc1835a11bc8da802f1781329604e85c71a291b0e11b86c299330d0447f4c919b7a18649854c8582723c3262ac62318a9181e3118dbe847319e411c43378e7e1e6c19b86072269320e1598fd923a131d623f85fa8383070475f815f1d5500ae00c802a98bb0cf41b04c578b5e24fa013c027024515a62db8568989f04fc69a92e893b7084420e425f84be0d2c1a989da972f03449254b6585be08444204b3185be210258dc33d065d2c162db85af13550ade15d82b720c521f643e82a08f1f1e3c4d24add82be4cfa55cc6110c2e187499a4137821a04da55ac35325ad2a2e1a9919494c3120423e8c0c8fdb06543f646318b76432a2bbc6310aed29660d98fce894718cc33f44138826128a4f3c5af22d509e62da827884cf13bc13349af867e315a0a2c19d028925d62319380847f108411f428f88be0a3a145c28b232d0b4607782d09287484c9b2455180f632420fbc1f70aa122c60688adc86b306041ac487180e64f720d4c1a923ad07ce0748e6a830b07cc0c24867867a4e22420c5b1229920b62d891a68c03189430048238ce638a240fc5b522b917b62df85ec887713cc21d47fd85ca3b42072c0e51a351fe63108625168d0bde07282f68fdf01448cc47ed81a63d0a3f2c12300a635ba094c19b02511bf613986fc86ff013c1d48449079906ae0d5841886e70dcc1bf867a87db139c8b141f983f22ae41f583e707c639520fcc1f90fca0fc41f68e5a8fcb44141f98e5283f307e488347d3a6e6437a3e5c121023e07aa3c7cd0f12dd0cee2f0833a87ef06ec1fb476d848a470c29c855c8e73456c235872b817e141235cc1a70d710b362dc82cc8e2f0904101470b864e07ea186c5b906191c1e319834b0e7a4d3434146f389a212c2378c4d10262040c08784b08dcf1a2419f8d8503f51376278813f09b91b868ee86468dbb045c8d746d78a6a4c2a0fcc1f922251b4e2c792a48d8f16ec85345438b5e48d2177c54324fe0bba35bd0a31de609cc85a46b38baa26ba34cc5c308260f0422b45778a6217742bb4627810e13dc89d827e8a7b14f413645eb8b6e173c63a92c68bc71f2c2fa45e180ee2c120eec0eb03b917462688d6e85df0b7c177459f847a0c822c9c5530b2915f6268917e8adf13cc23f92ba8ad30844285c6250fb619b43da87350a1515162df82130f624684285c2eb0a851396819864a89770d2c96b41579e723fac7668f7b20b241742128156893313cc7614437832e06fa20ec2df24dd10562bf824887ab0394052438181ee0e021ccc18d0096062a1c7c25d01790d8e2d38fb106690d66072833380960282187cb5716c90c3623e856884eb084413a82f085f734ec2af42cd88fe17d2157d09520c2093c73642898c8e0b2c58d4283878e12ca140c341031509d693f854484cb13dc6a9424ba27a17da11cc45908aa0ea454b4237805e007c091422d810211bc9004005800a3ba476682711db9087633a86790725081e2dc85b7181d07f6307861d063d07ee344833f1a9107e655c83ef1cb9070e2e3848e82834ab41ea412f89de16cc201843704cd0196032822c81c71274314919d096613041da8e8e817b16bc84240b78b9a17d205ac5c50ac102be4ad80af06a6183c8ca87ff100613048d084b119d2419a059c3b507fa4dda057c641015e2e240598ab31eaa2c42059c6270c8202bc5c48b710166171c5c68e6516f102ce3209121068202bc5c48b070fce2e342db923505824f12057cb070fce1a8c320863d0c1e2dc40578b790b7211f42fa85cf171902be2698dbc815b094c1fd403583661412014c033225247f200bc0e9013d00562e393108023186c306831c801b112479e400992860d341a98950800f0cfc1cb4005800a427413a903c800b09dc139902e80071124917400180060bcc0038e77015a39bc0008029238a39d48a09244800700140008029000639ec07882b30029000e0038e77000202b47378029002239fc0018e79228239d40f883988007)) (q (ReplayFast.packedGroup 6 0x27cc62189f4942b13cc27784f714292f2e5e58bc318862f3254bc8c7078a170c84b8d15009a38a478b809f018203a454b918498f336c463c4bab898e26424e8c9d109ee429a4e4cbab09ee13bc4e44bab938e13c457049e993d213dc27789ea93d32e9c27889e893db2eac27b89eca1ef1ec43e092c721ee48da7f7c49d1bf7295c1d484ea95bb18b46fd4a178b722df24efd35915ba4ba24eeca1713ba13bc4ef4b59915a2d625c2cfef170948662778a1aa42f0d4c44d4f2980fe01ec7945213a40227028e8c773078a3c5c10d8e289ab714bc6e991d127513326279925c844f356c91b8cc90572089a4e9c6792741230e66c88c293a3274427789d2a41f165c91d4f978b9e39ca34ec52f0a823e5c34e51fd8b5e1eb28fdc5c32746158a852c35315ed295e24e933690db21b452b8f539ea625f2436c86d14ae2524263894696d72604263897296bf23cc26388ee90db4294436895094af47f48fd8b6b16be295c32587eb0eb6482e165873ca3f747f44b789170c5e19143ef87370fc246848fd893ea40f2a0495c8a8ca3f70d348fd52018422368a5b0c5c716c147f60048af6a3f718bc6d186a1049a0bfa563c2c7158d47e61e29382a3ef14349b451f18242047c69d51ef84a242a28f3d3831dce00528f2c4f5205128a65148f89041e2a728eec4f7010e11f421f51d7890202da211c79f084602da8eac3e51c8d474610283b52349473e2799262822b04cc09a810d022934a647c8d2912d53cb63128f2a8dfb034437e4d418a6e35023ecc6890fb139962db939c894b00bc25245378a6e3cb2189c0751cc904de1898136a35f127c8fe51ad8ce619c49c44cdb8c4a336a63ec5af18f93db63108f6ca2cf037c8b3408581be021202cc5bd00b1469e2db92aa971f16dc2d78b8ea34b3b6c9249376a3470b7440f50a789e22cd27dec60f1f793d4e26389949ddf262427b88fc9d6f3bbc75b4de79ea6283220bcde7214e105a8cccb0716c21f9a8cbc4ab0c3d46564619028a323026402b517b85921cf28b5cf53143613bc5064f5389e213dc6094a1d9ea6287427b8c1aa2c307449be810507a52c561a98b14a2bf0cac373515d89e618028adc9a109ea23e28a6c3531aed45069b58a4a838f02fc0e3513d948a13bc524513b8cea19dc1514d8d852a3632607c133260a128425844dd892e1372504ca0909ee303a6bac5c31ae926f64de84f714f9278e5bd84f713c53eb608287e49d5f23e427b898691e325341a6896a87ff0ffc4788eaf1f59422630c90891a7544d625a922f1fb5354e89a84f509ee2de24dccd5314f613d44dc513593ba13cc4f04a1d9ea62872894ca8109ee270253fc9bf09ee29fa889c32b080944368d48588a20f13dc5f14adba20e2b4c2d98adaa20f16d42e08be296ef039c1b28006942f13dc2788b769413285c2778a08981f13c46074bbb977613cc5d5510587863c52796c3c11e590bee08f812105f52b9e1e191048b3f16ec2dc8ae6848b1a248a241af8c1a186c30986190b3e040c09881af04890dee1b8837aa20b14d41e58f7ca1eb0f1424550f399ee3e62608c4f109ee304284ad09501712c6658c834b1641091629c8245002143ae47d81bb134540ae1e58d3a9aeb0f146ba8dbc89cb192c3f5875b0fc21cfc1a584e520561cf2110c031003e0882874c01b0145432e0fe823ca14f11bc6f341c7838e0cfc0a790a38732028c1e950a1838e0e526f3c49d1bcd42767498a48a13319a424e861ea12b08544a15093939a00ca7becef91ef941b628281ad09d5418630c87cb096127364e684b082d705ac974505983660332313c5c10c4d313e2788c4e9ca713c47294755915a1d5439e4dbf8b724ae25eec3a31b7d234e2dc88d293e327c427b8bc2938b271427b8ad297b72f6c5ee89fca0a70b040925033858240ca81ecbe309ee280a5f0c47f17c10b362e782cca0670d14003433786a6465409f8337100540be1a09025813a0632805c353225e465273dce7b013a3f6a003c68903a2001a5c8c5b7111d2d862e78df08dcf074492d86e6949f293c5b08a4f06a62e42361c6c31b391e5e3d7879722f53fd677c84b097b713c427b8bda97bb13bc4fc49ff93fe13dc27a8bdc93ff27fc27989f89fcb030406581d49fbb013c6c74fdba33a12c42508ebe9fb30b7c40f4ebf9d7e063a515ca2b148539ee8ce84b1096a128424f83cd1cf6013c75f4fd5a3660f4a65dc25d0b9a02f465d86309fa34b9c1e64a2b842628aa73dce7b07993f0e1208fc29f9f0b047414fc38b32162276dc3411db509a613482a280271f240094fbd8c321632052c0e7014938a68498e289a6b424c69a4899a12622623f7d0930fdd1f2e84987ca8357424c0d546e7a1261b9a17dd09305f508b6849822c83d7424c0f54fb1a126487a010d093004100a684980289efb424c97d4d3ba12634ea7bbd09327bd3d0e84993c89e5f424c9c94ee7a1263b9a78ad093262d1226849848885cf424c1734d41a126350210bd093042d3c3684992be9e13424c9034419a1261062783d093241508268498208993b424c64e4c9fa126327a26cd09309b1033684980cc8067424c0194ef9a12644a23dcc7c10f713bce2e0937a9dd30dac12c82c125653b762e38d068e431c849d44edb8b8e02741544df18d4616dc6f885f68e431c843db4ed981d2123a053c0a72562) (q (ReplayFast.packedGroup 6 0x4ef46c446cb843a26ec52a8a7b0c5e191c3f08f2d1529180610e89b9017a09bc436836726ce292c4318865148626d451e8a450c9618bc3f487ab263a06dc0dc864b0fd21eac23d85b90a32320c75d40bd843a02f430082c10c421b2c26489ff10c22db470f92ba90c313244ff886124c51b2e10e848b0d9602f430080a5058227f44e58ab316f227845b8820d08fa021c76449cb8c5e191c3f091a11eba2c044e549fd940a27745888a111d19271e31792891eb91806365821d1e0627f430089c71397272c26489ff24c62aba4e5c9cb15662b8c27b9262938f190c163820d065640c2300c64b0fc246843008a1b138e40a250dc9cb15662b8c27b8d8893fb18846ee89fd140a28446b382c7153e13245534a1188fa423c59549c79aa618bc4e34601841a3d746a9860093fb2aa46ee902893bb16e459b486fa052498c52a84c914a11b2e10e905b1372190c3658e7f24c62942365d05b137240a22c0d3cb127901060208ef08847411c722825321610876321832b10da1a2410e833d080a4a1210ec21d0982108c26dc4172339108e78189fd1421087643680bd067a171496a91d526ae184c05c80b5238e346c26b886f055502f605e8f03058240a42a18eee817b3c0c321832b10da02f42119049274e42cc723821d04a6136a211cf030c961f8497989dd0c860cac05e8535080a1cfc8d0862124a640a4211849d082e425c6ab8a5707961b2c80685812352426408880328d97300c89444db868a1b2a211c9c913d24cec903825d09b502f632587e70d461f843e086430b2e41248598e4704a640a48948a7f084602f453a49dd927e2774160854293bb277432587e10efe3c0c321832b149e412459e90b31c8e0ed41298a1a949f3c0c4ee864b0fc21dfc52786430656127456984b3082f08dc20b4ad3893a10141da8a1b201a160435e4a4f93a240a24eec6430656165c49f85e524ad136e4ee84db13d1286e5228a23148647744da4a198b5e16e45f184c91835284650092631422131c5b64a11a4c62dd24fec621142227f43d688031f5527f627b84ef13f9284650c926316e6131c5084a1989ee4862508d2631705281659b84c9164d280650284c717b527f64fe84c71421192692387ac817b173405e8add0bee2ccc56f8b7504e219221fac4f707ea40f44f9c42314010fd675d847d0b9e0fd451083d7142515d632292f3247a2f6c50c8de713e615d45024a198c4213dc6df8ebb1432173450d48618b7216ec6028ad2861f0c3c52783d710c149664ff9028906b11f441a5255938e2b8a359d2551e621acc9cb5255a3ea24aa925c917120224541c78904a3cb165c2af51d58d1230028dec5bd0b7e2ac28ddc5bd0b7e28b24f1cb070fbe18a44f18d9924b9278e4f6900b13c537363148b0724ba1f8481f8dcd0b7a28b281fca350b8229f251dd371207d13a666384e900290ede1db8a3a8407080c30f4f3380fe01ec05d8f328407080c77c50db933e100c4c542f985f2394285ed0db123138860808e21049a38ca1dbc2cb076d36362dd90bc8f2f1e5c9d44ad1809a363253cca7923790ede1638ad0844f0edc1134d4f822e2a5a3dcc79f0f7236ca54bcd4f152d271e8f2923d09e6271a86dc911098a243253cc4ed09e629e285ec2c70dc1416e2dd85b914591f462dd87d09e6f42f482d8f36909b16bc4264f23a3761f5a4c2d0e323aa436a3c9c01d013d1ba69e7884b1e4500063c986e9000125ce4c28972876334540258017013e114c06083b080db2724814403b807601b287bc56d03a935262ff8d789a5f11d487b4c0589922b8a5f2c8ff09ea269a5cacc0517ca100c5fc4b578b9e26ca0eacdb103aa14a222bcd2f08ad097e12f8a4f061e3524430430f861e0d4c5ab8b949e333c641514f819f020fac6e852498d0a198a923c4f109ea3032352c6a512c535e63118d78a48b130c4a550eba1d625b2507ca1d0a86283a920d3350541487e334867101722c4c90f52378b320bd291ac1ef1981387e70f8b6ca37f07443b2859d000e174c8db868c8b3b06540cb859d237e1d32919c8c50a5148c6235848ea1170fac265426384c64e12843c3f11bc941ae11888faa0b70fbc1f490ba8d971b2c48c5023890211f453d4e7f9232132448841af8a6a06ba73ed1e3040525de1018d350b1925ce4b9847f12ed2bde27b8dcc85f3378c17c8e268d972bdc48b440f881e1b2a4c2c48108fa261270fc47f16e1228e4518e1a918312bc4638ef8917f1a1c73f48bb9c420f8c70f48a3a0e60fa483b487b90f64d747098251207521ee8358e7d2045215e709905b07d24152394c8c11176228c43d88570e5222fa711d0871c460f9c710508787d60fcc8454e25a10e3892846ce25211a0fa4848522586ca0e4290fc4590819421e84383e521190d966908364a30b00e401b80009e6f38c41f08e329287250c1c9426384c63cda6ffc7a50ef60f843c340418082401a2f1c5cf0bc51f4e3e98dff2722390a853c48b03f1422672390ef07d2438a768c47d09022de2714d2c31da137fe9b683e11c7d31c61208de8988745d46434c1187360e5499c8364980f38046388dfe907319a494248319072131c4184bcd879604846ab4bcb918e0f1484449f597b618a44fa89f31886281660384f114092a5e54b877293eb13bc27b8a11188628624f9cc11141527c64f88bcb09ee) (ReplayFast.packedGroup 6 0x14172805780ae045c20b902913a24a2c4f4405787aa3c0c6ab84b3096a015c77c85250e523cdc81489c9250e213a002c0670a6a0b9433892b10aa62b9c0028cd900d902f629a856107860f2c38b8371070a02f238bc6890cf647549ab9362817b1a241cb867324a602f2172c2e50e2d1eae2cb85e509a6447c095832c85f70cfc3448e3724b6001c181830b060e478c2cb87370f56479430c82fb09651eae33883cb0a9e080a359c6430d6612fe2e2833d097e0a8a3bfc5e51e0640a449089c48d6718a432287e10f821acc92547378aba184c33d46e195b64962365c6290c4249744e889e913ea4cec9034649a6ae02e228cc5971b8512fe2cb8499a47609b21b9c1d122c23f5218ec37307160c7210ec20d231902f61bd82e70c823df40168241125102be25f8a4480cf21b405e8643015e192410e86e1015e190c033886d067e087405e86490b8a1b2c93389cb1fde126458381390fc2468439f92e91a66045c12c919d0546130416085191da2387a324c5c522264b5205ec0af043a192405e86e1970a448481440bd815e192405e849d043a190c890901f0c9640a47f787e102721cfc3708b5509e62d6a370c6e109e62df47078ab08dc32e347078ab28d972c2c3148cc9162114ee2798d6689332d545ad8b5309e63db2092c4f3111d02f65858a9916223bcc58640af817a0494057862f0c42191c3f08a79277a1eb2057c49900ce1294436834110723d9c0928539016a236c1e180331b8602f405744c98b5e1eaa057c49d0c5e0d0441c86470fc2171432186210b2e4ef43d680af098221bc9b340af868202bc2798a81214a296a24cc125017a12643178f0314f2497224cc125017a3c0c317864724ba1f848d084991aae045c93e9140893318bc32387e70d461f8439f8fef02724b2c5318a5b059a297a180c8db220904960338125098221b49dc86e685ff2904511917b147d0496033862f0c8a1f7c39b81250b8a1324436935703a24b544d786130172370c1a291b71ae2126443182dd05fe101426b87690eca0c041bb870100f211940cb85d30aca0bf2264c1250b8a019c1a091d510d9049605e8067024a3c0c436833f03a21a249ad9029131213bc546412580ce21b431786450fc24684092806710da1a240e8833f1e064d6c49f41259c0612740e384b326fa2ddc91740bd8c5e019c365886d067e192441981250dc2171432387e10efe286429d84c5099202f45ec453b8c5e191c3ef912f0a762ea48a68c1a8a77191c3f386a325e6188492e8dbf0a763e5c5f946e19e0618bc31086470fc24bcc8d08f5d23e62192092c8330c92019c436833f0d9618bc32287e10fce1f7c3bf86a3225e271c2e28125017a1b84430925d214a14ea370c62f0cd62a2c3f4412580ce1b2c3248833138e18bc37085c510da0cfc32182a325be04924e5c0b523e24e924e3c62f0c8a4bcc4e386211e0621946648ae109da4972419c6cb0c5e20cc260886f9d4a4672419ccd900ce2f342528d3b093a19a4324886d067e1b2c31786430c8a1f843f387df0efe1a8c41985c51d0a02d46e183c30b2e00cc05780bd10de402c430486f8c5e19ac80587e8817b16e423f84f3017902be31780af243a0a8c370c2c10dc22ea48528c1a8dc316e428c86e108fa173c5ff48338c5e19143f386a3138e20cc5618abd059a2b02432caf325722b8a431d2310fb114e62e285391a76025c4334861975e2ea42e78c6b17391fa692e8f130f5716e45d7473b95d236fc57c46cb8c5e019c436893f0b5e126432387e70d461b2c59b85cf18d62c9a365c62f00ce21b424c893f0c8e1f9c35185af14221a3a324c06710da190c300c32b045f08bc0fd4499927e16bc19f868903a24d6a1fdcf31154108762d78a16824b0cac80640ad8b7231d2033c21d00ce448403384c10c020874310862f0c8e1f840568a19024a13244ff87ac824b18bc32387e123421884503927d022e467432440ad8c5e191c3f091a100ce1304300821d0b7202b493140bd8c861eaa056cdf71429019e05e85c510da0cf43218cf507963c647fb83b5043a122c24c864b0fce1dc4056806716f22db41fd85af16f9019e056864b0fce1dc405e85c510da0cf43218cf507963c647fb83b5043a122c30084990d96019c09283fb89020fec28c825304a24082033c0670b5e2f8a033c64b0fc246846d187e70ee2190c2e28cf5076a122c24083fb00ce094c1279077071641a2365c0ad0c961f7c897821d1f56306a056c64b0fc21dfc05e85c510da0cf424c821d015a354c39d85b924b2192c3f386a30fc21dfc321847b279a1b2a39dc64316e211f439d40ad8b72180410e80ad024b27fc6c440ad8c8602f430085c519ea192c3f085b90fce1dc48d083b5093218bc6d1847d015a0492300c49910da02f419e821d1bba18045858b11161244ac264847b0fc21dfc2e286430e7716e439d85188c03087483386008e770b043654601843a18043178ddd0fd21cec59347e9817a0874300862f1bba126443685b924b2190c2e286470fc21dfc19e847b0f57414c365c2ab0546020c7fb843f220636ba300c62f0c8e08746ee8499017a21b419e8b370fc21dfc2e2864313ba284428c82c105560a8c0418ff7087e36bc1da8e5689331804365821d10c6132432588610fd2294c3d5849890c726e453a85b910dd2186300821d1372)))) (q (q (ReplayFast.packedGroup 6 0x249c15182ec85ff366444740af9eaa02bc52542fd952229f42798dcc85f72ce47ae8b7a85cb080458387e105ca24042a28a4515ee26d2176cddb111e270c27b8aa085cb3abc44742a38b7e46f42de9201154108068dd903e80cf0cfc60040418c86019c00281c7008214d405a8f3311b60f0c17386410a6a0cbc2028c7115cd07be1a088388083071c00282d300ce190c19781ef098220c402086150c3a0bf20f7c1c700ce190c002832f1e0614d432587e125e64684172902905f61584338820103de0bf430e82db0966045c1768f31227907be310893f03de13945d784ef176d08063f5875b0fc246849798643065e188439d82fd0c3a0b6c259811705da080415142fd9a5612848c9932f03f90bee0e38067000a0b94169924f07a90b9600281c70c961fac3ad87e12342019c32085350cd2336424e90990ffa0b6c57384b3022e0bb449f82ff05463cc4100c7e70d463e5c54f41ef979e4ae45e941c785ca0bec002864304023ccc4e583cb0786071c260920f1e29071e31486470fbe44bc7d586470fbe1e343f386a325e618840f785b9038e497217dc0050c8608041728f3313960f2c2528d3b0a31071e5fb81c71ce636fc34a42e58c52001432186470fc21f042cb82d3065e41248598e4704a6492a167cf0b1b610a8e49f83fb05fd080e235852884030804101862909820a8c92e84db14010a8e31486470fce1a8c3f087c10c420a8c795925d1f2e27ca151c88f207a13dc2638a12840716e42d78c0b098e2f8a100c2030c52001432587df225e1f9c3de82a320520b3c4f893cb0402282a167cc6718410a8e10180050c961fac3ad87e10e7e468462b85af179e28344ef84c8840718a432587e10f821f9c35187710b7240a427b83f5085a1c4c2fa85cf144108063f5875b0fc21cfc8d08bad13be2cea0f7cbe3038f308460990d11815055e0808e211c19015e1208324803718648f884b2800b001426080570036401446287d88037015c00d82cf0c86171467a8d1b067a055c033406d8b5e43e202bc00500ae01b480285c5067e0a8c03f89cb135e080a036c00500ce190c802837105f5015e03386430036171419e82a3055612fc9d3853500da395a020c3d5095d006e002928d16d6170444a8b5e800b010419f800500ce190c02b801b0b8a33d41e583c302ae01ec14281c7005a0c720e3c5390066370c172859682af171415481570b2e080200dc6430082015c002806709160cfc92181ef038e103400d80e7245e028c00e830680374ce4921831105fa46cc016801b005e0c762698f1485fb4ce40f7924323c60cfc1e9818f039a0df49bf8121023e4d8469d88e705fa407a188c33f07124b741e941c783de071c28242fd8f560b9457341cba1d20dca02bc00500821a2419f80570b8a4b5441c935701720ddc2024057800a015c0338041000a190c672868903a214a492d833f058219a4252849d179a30046c78d3b26fa12b48f28d2b05b64df408b864b0fc246841768543127d02960e8833f214501060028067008214d405282cf016a346c0abc5c5067a0aa403f8535016a190446d83c305ce4b7c84c9357042a0c72052c067008214d400291e305ca02949218ce51e0640a42028ae7017a1f4c5ed40a5814a0ddc92181ef19ca487c57380bd00af15b416a4041800a190c02085c5067a0b3c67a85971a3648ec9c440419e06001416086430082283c814404180ce055c3148f03000a0294321924303de165c020837d01d6072c9b080110636479467e8fef0ae90106344806700ae0d6c28380410179015e1ca867900ae15720abc6290d123c0c00280a50c860ddc1c483830c8a490c0f78ce50b2e1f843f392f3243e14a439b91a10f7a1b0c8148157017a1b2c4e441579e0640a431486450fbe44bc3f087c10c86165c03382f307960f0c25684a70a9e1dfc173861f0622055c9258eef041a160202bc76d0021001603386b30a6a1904002833f00ae171415189af055602d4941809707864b7c17390991e7a080c24582fd06f610146f4437b871a0de405c8e8485fb190484c856505fa0dec6f442fd8ba61da426b87650eee1e9403c859d08ba0bf21bdc64106f6465c70c81a90501080e96a81d110c609b425681ed0501015e00280670d660dc419f85350c86080c20b8cf50cea478c1cd82e5039a015c183441780ce1acc002837100ae0f52101c00500ce1acc1b88643067e14d402b83d519ea19c433a91e305ca080c0e6830789a644d40908f4284070cfc3208535072e0c0c1ad83070405015e781805687ab0f2c1e186410a6a0b9c84c8f3d26c62b9c8f182e486e30cfc32085351c6e074492d800706060d6c18391e30e2e19c4101c2031a560a4c1cc400580ce1acc29a80050b8a0cf415182ab016a01b668d92df0c8233dc2c6405799b24652002c0050c863c0c37090290c96287450789b90fce173c31482c70d4639cc92a400580ce1acc29a86430d1200140368cf50cf2478c1cd82e500ad02f620b8d5680af3c0c02b406d8d66001434492b100da19cc4a1406da562019c29a91e305ca2b9c66c80c50bd23c0c81489c9250e217435b40058d12019c35985351e06190431080bd0cf2478c002806d072e0d141819099205227444f489c90c52192c68787e10fbe4bcc106873f19b644bc9038c890b421a02036c6b31e06019c29a80bd23c6) (q (ReplayFast.packedGroup 6 0x248622e84210ff5239e01e806b1cc603647f84861858e0b2c48e410190c20404473824d1c4212dc6e848e79c1a12dc6e741018202094c1288f7090c3218425b8f731d16375246dd3d3131d230682790b904a63942437c86f145e0b24533486f85962b1a187c35f080e0c3c3c34867a0d623a20eec19103ba063a432d2ff190d218e7f2869e90c3388481a485d8c7e4922427cded1fae0fa47e948459dd636841f48eec89cb048427241c7838e0f142b148398ee6071a419ce351259151630785448fd311cc2c642b580be0ad23d5c62d1a791dfe2c786608ee30b2c1648a348e77331c959473792020b2448342b583ce0ad42f047299cde3edc7378ea71e3d1c5e10482aa8e2748ec019821b1a81026e2e2801d0436026c43346e98c32236c77c44c5908a3e1426285ef09251b863348edc83bb06840ee46dd878a272a322c63f0c891b6e1e291fa8d9716ec91f910a8d8714446bf8c668d6f40ac00d46b38a96006a34ac5c3108d0fd61fa876889db13d427681468c8b1a1494f462f8422083c54f46278a5e173c02c40b38bd602cc63e45c1927e08442e04601a13a3a4c1078aa48bd3470c676445788ae122a2e0c93f042628e229cc911121214e448b45a18c7e432c18d459184222a8225fc4bf1202084448d458b96a2004a2c2c237235d160633a8679073515d619f835b2141157623a83fd0da9151630c861d1bd114b69288f15078e048425a42ff8a5a0bfa00bc04d002d150e93c8e648a7312048d34519893a4202272c3c72321133e47184f1121d12fe109916887ab084c25f91ed0c460f5225fc5bf1eb5129629f8a28885f173c49f43df835a0f7a0fec36103f910b6057886c813302645264417895a06421eac7d71dc235e2188c5cf1aee178c6978802815f02bc321853f06220f542e383fb160e1f8420b83b50f624b1c057831107aa027419f842d031e04e497b442d822e10ba20bc0af085a0c441ea9377082e4e0a216c311015e0f5458387e10f62361c08b842d076a4b1c217d1a1127e162c10892e914c510b6057831107aa190c9c18d8726ee350c254901e87ab2c1c3ef912f0fc247d41ea441788d2321a206c44b089a208c12243fba46e09121facca10ba50f5649f854515862bc455a8ab68707072c3f7437d8c1619ea188c023040a3b5c01182050b6e18a41be41cb806231620b2d2e90dba4ec2052c0a5039646ca057c86d160e0594188833d0fce2d840574165960e1f848d0853f127e0e0c0b283d5240216dc44784f515290f565c68b8f071b13d44474165927e0e0c188833d015e171c58387e123421a242db888f09e20e3493e816525ed0e366008b868707279449f8b070fc24684909431186ce14fc77f8b070fbe44bc3f0862906220e0c2978dd3076a0e348a68cdb15310e3658387e10f624ea429787e70d461f0454d85cf21f231944f3820b0db617d21c1cac320162ada188cb070fc21ec47aa893f0a5e4ea431485cf062102be05780bd040a3b5a057c5b7015e2c2c31780bd040a0df689f852f127d02be2de80bd040a02bc27b80bd040a16f458387e10f6215241dc8efd139d0dee09f854686e31f843f387c10d4610ba1aac4b1139a37bc257431d878a2302188c5b51b250c1e2dc8fe685ff188c74e42fd8c663d1217dc5af26b50bb61a08e7a85cb066c72a42a38b6e276a0c5c633272904968a4829b031a064408291aa81c70b1c31340238402010458387e10f62008c221818b01c6049417240e3960e1f848d087b125e6188415182ed1be64ba46df8a95022e038c54342ed94be31945de418b88862c1c3ef912f031604947d58c1e83172c1c3f386a3182e30ec7cb8bfa804702f458387e10e7e46843d8820100460cf402086430d120744221818b05da0bfc10882fd05f50bfe9ad8a6285fb1ec49d4854907722e8a0c5c1d10d120cf4974811726fa062c09c93b1068a001c14d923722910bb69ad8bbe85472ea46f98a7a817b2c1c3f087b10402010422180bd05da0a8c172c2e505f737cc10893a9175d0bb6504888e817b127437480bc85cb47d454042a3960e1f9c35187e10f8218a46ed888f225214bc0fd8dd2845f471c1cb4201a3ea24fa0fdc5cf085d02be6a4925c804707ec02080231eaa36640578a2d1be62af2057cf5512023d5458387e10f6237cc108854907722aea011c1fb008202bc49a890312362c1c3f087b10c52083c2c891ff004614ac3218b2f0b32190416393970b0a2c920fdc0af008218a458387e1234208bc0fd8d991276497410082fd26762eea100cb070fc24684020864312260bcc2cc820083f707ec117cad715ca2c1c3f386a31f2e2c0a100c1d1067e05741b3820d1f360bc47f580f9022e062c3e48e1506aa3dea0fdcb070fc246843148d9924ba26f44eb933b13d902be0fd80410c4208bc1518201160e1f840578a33145a473c51242a3808207ec11782e51eaa24d4314822f160e1f848d082a31eaa332449c42e5808207ec1178b070fc2468415182e51bb62a82172c04103f608bc58387e123420a8c3148cc91ad63bf4553422f85fa2c1c3f091a1045e0bec572422f960e1f848d08629045e17046648d6b1692368c5c4422f95fa13cc17f41fb83f60104321832b045e0b920fdc6430c0207ec020864313c6083c1958df5209107ee32182ed251a0cac26781fa85db2c1c3f091a10082) (ReplayFast.packedGroup 6 0x151c05585d30eca135c964819501be1a446a385a308ca0ad43bb401f8196007c01781b326a1007e2e28557270e0054339821b003e49d40d380b501620e5c1ad805e816b184c30a91e1076502c62ab9275034e05642f9933d083e14240d891930f0e174c2038c691bfe1e943b280b108be459c3c2401f8aae19cc00a841f0b8a0a9c22c92c90d221cbc3c3877b0a8e02ac030846700860ae49cf859b0ec900561a0809d0932007c6c39025020a00547af81ef0d2a46ac0f680cb243e09b439d4015803e361c1a09025020a01f424c809d075e0054337801f1b0e0d04812810500fa027405a821b07821a649bb8d9f192a45f205ac01f1b0e0d04812810509323a0c29b8e830682007c81280150cde12642749334802b007c1a090250c1a149c74180b507820fb426c80148a6f31148d945278a4e007c6c38341204a041403e809d04360f0434c9377192a46ca293c01f1b0e0d04812810500fa126404e83af9db64acc10d8c450d3246ca018c48119e1007e29b8527006200bc00f83c123ce4ddc29283af095d149e29b809d068217148fc84870a4e4bb49a8453789324bfc35f449989321b742ab9377270611a429b81d1190d14de36e8537013a0d046c39025020a086c34c81ad23651b7629b86dc8933126429bc0810176031492d88bc893314dc1a087130932361c08290248933171424c92b305ea0e1a45ec4910029215e19785449083210408b92e90e5a468494b87531dd23222420c09d0682361c0c781b519091ece0da81648d8f0834363477f8c4a1eb23b8c5af25411c2e220850100c6122c637884b25d635b2384c0d918d91c06919822f091d1b2e4a68fa7135515862b086710c3d1a0684890c704a2399a080c10110f5128e68f84a28cfb11ac82c45e1803a32f215ece232119079e26a84fc80bf101433486810d9619f400f86130c1600bc018805f0e02085202fc6cb0eee1a4415e805f0cfa00c42e987090172135c1af826d06f211940558cab0eca4a3c0f385a32372167413785e08e13184c305801f005e00c4380cee70f0e16343bd83e305ea1c043f146cb8062090a33ec031048619a433e8681a36e4b0c67b8ca7017119f6309860b0d22163419645cb8c42172a332c63d0cc917462dd910a8b9719b46da925c8b1332cc97444bb8c7a1dfa21cc5350b1e18f48e2858885db4edc25d4005800a2ca2138c20500450956163823104aa3d72071c35306c500160028ad50e122fba002c43901c600145f685d504e22f142e58beb05da3a0495e85e5173e1c2c6b8835316dd0bb61388bc508721a1c2e58beb01c607bc27e40e393f600145f685d51ed6172c5f5862514ee0bb456a8d8d041a1b2c0718bf109ea13c45ec8be917ce0f142e842ed84e22f14176868708732fc48fa8bee85db09c45e2833d0b962fac2e289fb000a2fb42ea8c0117ce0bb40ac8b9f0bca46c2176c5cb17d617141389177178909c65cf80051ed6172c5f582df06960bb46458681040a200c405873f0eb6272c986873d13f60964160827115aa171421c45cb8b962e7a002cb9f165200145f585cb94ee084416f884117dd156e10889ae800b00142e5855b0b1e19f2384cb9f14ee1646163836c8ab714d43848ad50b8a48ec2ad8591117a0bd4573470994ee164459480050b960b1c106939717e21b4c5e28755173d164600285cb16de164456a8a7716523d74396912f0c6a19fa2c8cb6f0b22163c5f88f830fc2468438482051b462ca2384c5910b1e24a45f8459196de14d46e1923b040a2ca477d8bf10c7a090c99644a5859631ea002ca77094a2f145f78b290b222dbc0028f2517d500165b78c5f17e22ca47ba86d7000916465e28b290b9e16445f586d30cfb233c5f84591842231943db8735115a2e7a252cbef0b9e0b2c2d785f70faa1d6c39e8b9e86db083413c870926750bb62e78bee854b0fa44e342398ee219f20efc8571bc20fcc1f38e0c80cb127403281d922a2077a02bc3290c3a183c02b41df89a21a1424e90f680cb127403284b509a24bfc0ef406580ca129c11c82ed05a508e62538065139e127c1528ef9079a08e443281c9091108e603284a1093a0db497f82391d7d0db630e86190c2a183c34281c9039e198c7af8329043e09044bb42a580ca129c02a83c7076a127417681b5054a0db425289c30b2112966cc84a50cfb29b41638aca894b188c25285490f6619f41638a691b7e299233ecac525722b222c8ce07206a0fac81d436d8b22314c1b69369144d16466cc87530f6219f431185490c021eb427789d10b2228b24e8c2132536291233ec771061a261a152cd990cfa2b5c5e48bdf17ea2cb462984ef0c4a0a9233ec6230c5e15243db87b30eb619f45e18dbf178d19f69b4867d06dd01964e784a1093a183c2c7918300ca129c0ec8c810cf23afa032c60f0c32163c2c484a10c3a185432f84b50cea019497c49cf818a127436249cb8eb61cd43a389de8437086c10c803293930ca431f832e938f4614035406f81b201ba4e2c06100f2118c93249c3894a3e24591820d159526f62c78dc28c5f18bc515445580f6020422a49b98b6e3c8a4dac5b10c46181c6c087db076a08143df91a48a87150c63349af85961d522d2c6890e4915762d785f50aba1692434c62510d11c8e496825d12c10a7e0268723169e0a7c8ab4943a6160102494c6d70081))) (q (ReplayFast.packedGroup 6 0x14248b886f9025210dc7e081751fd909ce1cf83e307ba0f64628856508ce41d425c907c846722c40688cb48443038401b88b10d5a1ac494086f9011647343f6841f069107d601d841f08620ccc767416d8d4a23ba05ac0b520e504761f98e1a816b047483c80b520ee05561f38005029312dc9998f7e823b047420f8148823b02d483b84ad20e20ab470d803d023a398a0a4c0b512e641da06dcff9131902d6245907301b641e405a90711ade052205ac0b502a904ee1f5813a82ab110483a80db20f2107c7bf815507d6386a0aac4b718a2326c3b584d508d6140c8b881ad02523f0209dceb51161036e20f8d25095a386c838803d027641cc95783bb0ec61ad4458806b1d9e036c6689064827741c470d813b1fd9052683983e3000a12dc7bf81b1229d04ee95780d9007a01ac08ec6ad0ec20eec83940fd8246042425740f186ce386c06e80751a4a03c41ba838720de419441482b120c604ec98c900d0aae0a2a078c04f00762ed4228901d245e363c1489065201a4f5c83140c18bae41f205dceb3070500ee08e822102da41dc06780bb1fda04dc01d90711c36239c01e86ab0d5a1ac40ad92810df205547e080c1102e4ebc0df8ecf0a12039c8bc906509aa0da40a3906f01fa03c2060c0c11d9e02ec7f681551f82057c79d804b023a041c0a4812282ab00ec838822102da02ec70d88e70d561d740a4811d20ee02fc0888155101a0d6a060c03b20e208840b680bb1c36239c355875d02923fb408e9077017e05840608fc120ea04440aa84d503ad05260ae803b20e205b483b8e1b10221364767403b8076386a09bc199032e41bc078c1371efd03060b482d68077047405d8fed20e603c4073906500b603047bf819702da41dc22f80cf009e00ec94a8cc31572418a01dc11d02da41dc01d814903ea45ca060c11d021a4cba05dc27320e202ec0608f0920ca02fc1048ecf1c3605b483b8233083e10949e79074846708841194273817603047849065017e08247678e1b023a184430e822102da41dc0678d25086209cc7e088111f66058c13782771e76407408380510fde318c1ce853f26dd09ce05f80c104123b3c0b69077086202ec78490651c3608841398fb286b713541b1427384de09cc1ad436383ae41d21add2d320c5052670d8221116201bc76780e72631047608e8ecf02da41dc0739065255a0e9a08ec1490176030408e8fed1e12419470d822106c63eca119cfb304de09dc139901d20c60154119855720f50ace22e90748293107c0b69077084a41d421893cf20e1047670d8037029241e4110816d20ee143c4a286ad0d621ad494086f90f161fb47e0835b20e20acc20f842502390ace110816d20ee033c05f88010116121479d845d05650d6e70d814920f200dc11089450d6a1e2c356928102da41dc28780bf0862205c490880106b50b5e16b8f3a829313a483980c101e21b047f640f19d9e386c01b816d20ee117c11080cf036a101c07886bb0dca1bdc3bc8789058222c4355852720e2052424287ed083e10941a4cfc1023b047483a414980e605b483b845f00c2033c69185090a1a45e426a8537084a10d483a84e71f8205840ca81bd02921dd41a4914a8a6f033c05f8801011625d41ad452791621ab43b0803708620eea274c4d920e2039c832816d20ee34942f8907d20f6323c253857889b3039c8328e1b02da41dc839845f019e030468685650be2179c83e44998aae1652229d3271efd101e11083ae87db12b483843afa52a22c21d3c5f120f900ee70d900d007640721b1c26f04ee0eba1adcf3b05670b5c83a42ad87de386a110c16d114506161b1930682db033c69280ef01d203b48328ecf1fda386c039803700b60acc83e816d242a01ac5cb901d06b60f048cf814d20e64abc1108557030a4a042cc90630e160ab483a8463260d05b670d80ed1fda03a476780ef20ca05b41e09079074e3cec25692ae86b70d6c83c83c187d641ca0b6c0ed1fda0d8c0b642d782ba05847e081050e2105b6077906501d23b3c70d82b30d5a4a0416b86b10df203b47f68d23083e11d424585b90a12206c0b69238876720347e042d79f660b5c13783af84e60ebc80e43a78d5a4a040b483a7102a1bf480e826f075f34c4831435b8332296483741a989ce06a2159c0ef20ca0acc70d805b01d23b3c01b807301da3fb4067907308ce0d6c83c83eb128a1aac3ba8363832a065c198cfc10f923dfa110c055233e155c198822104de20542568f3a86b7145c3954331879a12b420f88011e750ae67388242816714bc04e8f2108ea02ca15ac639069a17547ce42198b9e19ac19a83630e8e17fc10c42a7858e083c3904219901635da10ac18f04b2339a0acc65d218502d60d88ce0816308147e740ab841a0b1433587cd0faa1c6c8d0875b04fe3e6c1788acf05c2311a04ac63d0cbd01fe15793d11b5d007e79c8dc9049e3d02006c2f5003e003410c826c801b007c33986170c26182c30a85c50ac20f0400682ab0f8a0852006c07f0cd2003404a844d050a02e43d285d30be23274348401f8c26237c3398669002a171400f82a922aa1b8c0068214803f19cc2e28557270e007c05582a719f6116423480ef019902ae33480ab22a217142ab8453016a005405840ab802a171413780ab0aae114c05880b594e21a42058d275066102ae93a91e10172) (q (ReplayFast.packedGroup 6 0x28401b8f268087016c1f880d92446010a037ce1b014241e41e080d9006e3cec01c81b3007601bc235841920c62514356928100f63b3c0b480890dfa09bc672906480f700ec03d867c80df028483c802f20ea00dc79d803b20ee035c070850f1d9e01ec64e907d1c3600e403783f3128a41c435586b50be2013c387878b20ca06ac051921115a209bc831901d03ca0982060c11d20f1028605088a3007604b2050c0371e7600ec0508e1b0072036403586ad250203042358517091a107c2268148818300dc79d8e1b0072036403586ab02b648a4017907520e6118c030807901ae3b3c07c8f7f01ea065c0938775018206b40d98fc120de0d4438f40f98142035c767804f00f60014839802f20ea118c1d180371e76386c01c80d900d61aac90483db0c6e018426080790076348c69281b10182065409b81991f8241bc0859131193a0c6483e83ab0ace00cc0f0868b01f203ec304849a818301ec017907508c60e8c90483db00c201e401d8775019a11cc06040d7806e3cec0b480d6814300ec050846b02121242050c02f20ea41cc23183a320e20424050810307b6018403c907701c206142b285d7191e41f2084d071005e41d4284851720ee01bc70d4103805e41d483983a308c61d9c92f87890142142428b907701c2108424240a18d9200bc83a803b014241dc235848d083e079c20440a18d92079c0eb4063a0da13f2017c0a11d9e018c7f680371e7605a406b802f20e2011c0aa841f1c364abc11940a1a0e6018c7f680a1088a41dc20f80371e7600bc8388d2302063f0403a80f7032a057c084811908de020401d80cd036641bc15b82b120ca0a143c9826a823300dc79d80631fda040c7e0815f032a03dc03a846f0142111483b841f005e41c4040803b1a464e0c08480cd036641bc8f182b682130f8422f839f00c20384023877524ca481463686cd0ebe497c2868119077a052c10589b8820711bc1ef40a180c63fb4017907102aa41dc07080a108b611c4839907d1c36175468640a1a0e6386c0aa907708be00bc838839f00c202840318fed01c200dc79d804707fa348c7318d0d0d5648240ad828f0c6e040c284850d018e3f0403a80f7032a057c3fa81470e3e1a2c891849705be14cc3ce410382aa41dc01790711cc61ac437c80631fda0384040803b011e0332050c02f055a41c2031c03b045900be01780371e760284767806301ae05a40b18fed04763f02068c10b26510286027803b08920284917802f1a4a0dfc74280d120ee11a4291848c81a300ec224804f014200dc79d8e1b0072057483983e901ba01ac35691eb044100be01b802f1d9e3b7c2718037096100be01b8f3b007e00bc7f680d302d203447e081a91efe2da428480c681a300bc7f680371e7605a406b9079020606c4084402fa0f2020401b8f3b1c36034483983eb116200bc7e08163070206fc06b80df20e100be273915101ae0574273880d005e458a031c03b00c5035e01b8f3b03ea386c83b80d7006e3cec01f808320e61b3c1524221823600dc79d81f581ea03dc19841bf806e3cec0b180f70d561ab40ad9281028e00dc79d816300760674837846f1e1a3c1c16b415588d20a2a0a4c8011d9d042601d8fb08207065401b8f3b01ee3dfc70d80d90ae60e043729071028e037e26a8500816b037c5d0408f806e3cec0d881a7035a3dfc7f68fc102be10da037ce630e92248201bc03720e5010e01e8944806f01bc838804320f200dc05a850907c612bc084808f1efe12dc42c8791241248a46288129076641d2047c06f008612bc084932e80df010c83c803720e601bc83b81f31d9e023c83a8e1b029204ea047d073008641e470d83eb00de41dc70d803703e63b3c83988b10d621be43ca804320f200dc05a850910b23dfc0819327101a3f043f68fec80df41cc021815520f1010e70d907300de41dc22f804307d901be28b80b4808700dc05a850903ea398c3a487fa806f010c83880371d9e06047f6817b1f82065405a815d0a12386c01e80d9037e1bdc94a92af00d5010e01b8ecf03023fb40bd8fc1032a061c025815d016a010c70d90730a12349406c81bf0dee4a54037901d011e48541f5906520f21c0c353406f889a349414f40439c3600dc76781811fda05ec7e08195016a14240ae907701c206fc37d878b0dee4a540c3803b1a4a010c037808f203a2ed466a81ab15a2331498c41ab883e11241598484808706ac83b4037816a0574284804320e2386c13b8fed006e41dc11081ab87e60bca01bc0371f8209dc7f68e1b008641c405a81ab05e712b483c41ab80fa03440ae8509007641cc1f588b10d5a1ac494086f9037e0664837846b0356327c16bd0630dfa419201bc2771fda386c01b80d1016a0574284803b0fda1bdc37a9295250222c4045841f2462228a13bc15d016a05d40e481d11f82114c28f8e1b01a2016c039907704ee09cc22f907284ef386c35588a3116109ce0cd922902b61dd44ec91c106a20bcc1ae906e8087010c0688e1a808702d4021907926663dfc1da815d0a12386c40890770a4a3fb421b86f7252a4abc458404384e63dfc0218e1b1f8202d428483f111621ac437c87ed264e3fb2021c15d20e60f8c021841f086210a483b907509ce43fa021c0430466386a139c273096e41ca139c2770ed609cc839428b8076123a13bc15d016a) (ReplayFast.packedGroup 6 0x8640ce86d3169a026c01d419d807617140978219169617340ce8b4d064e17946b08d06833b2d2c315820e825f04bc5a68b110b9e49b44ad412f84321a1c01d819d1692171419e812f166e003433d412f807606745a485c504320cf43438c0116862cac23e8403045a0ed4097422d807606745a485c5162232045a587b9149504be01d85c504320cf43438c01168604bc59f419d96222cfc31d819d0b5e00ec2e3895b06a60c42110c80904cd086649f85cf0b5e2c8410c8b19049508669818b2081e318e42ea822080d718f42c7932c807701ac10c8b4d045a2c842178aa7149624fc4ad82a716921b4c5888e7700760d4c2fe80f080d710bc5538a4b127e2d2c4ad838f0f8201aa116caa7127e08b45a58cbb12b508b649f8aa7085e292c90d8b4904322d342c7836705a60b1c6e58b3709162cac23e90c884430d349064219927e2a9c7988a4a842b0d4c078409b9496256c58387eb0eb6315c04d920b1641026e58387e10a6a188444b821513aa22549e18b371686026c33484131e2e3df210acb070fce1a8c00a8b37127e3e5c595420f8c8e1f7c8978c671695082e5a68b3f0c5a2cdc49f85cf0415067659b85cf0339082e29785b90c8e0dc4747419d8a5e035602c8b2a808f084c29785b505be09744568c4d23b61ccc39680470e0a1efc94b85ed04f2169c2d58c8901aa058c21482bf08ca067493541f58a4a21920f2c8610e6d0786163820d19623e6a0a1c5b70422050a0ebcf4b0cba3d820e1c04109a632420dfce2f0cba38ea0d5c6411f8506a61dc85bd042221cc9004195893a13ac2238fee830b35b42688fac817702ec9204155a02a403c1f28e008297173c25141418c4a267c0938497228504de31280e081c716e48ae40e181c208044a040e181c2038c49c84811265038e09b893b01c211d449b863309a21a149ea893308fa24d40fc83b501c61b146b6849d19de13ac1fe87c3127d038e49d846f127e173c071882d028244dc05a413781c211d4499848108fa24e449a84d1078a07e2070c9370c66055449d80e1026e24e40a5893c82ab24fc2db89370c664a820a5d07f02931b0c3358fa2828f0b2c74c41378c7a163c8c189331ede24d449c847b20fe13cc49b842f0945038634284d101c224f404ac58f0129038649b8633104203849288dbd1922128410d891b0b763e8a070c9370c6624d42dc8fa281a319b46b3875b08ea0dbc0da93d48047190c2db893f01a214bc0708883067a08148cc85c7004503464a08931127e173c06840e1928218a4070891a826b014407e412d8c1e187425085e8824f436c4d9411d80a232fa08ccecd1daa093c6d64115908a213c0b1885e821f42d482582531c91042e19787d2821347bc71e41039b724f1c2bb40b5897e02d207dd251212502ce2e785c7016503e698291190229006e6e383c5118e006a078c25d0432489a03dc18d073203a403d40e5809604140bd812281c7038c49f833d123624bc12e84bf0f2d038e49f893101ca038c1a5892e81cb18cc49b40e38cf216c418840e1927e36dc48140d181a224ba06ec341013a085476d40d79c92094485a40d3a75a3922068c34b101d02a629885dd007502861a585cf0c663e72047c2d3043e028405480d101a63d5404782c9058e2902069c0a1015216dc06880d3043e0b4c197903105963bf454e40d39dfa288a068c4bf01510306523820f154502d6493893b041a244a054c23905a60cbc2cc90b281430b4c10f83b71066023e197903080df1dfc49f406b8f9a174201dc5b504ba0b8c071403785aa1602017c06f1fda00bc0d1803726520344087851b007500de0378fed005e068c01b8d25026a1514258403ba10213f2017cf7f20e600bc83a80371e76386c01c803b00d602a4628406b914601bc4558fec807702d470d803b1efe41cc0378fed096e41e403588ab114501ae0378fed0a36069c01b8f3b007200bc83a90730746118c050907701ba01ac35592090eba33744ba808f08150286839806f1fda00bc83a91510142135422689751d9e0ebc3bc40b5806e3cec70d8f7f005e41d4839846300de3fb483892af016a12dc0d390790a3603046709076818301bc7f681a7005e41d42318e6301ba1aac686875d047e075c047c5cd09aa472c83e403b9efe01bc7f6803b083e023c0519076816b011c64b80a98ed61dbc8b886b501524d4a051c51f266102860378ccf1fd9023e20f802f20ea01bc7f6842508423b3c838804f01ca0bdc0ae8fc1011e037470d408f833611d401b8f3b01ea00bc83a907308c601840378fed00f2069c70d88a3007201ac07882730d5501ee22781c31ac901be017907500de118c839406f814241e4051807b20fa01bc8378199014241e4017907500f200dc79d803b1c3600e406c894501c21ab435882b1056e4a0437c90651a6a02d404781ad1d9e143c7e0828520ee057c1c08c4920e102d60cc80371e7605a406b8815016a06f4137906506ce0b4203dc06f20de0664017907500f200dc79d82bf00f63b3c01f80d30182386c070c05b01f10306050907901470f0470d407b80f641c4050803b1a4a028c06080e081f3488c4a240a380f641c4037906f057e028483c803b1a4a41cc03080a301c341dc2358c4903e611341a081c322ae1232051c199005e41d403c803b01c2143c41f8c6d0f1605740d58d1a80f7))))) (q (q (q (ReplayFast.packedGroup 6 0x16e423f813f0bb61764284863309ea04bc27e848b09aa062c0dc81b700c200d42828d69035a06c41a98ceb05ca334a030c46f1b0635ec03c80610746103a0c5c50900de107c245847f02ba1ae4682413f8c664602097c5cf1f0e122c7148d8a80df04fc03782ad054e213415888031f7230fc0978c38827f01bc15684f50c6604fc2d785cf1f723e1c40186230c4a1e6c9d98b44827f01bc15684f5031616dc619813f27660cdc8e491d30f362e3c1a585ef0f4e2f5c6308510831726744d5812f8c461372037c12f09ea18cc03786230b6e1aa47c3834b0b9e25bc11f8569127d01be15682a7135a0ab409784f512f21204261814b0a22062c3d3834b17ae1b8477f806e85630a9c27a879b18aa4ecc61a42ad825e13d403f84810986052c28887a72342057449f8d4f25d10aa608b8232854b120403f412f855204bc15242a989ea0aa459389090ad225e2154c4f50902130c28887a718aa2ce4221877e854b0aa427a815d054a2f0c24084c302962f3a152c2a50a6a18f42c786870da610e4951855f00d619a47d086bc8553262c153c4f509890a9603f82a509ea12040a484c302963082152ca0b13f205262618148851f4ea449f428b8b9e30f2142ccf90961061e4ab813712b618cc03f84810ee2257a0a7c4c300fd04de0708137030e099c2688d6f1ada0ed41e2811712ba33340a7418792be04dc0708267030e0a2c2688285026b0f1454b813519210a2e0708137030e257c133868509a205ac142c95d0b620f540a7418792b2257c133868509e223ac268816b12ba053c10982770f621f342e791a70c6211d43ec895082d749442e183c51b7a12d468a8615030e1c920a7c16b04cd04de03f8955026e099c4af85b30c4e25742e7847d247213dc27788eb029e2562133c2670fbe44bc4b08fab12bd09de6f5824e84cf2c1c4b040ad859602b207ec0fd096905ae0b5824f042214fc133821104ee156c915895e84ef2544598896e84cf171c683861305ea1da42ca81cb049609dc05c935108e2099a13bd1b704cf4714696424b864e101211cc98d09e223ca0b5c24f124605ac632892a82d71ebc89786330cfe173c49540ab850a038203fc97d0156251c2e7824f00fe247c2e887cd23423d7407040ab8b9e093c03f891f058e16bc13b85d10f9a1ec438d91a10f8237ac4bc816b12f6163c369896305a635443e880e1041a3e6c055827f0c0a10aa0b5c07f123e093c2e887cd0f820e3c4a9407f84ee01fc343833d02d6173c11c83270da617946b092848473173c11c894702d6093c13b88050f7636cc0b6897a8473251c133895282db10e411c416b81c2093c4bc8c6504221edc39a82a480ff093c4b1807f12f2173c145407f80fe093c4b182cb0b5e09dc2c7897b0b9a17dc3e687d523421d6c070862526d21eb40b6834112a605ac477416d80fe09dc2c7897b12c616bc12782cb0b9a17dc3e687c10f3e0ff4070824b068a02e414782050faa1d6c9b485310b4e09642e2928519aa0aa432b816d264a13f2147c5cd0b5e258c12782cb0bee1f348d082a480ff093c4b182cb0b5e0a3c4bd85cd0bee1f343d891a101c231944bc807f040a0a96456895280ff17143b6807e851f258c13b824f05960a3c4bc8239040a03843aa8952851f173c127828b874a084407042858422093a13bd1f512fd09ce648804084d70b2c036426786a642da130d00d049d097696f8243238a3eea11bc053046e048c702854b25b5053e6b684d11ade12746fd814f25ca1a149718175108e04144e68cd90cd23a141e18d3b0ab2154c78a91830c2218f431f82491cf9093e0718913122e14bc2e7824f12160164484424f922e094412780e3122609742688261099e12740c28d6f1e3a13aa130c91701c2038c48989051fb202cc480425d922e093c0718913122213d44718539016602d2128c91901c6244c48b852f0c522c1c6e987e10fbe0ed40708cdb1209093e0718913049e242c48483b90c0e245a127c23f120e038407189130c46093c482834b1082238c4e58892849f03840718913120202d42df850a847f038c489823f120202d42df824f01c108fe1288919047e238c07189130c461b8448789170b62241426e890c84a3038c5c88912847f03840718913122e16c411f80b5049f1cc4482423f81c6244c48b852f1369070e97480e081c72434071891912121eac3ef912f1f56245a071c0e3121a18cc0e1890b0b86242426883c5190224540fc823f08ea3e8a0e1c90d01c616e4319890908fa3e8c48a863d0b1e460a071c90d1222070c071890901c218940a489150a6a163c6e3824e829312043198148849f0c1c485423f8b5e245a0e1c9091222130c48640e3a17a246407089110386081411f80e3121508fe48c80e10c961f848d0843d078a406a11dc4150571028e07680a2847314d44de4233918e4742116c5b10d3904961a0812483f716bc0fd4219a37e38da107c5bb1a71082e2d785e2837719a402f9378833b16c46ad400d8cde0032097c1bb05d9035623f853a81a3003436c40a18596028204dc2cb01a100ee49f803b04320cf42d7809b169214bc2e780d50f6a1efc3518df1258e171c0fd8b3681ab173c04d8b490a5e04bc06a8b36825f086401d812f169a026c5a486230b5e1b840598ec50fb504be04d8b490076086419e86430416171c8cc409b825e) (ReplayFast.packedGroup 6 0x31606286870c7a197c2c78990800b466c06286870c7a197c2c780e1022e00141da8949022a2642002c08d018a1a1c31e865f0b1e1fcc08b80e1000a466c08580ed1292264416e814307ca0fc482a410b818a1a1c31e865f01c2163c108899081db384c70583e31c1903ae0708589030d027e0708211130d0136074804d1a0e027a06dc5550b29032e03f88670002421c1e840c581c2466c4a480c524fa1ccc3de89931b662652062c99323362524118808d11e6045c06d80c5096a07cc1248ed302d2058c7f98fc503420a12062c08d000a23cc08b919d1326466c4a48231018a036c8a880ca81b7466c00282490579032e00288f3022e032c06d81f30969032e00281172336190c89882850196064c1248f8126a61b7c3a78ccb0999036e08b908b1b2d03168ce80bf049204fc15e81f301da0ffc45484b0818312045f0408d811a1a1c060865f0c7a264a060d19b018a03ac08585c70b86036a012c02501822d02012c2110049042e343806709f903ae05b833f0d0e466c0e8820301d6335402f821906ee4d42075c0c503a21f64206868704060cfc03dc07b035a3cd206dc0e11292248c4c891a313290316002808d2336264c2c780e1129226040d48990811b1594002808d01b603142ca40db867e1a1c8cd865f0c163d7c095848b03a2080c38040c5811a1a1c00a85c5018a4512046c08d2336252412a8922818b466c334805f0836036c26b408da336023458640b7816e0382046cb15011902de343810b01d6031493e87330e5a1a8c897889b242e0d1405b815388ea052623c807e816f17542fa85f9016e16ec1608393067a2b0a085c153076a03ac2a1919b129a466c343866302a622fc0a489470dce0ed431286670c16183c2a9855707961bcc6de92d5024600b4123810b070e40344db8a53106a28920a4c0eb233605844a38149129505868cd894882bf112c245410b821609820a9c6870d3504fe71288bb07e20fac84140eb8d0e198c30780eb095d045616e814281d7045407580e10d0e199c45f919b0b2a155c09f8b8b15262ff40af8afe827f1a1c33388bf0b2a164c34388bf022a038431280c50cc6182c307919b02a62b644a389090b760b741638ffb01aa04fa0a9c6870cce155c08a80e10c4a198c305860f117e466c0a98b81150a2bbc0afc2dd041a078482183eb208d054e24084c3060e04fc5b38dbd0b3d04fe27a91451b7a282a097cedd09150456343833d0cc6182c94286870cce22fc2ca40eb8d0e198c305860f0dce03ac19e91371e9a0d52075c6870cc6183c25786670de61b9c0298123005a089430588bf2336091c127900d01d6042e672852881d7164c1c340c58d0e198c08b8da4803b19dc33c867322920cf40ec851b00390126844807e803b19dc33c867322920cf40ec851f0cee19cc33c9149067a3f9400e81d91b62141a00ec01d0cee19e4339914909b646746b783c50fe5007633b86790ce6452419e8fe503b2007466c84fb1e12146c10482a1233a09b401687e4803b19dc33c867322920cf40248115003a01fc0ec84d10215007608a8049018a19dc33c867322920cf40ec81d501fa03ac00e874a822b19dc33c867322920cf428f81d881ff09b407f40498cee19e43399149067a076428f804881ff311415040f39392460a024c33d0cee19e43399149018a3f9402481d91a32104405e80f3022a2c6a079c6790cee19cc8a4833d0822045464c80ff01e5045626890f681ff11e426884ad022a3262079cb95174a3d5c5fc40c58cee19e43399149067a3f940d38208809322649dd80eb10f900961068aec80473d4c01185af111d008e80280230982467408b86290c8e1f848d080e125d204da011c049018a13040799251004a0ed465280231eaa4a32012c4c101e6031403f84c7085a20c4296853f0cd6190c012899320c206aa062c4c1200a03cc02480c50c86231c13983c9078a05ac6de8f4303e219bc344885710d9012602484ef16d50126260900501e6190c024915f10d90126079804901fe18a432387e10f821ec4335899d1ab609dc946404981fe18a44ce8dd30c8e1f843d8862109821f7c11687b1275201241da852f0f8209dc070883b1306336c1708427044d03fe80280f3025e03fc31486470fce1a8c3f0871b098209cc09f8615258a0bd209fc83116d61304139820502a612bc4e683c30ab2155c78a8245247604fc946415390622dac2608273040a127c250821b251a04fc3ec81d1048a1bfc14f8c40827f19ac4b38a690866449a097c0f3200a130432180ff118e09cc0b58dbd0a5a07c4337868910ad03fe4bc84c7184503ce8fa80f3133a13c447e40f3898247d46b780f301fe131c6158a13078a13dc60540ff92f2280c1e2910681e713048fa8d6f076a467408b866b0c522c1c3f087b10a821814421893e818b2eac4bc40878b0a0ec2037c0c503d61fa2030cdaf049d01761188b78808722b44ad400f89ea18cc284806f083e16e423f812f027e17542ec85db00c20c1c35487f10fee0bf428984c306ae4a5c37787830372204c20f815d09161cac007850508de01740b0843f0086377c72d405d80ba021c67e8fe317ba3f82043cfa517ba3e7a02ec4b71a163f840798152801f107c0d681b102be3da402e8fb51a1605cc00780ff010e0cea0afc15d02be05841728f0f06663a42030c06f083e)) (q (ReplayFast.packedGroup 6 0x2e005807900ee009c018885b028601c2018c07500f201dc27a803102e21bb437587bf252e16a46aa88ae806300c403a8077113e22e42d78084804f019c0134071801600c403a807710a6355442a406780f201dc2d487c70e8e019c018816080cf01e403b85a90f8e1d1c03a8d55026e256a013c03100ea01dc45788b91aaa0d2c3a388cd10164b5a005c00b1166002c0a28066801700c40058071004e01d403b81871aaa0d2c39f875306d62064162881c80e3009c43c889f00ea01dc4448c4d041a21aa013c4fd00e60d0403880270b8e3c6c24e813d1a120544019810b0582077408b818702d622243838890827b06340d38518804f009c09e4161913e1a5c44440859a6e2222039c07500f201dc039809d004f009c042413d80ea01e403b8073916e23642d487c70e8e35544ad402780ea01e4039807708761df494b8027115e355445c408580ea01e403b88b5119216a43e387471aaa2292005c03100ea01e403b868502c20d040c58f5f19aa002c14880851f9613440c2408583161a147af91110d0a062c7af834119aa0a4403a807709ce4f3c7e4807700ea3f1c03a80771d623f341f0882e80171a140c58f5f001621c471584e7222238aa005c07300f2002c1898341031633541468ec7050e3b94137850902ba06b409e8ef50326021475c81cf0a3e34d478085f11e09064e03c807304a6369a09ec6ff225a18fc920400b8682062c66a828d050e1a147af800b00ea01cc09e8e9b031a3a5475181c9039e4b7c74b824d0a3634d49e78ea91d5a0fe4750413d89ce325409e418b8be607b413685f300f201dc5e08d3e82c300c40b041858d0a05dc9ea82031db1058603a807300ee05844448875110a083c38c92971aa9058603980771056207441386970e861c141074031806205840b9c4d1000905163a187bf00ee01e42d488e080cf1a5c44e403180ce051401888d700ea01e426f88e100f22022018c075107a00c441b8ca30f461d1c34b8826806300142608079112200c4446416b9a961a5a0a2c06711a2232c03a80790076256c34b87450f421382033c16100ce256c45388a10c6612043b888ae80cf1a1c0a2806700ea01e403b8697189a1d043a191890f021efc9748813022e16a410288c90dc21dcc2e088dc828b01e403b803b028a2362033c27b1122019c007885082c301e403b889d11c222cc0a2c697028735cc3a1402780f201cc03b843b1a8a16a200cc019004d035619c80d4827f0384974818682474a842e785ff18f9045631a820a82174cac15540ef85e2315a076cf2f0b0103166ec8222816f1f4c03f407b80664024091404da4420e6a01ec1f11b09001607680c5000a00f43438095005641844258c6f016e0134329919b00f60ba484c84fc800b0134062919b000a0cfc07c8687011a164c8a2404da336093c01e807b01de1a1c32f863d09161794095832d009903be062833f0d0e03bc08584af0ab2155c1be865e821703bc06286870c1e185432f8555228903be07681cb007a01541e640ed80f600f4853807e81970fc403f40c580f60314064c49d09f90316115803d095e3fbc27e807b80f602dc002919b181e00f4127868701920de41c48385037635f40628095250a09240808d1d0e4e036c74440c5a33600f405b80c906f206ec1c28d7d018a01ec34383550c1e186424e865f0b92074c1c48595268609742c640c980f600148cd8c0f007a1a1c2948203011a48cc24780c901d23d3495683550c1e197c2ca8fbd1fee3d92064c687007a00148cd8c0f00f648cc12780c9012a09240808d1d0e4e3a2424c84b481931a1c2948203007a123c03d8355093a15b2062c03d0d0e0b3a03dc03d0d0e0744062404d84920aba01ec0e1000a466c9f0803d011a3b7201ec0cb007a013403d8487016a077c03f407b81da00f403d804d233600149f0824f01de35bc25a85e10a0e4ce406440efa33611d406583b51dfe02d4365841d030d03b603d803d23361a1c05b800527c214a41c281d3011a454c3628d6f030a065203dc6872336001401e93e103a21f6419f840d0406023403d8244819700f4648804d800a466c10f8d1d0b8604cc0468245009902363f1874d096e1e1a026c0b70e4e466c6ba85570b861a1c04a8521049e16941c293e30a52013403f80cb027d00f601e808d0bc203b418e8051192103b601e808d0fe6093c0028687233601fc0858211016a253419e80ef01d9042e3b48edd00fe1784002919b260a093c0ef92350193090c080408d896a12c430a8edd078a0ed4002919d007a061c05a88ad0e661cb43da8799011a23e44d093b31335023677f8548807b1a1c19f803d096212d47ed8451228d00f6002833f0d0e023412780c9007a01fc077c4c313423c944d2403d81920b7408b8687000a0cfc046824f01da087c01e80b51dfe18ec7098cd70e661cb40c387b501de249c2c889aa81df1e3417785490c060f9425e403d843e045c12789790c5e00f40a140c9822e1a1c19f808d049e00148cd80ef01da032417887330f6a25349d4894e81df491403f403d816e466c9828f7902ba093c1b38e13007a07a47f48379071206040ba904d10f640ec7658fbf1fee051481640ed8fc644da062c7d90406123c34387d9067e466c0778d91072d023639286151b79001612780e1018a00140468211233a12d41da823922d9) (q (ReplayFast.packedGroup 6 0x29220b0c09b01ba00c40d48a8c824f026c06e803102c2049c0d4cb070fc21ec49d480b304e1049e093893e82c32c1c3f087b10a7e18049d48209051d049e6f98bb681bb0374093809b006205848c68163840a01d20b0c93f028f47d404d412781ba049c04d8bb714ba3cc455f4127813600c400a8041040a051c8c68126828f026c58387df225e1f9c3518629006224fc59a82cd00da35dc819803a824f026c2e28031024e0cfc34481d1048a0bec77b412781362c1c3f386a3006200540938c0d182616bc95b868e824f026c58387e70d46049c0ef8c2e824f026c279847f0046124a06ec09b00620cfc06e868903a20bec61940dd97662d14544809b01ba087457a40dd813600c45838ca9231a1f8408b82050e7e037475b82070efd026e04d8c15024e30d403f83b908fa17ac61c4127813630542dc8bb903c200c404d8c15151e30e40938c1d184e01fc31980a108fa082c5ea8345038e01da093cbb918722a3c5a387f903c217140188341013630543f887d70e624a5c8c48205028e2f542e7816318624b540e881a902c1026e5dc8031013630d400a8afb187207a45a3409b8062026c5dc8afb168e0b7c40f8c38813702cc61c408788fa01fa018c0310b5e2672018c12701c2259c0fd80870062083c312824f09a2026a107c20f133607ec043803111ea13dc26881351305083e093896701c2093c2ad8186810f021c0dccb070fc2190c070820f04a1021e07088f50c52266c04381b9118e0f141198f170dd2045c6de84c10c961f843f388430f821a8c4ce86050b9e15720dcc0bd040a260c27b81b884430d1c28a421b84e6349c3b9421998aa47f4619420995f23d546194127841201c44678b070fc2049c49f85d5186e06545468c33041f08441754127841247d403840878c52049c1028087017908260b981fb9332061c4c6800f11e907b61258edc83d3164454741e195f62a3c5a38bb90b2230e20efcf9700fd07561a583ac83a716dc16582eb0ad21d4c3e691f70bf5073e8fe893e839b12b46c34165869605920e4c5970035071e006868903de3a140038ad102c1070e62b88ad099106fe81189088377093c4b98ebd215d00fe01f81970a39021e2e186d7128620e41e2808681270cfc0e68093230d06e62dc85ca8087010c01d40f381e615f206ac0d511a506de0e386b3128506ae6e9852f03f506a61a2816483434b0c755400d801a3d320cac201160e1f848d0853512860814456864304cd064e2e190c08017002c384418b801648120c2c00b25e105c6005929c82d7184c5898d950171059e1e38ef882c716e431284f308fe48e20b0c5c5001a19220acc7250b29051625d867525f1050e0ac90c48283397432e8e5e827b44dc24541379b462d62093c6470fc246841788d4f0c8e1f848d088ad13d62edc7968ba68247376c546408594d243c45644079837e38e203ac04107922f2c4a140739c4e397c2b88e6c80e300c44d380e10c4a26cc038898b0b6613cc336873500e6134c8ce8117027d01ce4d98031134e01c44c584f30b6603840a0899680e300c44d980e10c4a2d5c2d78071135a01cc5f28d9b2472181c6b1892d08ea050a039c071135a2d5c4d980b310661c8c3cb407193660384038801500ea24b2038c9b30b5e00c44d380e10c4a23fc5f28a971e2219b408b87cd0e6a01fc17891d7040a1b5c4d840319366173c018898b00b223fc27b80e10b6618948c7899680b326cc018898b0b6601cc4b8868900b201c40f7849d00f213ac1fe807f08fa048a03cc0e1125a26cc09c81870e46383c3a187050d8e2462038c03100e101de0e883d3035a0dca02cc9ad136614bc018898b16ae011e02c807e8063002c0398971136603844248031008e24b403b89ad010a01e203bc07312e201dc018833f0d121c94309930a80f3038403989710062011c49689b310660bc40c387230e661cb416f8705252e09e48198334808f1a2400a92371ebd00c6133804711fe01dc4d980e100f224b43918127026e1ccc39687050f7e4a5c0188e0f1362059c36b85ed135904de02381c2824f26cc2da8cad01c101e62e3807312e20cf447f868900f1011e47f807312e21a244d980e11092045c54b89ad030e011c496833d0b8e01e689b8c0106f6267a03bc26701c20b7c03989710d1204dc19e8077227204f408b89b300f226b410291e880ef081407081270f6e1cd403b413d827a099a0a1c3fd076a1b5209ec0e1040a26cc03c89ad0a5e16c4177412780f226b44d982050fba049c4c5413780f2087a093c3b912fd011e0058046810b011c0c34079840a01e409387330e5a4624382929704ce26cc2d7807312e21a240708625026e0cf415485c51802021209bc0e105be26cc0398971125a1c8c13c8e0f26be09f4160834502c6001c47f4127840a01dc0704079840a038462d807312e201e419e85c5024e00342d2412781c201cc4b88689180226cc2d78625010b49343eb407984ce24b438e89b3040a09e4163891880ef22b40c34075830e164448c407384ce24641a580e100e6262c4d7934f0ab608144d886d7135901ce2dc834b05964bd43ab86a31b8201fa038c9971366262c4cf81270441019e33c8451082d00c62da90848017002c01886470c52002a018c03100ce00c449f40678fc21cfc34b88ae8063002c03c807710fe2c1a013c7510e79) (ReplayFast.packedGroup 6 0x5be6eb8f9302163e3a0b5cdbb02463d220b2c11d2085058e70a905d023a415a0b0d019202a04747004111803604449f140a9830e23ec47288e9015223f20aac63d265a317c29a8e79047619c433a8fa10c3d054605a8d2901c2287c3c7414b804612c20a3c17301e504de08e90ee826311ac671407f879e01fa095c3e100fd049e241807e824b0f9c03f412387ca01fa08ec3e900fd042e1f5807e81df0f8c03f40ed87e601fa071c3d700fd037626a841a81ab13548d9401b89d6006a05ec4f9003502ce334801a811f182c0b54083860212ba03ad0010cba404a038c15500fd01b6095807e80bf4594062405b82a2006a020c3ef00fd001e00380708047127400d400d858e0b2c566400781c6065402f801b01c6003403a8205000e190c0e48b070fc2468402192f30c42070c657400d80462c1c3f091a1000e038c05e820500860e340068d4f01dd008e58387df225e324c7d58a20801b010410281c28017098c03f4007804619ac0038b070fce1a8c3f091a10e36038c127820100160b1c798820d0bf610cc13f82f108ea020c0b781931419002e071800b04022c1c3f091a123ea0032011cb070fc218840e780e300162c1c3f091a10c42223c8fe85bb001b0354561400b81c6002c0068041040a171419e91d5000e2c1c3f091a1038647d449f916b0b95002e00380e3160e1fac3ad92f30c42002c8fa80b304ca03745d7400ba3ea2c1c3f091a101c6035449f400781c6093c02d806d00fe001c0ae8509011e03b4011800a81db01041028b070fce1a8c1358f97163a46345c9400b8082081449f918d17362c1c3f5875b0fce1c3431482cb224a4da4350834f1f16095c230825b0015023e0208205160e1f848d081c280db016c7818b070fbe44bc3f386a30c52093c03f808f01da09ac0368d771f2e40cc56240ed81c60104102893f231a2b0a047c07f160e1f9c35182c71e6237044c4405b811e038a005c05b0015017e071849d00be3534076808f023a02f2076c3c50cd2190c9a38f4d01b9017e31480e300820814011805e81cf32fc25940e3837247d44d540bd8c861b6c05e407580ea010436b8cd9036d037632183c500fe06542cb832f1309023e321808e81ab22b4102821b008102ee6ab801a816727044f7920b13ed02be7598f3280ef18542a24059834a3c1c38b405580aa31fa00ad30b0ee636f432e81ae800f1a240e880071e9a07bc03b81c70eca167400a82951c6e174c956868c802b001c7a686131b860054026c005006f19742024015800e00540208058800f05cc19f8007006e0744344832b015e013491b8c730b320182057c00705360fea01bce37080a0a6c96a4007867e07440c681ad000e00dc0b98058800f1a240e8833f108e45840c691b526fa496c970829309f203b47978007061602ea013c02726b1026608582ab013215ac8f340ad83f201fa052cc790a51026e4798497013502861d58e04813723a447988f911f60b7431d82fe8127006411b84890a51023e0ca81c8810b2d4409884a10965017e32180e11a1e099a023c98500fd00de4368643015e099c01b8353129900de057807f17561ffa018c63f0cc1006e0238967010a001400d8031133213cc20f84c1013500c60b980848037260c0428031006e006c002805f1dba101432e82f480bf00dc4cd860100be04dc311808f161d017e01b87330e5a1ed489793a9170e2a2c5db401b8d0e001419f8725002a170c00d83c50c2a19742598c1100be060468a403780fe021401880a1067e1a1c95283270aea092c01b87250126122c8a285530fa5024e19f86870e4a38dc1b98e81014900de4cd8031010a028412583270d0e0cfc01b81ed01260e54092839a8127021405085b70c460014260807f006206d40e881870126260c1dc88d305462a1a049c0850142001426083270d0e00c419f803b01aa2cd201bc21f0c0200dc0508085064e00c43438575012638dc1b980a581ce0292049c08501420c9c03f848b14c2411201bc601010a02841938d1100621a1c2ba833f012635f401b81d109f902860238966813726644c6898308fe052c4ce4047808e0382047caa5127e2c5c1718214811b08440e94047808e24944ce808d04264b640c34047933a00c40238983002a02cc4cd4047811a26742e7852f008d02360478925010a028404d868500623a0430a84d10de6025499985e5011a1a442e78c248143308c6198a8901422eca04dc08f0136249403f8031002a02b460685b906822a1c165830d1b8206d43e691a10e7e05944ad40ad8062005403f92b7130616e4279862516c6263204dc09b015a16bc61940ad8c4a1fc48978c331f72308a04dcc2d0cd6308c61985cf1f7201fc40386a318d5023e4cd80e3041a26bc0c3408581ba026c018815d160e1f9c3f5870d0d461d6c042808f002a01041028629028e2f4c46a8c13151a16e41659369015a0a2497a8f8b04ae066415d85d90015023e06e809b011e2f44619826b1511023e04d8629011e2c1c3f386a30fc21f04091812703562cd2093c08f127d048e04d8629011e021458387e10f821ec4018819d127d023e04d8b070fc2188410c809b0cd6051c0918c32810b0374047816101362c1c3f091a1024e22b45db806d01ba02120b0c09b02c600c2093c09b01ba2c7c49f8aa5059201b206ec09b01ba049c0b08a311eaa)))) (q (q (ReplayFast.packedGroup 6 0xdc20280ff1af901160228073800e024c9544045800e00dc022817321ea165410f80b5209101160038005006e129c20280490ca2024c2ca854b07860f2c30f804509fe0b9a022c007006e001402480930b2a0f143288405094e05cc68981bb000e001401b84050092194425380931a2600bc2ca854b0c3e164c256802926720e1c7c68aad10ce093a01bc007006e001432e80b7000e05cc0148c43000e001401b865d008a024c039809b025a12ca04dc007000a00dc32e840502e601140498687018101ce0038005006e1974202809b012601140b9868700e603062ca848b13a61c9204dc00702e604ba039c007006e024c00280db0cba00a40b98017246a0e448e38456808b001c0148173000a011401b865d188602da022c007000a00dc049865d02e61a1c05b80450b2a122c0689235244901160038005006e197405b8007000a12a401b8093005205cc3438595091600540688072806f001c0b98029006e0cf4020848b008a371c2b18e750c3201ce02880e6808b087c05a804480cf001c0b9848a808b026c70a4037800e05cc01492a505ea1a1c01b917500824a4c1cb813d246900de0208007254a001c01481730d0e12446218cc1045d00a600381730052011401b8d2100830104062910e808301cc72c812b1cbd00de0038005006e011401484c10182019c062812b00820502062d115024639a2033ce5900ce443a060c00702e6338203fcd131b5d01ce0208067823a442201bc03700b7001c0b98738808b001c19f800502e61a1c32e8093080a01140ac848a808b001c002865d006f02dc014c007067e00140148d7d006e001c19f802905ea35f2014c00701fa4a940228155000e0114002833f022a195407e8671095a49dc253817300be019c22884e5031e00a40f3805a805300a40f5910c80cf001c00284a70ce2045432a805f00e603f495285c918de3f4404b874a808b001c0b9815f000e001408a8655094e19c407e92a51a2601cc03380450182156403f40c1800e019c0228005022a1954253867101fa4a94689807300be01fe65b824e80e7001c08a8005095a0cfc1c480ea80cf001c00281150caa129c33880fd254a344c1bb837900ce093c6d7855900a901160038005022a1954253867101fa4a94689833f01f212b40b984c10d0e01cc6348d13026a04ec0ff8e271b92378c17c8e691ca2031407a8b7f08be067c15d8e15024e05c402281e300fe062a039c0f90ce21c942f2807305f239a40608b8a827731a409a8e271b92378c17c8e691ca238b407a8b7f08be067c15d8127030a05c48ef80e308ed04d60a08006822b001c07fc0fd02e6057c02440fd800e024c2c940eb8322019c7ee40b98e4a122c2a980b680d701ac00340a59c7a433c08590cc8137415c09190508103438c98c8cc7026d0166478894d022a26aa02bc007043e0014169815710f604044378025206e3b0409d8e068097038405a8868803b001c26881730d0a016400e93d5045602040528057096a03f4257811700a2012c24a860f0cc63cfc150825901c2061c0758c4f069623b202bc0070d0a13440b98059003a4f541158081014a06340d88193076a07cc1e280b90c1e12ac0b3866301c2015c00392d104be2c1474f809a8173001c1e286f30bc2031400386f30bc213440b9801d27aa1a1411580a5031a07cc07f40a5800e008c00d8dbd0e1612ba040c00700b2134400e822b035202f202cc0070d0a05cc2688059095e02b4011913910c606a202cc00709a205cc34280810b8a04d494283c306fa02cc06e9183035202e42ab8fe500b1020600384d102e61a1404081ab0c2a1bcc1aa85e1014a345c8d641ab800e460c342817309a244dc11b814b03523f9434f8db119bd06a6003868527aa3c2c0c64081800e1a14268860f0c1644dc1aa407d80fa02020d2c01d226d067672290d9024643820c9c1b3031905961a5866d03aa1cd43a387b2813f4f8c00d409382e61ce4002865d016e00142c781730cba013404f8edd043e024c0c981651c11064e1528d6a8127087c049409f800a163c0b9865d094e31bc06289731c863574822824f01c2094c108809f0ade2682064c4ad016d024e05a9044809b013420286150cba12bc32e87e30c26163c31e8787024a1e9438580b923b24b242c64033876a163c31e8edd005a187c1848677068214ac06280330cba12c408b801d0a7a024c15080a5019104fe08590108127045c32e83410cee0ed42c7863d188a024c064410d980e37f40928df88193093c0708b05027e189413a873522b619b2019c63d0cee198c256810d0642064a016c3bf078e3b742e3858f0c7a19ec79486590cae0324258802d0066041c2b5830904c2331c0a4402d805a07fc8b282171db64bba064c5c719aa03220c9c35f049e002451d410d8cee18f433184d10ce6043430c84a71d5606746908192821b19dc31e86630f920d042c2833d09a207642c780af0ce60a0c0d280c50066043412780e10612403414c8aad11ee23b404688f8834b00b43fe8132814b11340524137826e391a0cec19d1c7e047486a419d82560104720416b82d63d1a0ccce05095d06560858e428327435c721812321bd03ee43b888b104a221a047c3bf01f60b9c10b824107ea023a040c081003506361018cde817b008c00d84af017a3f7a041c6b70dd2020a0c0c5d51441) (q (ReplayFast.packedGroup 6 0x186c1828128802b00b40568089002605ec0128081005a03f43d280150b2903166fe813f202d005607e84ab02a2022c02985530a9600541e1867b0c3e1abc1a082db05ce0c0c05d88c311023fec07d402d8112004c05380c5095a443a012c045011200b4012824e805b004c3d2806d025a02b40bd859500a6164c2a5812703061aba012c0f700261e9406d809501fa4ccc0968db1011602b425587fd02a2064418483250142480c080802518ba00b20c8c05301b6186c08383050fd23b9c6778c7682a3155c3494081802603e40488e69223a042c88a4025830a009481c4005800a020202cc00500b100ce0028150800f00cc003402d805a001a03ac075000d03ee00280fa821b0434003404d809a001a00ac015000d02be00280ae801b001400640318062001a0a3c147000d063e00290ea80f301e40034145828a001a0c5c0050f510616002886e8287050c003407b800a01ea04ac095000d060600281f482ff00140f24065800e0014032417b800a27220bcc00510c905de0028cfe82e7001438a4171800a31120b6c00503f905a6322800682cf19940034163800a236a0afc005061d05760028cc682b721740034159800a162a0aac5a1000d0506002878e827b0014694413b800a3f9209bc6f1000d00260028008826b00145554133800a3eba097d183000d04b69ea80068257001497f41299a5a001a093ccd5000d046e9688006823300148c94115a2fe001a07fc005068503f632f800681f3196400340f78d0a001a07ac653000d03ce328800681d7193c00340e78c7e001a06dc63d000d0366002836081a3001416c40cf800a23b2066c00512d10326002896e818300144b640bd8b1e001a05dc00505a502e60028a6a8153001453740a78cba001a04dc663000d025e002891c8127195c00340918cb6001a045c005065102260038f6303ae3d640858dc481070014991407f800a2592039c67908b101c60118199029501a600288ed001e25a2009c01321da065486f403988a20a72009c007019213440398007000a01fc86f84d101923d2c26080830cae1944721803900d206d497f81d902ba022407189a312da01c47eb80f702361b342ef922902b61ac40098f91033627648e084ed0441004e00281d9259a4bfc6af8012811300140ec92cd02ba4bfc7a580391abe263c0388fd701ee046c36685df24521ac40948f910027068c1d080131d5642bc1a081f7242a4112038c15d036a35746af87c902ee22640bc8f911dda033c33d80f50b5a046c3ac86d109e61aec0454069800e001403f90df09a2400c034815d11b6038c8754069800e400c064807f21be13440488069050201c2034c00709a201fc86f900301220324721808901b23d2c01c80830cae357c3e4817f1f2219ec05c80f5032e03ac1bf811b215e439c36885df138a1bdc35881bd058601a2044d00301b23d2c01c80e11dda05a404881890f923e440c380f516d20b7c08d8c470da2177c27986bb0d6202245cc8b97041a36a2048c00511b6038c47d4083826e437a03fd0ef000e001403f84a70c7a134406484c101c2357c2c7824f00e2017c72180af208a094c10890af12d62684622932319fe0fdc066809111f101fe00384d1019201ce0f380ba80e300140f28ce880df001c26080710cba01d460381231ffd019e82f8e150216415a030c007000a02cc7af91491d0a008c05d86f30cc201541948061012e363c1e68daf060a0eaa030c00506820774920405b800e008c2578341023e01f402d86750c9a019c0418557243a0182033c023068202cc02f933500c30014134405b80b602cc08f81211d0a45247af8007004612bc03e80b30b26381470e863d042e4b9c0318663060a01ba02dc005000e0d0405980230d0a13442578e8101e633547af80bd02f605d491985931c0a18f40e59240808b1344003403f800a3f940d38cde806f0d2c7294029824a055a010c1c10389000600084cb0246379200fd0432082048c7044005800e0014022865d05ea001c0028045064e019c010816d006e0cf43439137109604cc32a84a700be341c32e805b04de12b40b983670d7a00a4030829b003d00a60038005008a19740338655005205cc8ba9354803f093c4b98e870232007c01f8fa88043001c0228005006e0c9c32e806700e6055410f925305ea195425386bd0b0e024c010806080e7001c0338037000a011432e8327000e055403f4067800e00dc00280450cba05cc033807305ea057c6834073800e019c19e8005006e011432e8655064e129c34382f5226e344c942805500c2001c0028045064e019c19e86870cba00dc17a9137250a195402a85e5094e344c68384ad00520e2414d8161049e007c08c82af02d2173c0c0406780ce4ce40038005006e129c022865500ce030c32e832704920bd40394093800e05cc6904067800e01141938005006e197432a84a724a60bd4689806700e7018468e91651eed019e0038045064e001432a8037094e1974039806705ea00a405384ad02e6076c1c580930a9e187c05489731f1a1ca2049c007000a011432e807e80e7001c0228327000a00dc32e8655094e0f1410f809308960bd41c580728127001c0028037008a19741e2807f843e02d40b1407380fe093a022c037008a00a404992b1078a07cc02480730b29024e0498006808b001c0228093867a) (ReplayFast.packedGroup 6 0x7c02680f9006219ec05388ab007e02b41158023088e006a018c001003e029c02680f9005e00444558009017a48b410f80bb00e612ac70b8015802a093a017c001003e013407c81a4804b015c127401f828e005e09586be8027061c0bf809706da0322008c4b509620f1c03280391b55003e0278064801b04f4046856909ea033a004c08b0001001600080ad014e0102000c00102d2002400280bd0025002600680090002004418b8187002e02ac47c89a1001e264200bc0e100121ae4456872d225e01a47fe92d702c500460178001049e1014073805f201a05dc0b88504801b0004008800d01b20c6a006c0a5000a00041208017001202f42c2857b004a004435c8405001a02bc7be816d078e376400f806f015604f200bc0090d720004202800501ce00940099007008e04f425380ab00be4122009cdcb0149004600480050022004c6908048802705c435c8001080a039c01280bd0afe348405b8013076a129c014805f027a03840998187021e17bc4ed40118002046418d4009801200042028005007a01440088d21002e014c2bd80310cee0562008c00101ce0164008858c80b300940008405062a012405b84a70611014e00080e71d55005e00080e7002d014601e8009000a10140128051012602f40068f5f0149014600080e70b060c7a01ed0f300020024073803d00220c6c20281a0807b00142bf8048802f004475540098012012400b8004805f01dc0004017804a02f40498405001a3d7c04d400d8176034a004cd2101b1001600480050a7e16540244009804a001429f800101ce06042458d03080a0024256844d094e16540ae805f047a00c47a78e6b0f9e33cc81389be801300042028d21010a03640aa4005800a0a940774005800a179404a80cd00120b2c54980e321c90026383895a800b00144c78993014a0a942ea83c50026340c87290dd02463922002c9a91322038c1278d590002039c0f38023047a017c7209321005d00069f0824f0112002401d80050002051410280cd094a252a000c00d0112000401280170176020c04d81cd2705005e00680130112000406989730682171c04e8098801b022400280db0002122c0ae8d2102f2101400680d31d0640bc149805e801b02f40a291c52631002600280010112093c01282a500261014245815d0012024c05e8f5f01a5002672393192166094c8e29048800b0224002848b00260024124802e800b0224000800d000a00ec52a8a930172175407882b5197202c4519400d811200042028025000a0a94009815d06ca0924681802f002e024c7af817321a60034854401782ba00940c08f94800b00041248405004a005c7af80930009005e0178d91004a130405d81092632403409a85950aae0b1c03c90ad024642aa004c087018a0a9402e8c188003000401280890d72057c1248009095a02a405b806f02ba04cc806931900a2153407986ae801300040048249005e02fc04486b9049e029443380050b2a1dcc1e282331a9a05ac05b801719f208d2004c0010112092400480a5049e001454b85948013009435c84ad00b202dc037815d092211b401e81328003022406d800900d60004012840500d6036c029805f0c32129c0948f99016d014e12780d12019000601284050d7202a4070824f000a00041da84a700be40340ae80130052020409e4001804a038405f86b9016e01bc25980e9027a33e4000805311ed02a601286b9095a1fcc05b806f02ba403409940098012093a02cc5e104850026012840501b6022405280a90012032c05b400981c21ae423a8d910012061c02c8ffd16ca0502069c21f016a05fc81840cb894e1af2054c535017a371a052c48b013725cc0094089808a009607d8089004a02ec9f0824f02de032c054809b096e0292054c025017605fc856400d801a28dc16480a8814b00940c2409b81ae42c204ac5d5051500960448024807b034c0c7402581f604040a98013012a165407b809b0c1e00946de88c4804b03ec05281010b2a155c01e900d1b220092080c115012900f608080891fee041c08580db02ce026c01e913a82170224124410782e205dc2a84101820202260ad80888203092406d809b0cea19dc14b40a5814a067207dc0db013603dc04440d7821638ba069c02f01ae034c2b8931e812b052404a848b014a0f142ca90e30216391a044c095011203ba062c1bf0916004a04ac0c5012a29cc077c739002502560ae80950025031687092c9018a004a065c14d0a42108a062c125023a3912052c0a51c82032c86a40a581de042c71f40959c8a0474870407b8226462a034c34b00d201fa019c07b006603b40928e4a80f7393487d810b220100ce727811d21f900b6016803300f601e2044c0ed024a3902040c2a3030d01ee091814280eb06a42454053811a033a019c0ef019638ca016ce312176042c85f4029821a03b408e8074804b05cc0524015806600a443d40078112004c3d2817b004a020400a808b005a03f4056805309561ff40038579020e3b9c239806280671a040ab810b1c21001e00980890f4a0054045817b004a020401680fd015a12ac70b87fd00a6025407d9251000e04a403d86b8800f00b400980890f4a05ec00a808b004a020404a80ad01f6494425587fd00a60ed407e80c50252186c03d8007006501ee08f87cb00f619e422a40fb8142))) (q (ReplayFast.packedGroup 5 0x4ccc016800d003608ac0be80e500b6049c015859300820092006c023005e2734257807d0166039c1d4844105ce3b0c03840078012039c0978739000b000c004800d0026005400b80050232263c06686330016039c07e803b12b6008c1a587070d060b04401880b23421cfc4e5804326b2081409c88c10036001c4dd40178006004c00a895b005e0464019834b0199004e006801f005e00c40a5400d8012039c006800f825e079a006c00d0026003c01781a719be062c2398033002e011c060401781c6175488d911701da3982006c009002600fc007800b132600340228db1006204dc66f84b1031600cc191822900fe0d2c0818bb0801b000c4ad800d0075004e00a81e6801b189403f8a830696426c57588410682302461484ef0b660592001c50903ce000a003c3a9095a06242248d9c800700a400480230166001c01780170a12039c08c81610006038409980130036027c08887c900f60c9401e85350019004e2848029000e00bc00b8161000604cc0b18005095a1cac06381870026033c771802080270b2c3834003800e00a42848005095a1cac00b8013018e0a0400181888027001c0148009005e008c00284ad01ce002c00d8139049e061c070806102fe009c00940298a121ce2003c509000e0124011802d095d001e004800b01ce03f42848007029e41fc0c3824f00fe0b7c1a58b5d124601240a5811700b6058c7a840078092002400b80350fc6002c07380fd0046052c2578117000e00a4286846f003600e4115802b0cf6016c2d6804a806b1f8c28481e70016039c07e8509004601f40a584af139a00d4031933307520b9c19280410079012628481e6802f142400b40478696061a01cc10502fa4f8a018c011000900b62358ce12266018a00ac00b008a14a2005c047002a00b400584ae805b00c401c8015005a35d433780470956017c33a867700da05742268067055602d2023c0f7002a079c0a5400b802a00e4255800a805b00e407b8015091601b2000c02d0001010670b8000807b1004000403981f20002018c0eb000100be0538000802b0244000401180220f141e18359002a02cc06e9094802b00441e28015030600ac051806c8057000407c938a802b000409d869f007e01b405980f5046d004600788ab0b2a01b2007c00101b6007c05380bd11560044026802f00aa003c050808b060a456400a400f8002007c05e8011005e31bc01580a70962003c7fa402f8002007c05388ab0159004600088ab003e03e4053804d001200bc0088031007205d408f8121015a000402680f90cf602f410f80bb014e494406d844709561ff400d808f22de030c66f40398002) (q (ReplayFast.packedGroup 3 0x4c4ad400b801640bc785818d026100560178001095e00142588011000e037c0068009001602ec6248c4b26c6005408f8c41017600bc25784b1002201d401784af18962734073800b1b7a046c04780c3031a427a00ac0e7046e03fc225867a8003001c0028c8d0001004e4c780cd006e23da000c013000a185401780070016079c2358cdf0352030c0b8801d01fe19ec225817f0001004e0048005005e001c250800b03ce11ac66f81b3265e06a406183230a5a09040f88c910235003600380050dfe00bc00584af09622734677803901ca0414680882301aa19ec2258f0a800f002400280b30046001c017814b095e) (ReplayFast.packedGroup 1 0xe0024073800f000e0014001802f001a000425784b1002200540058019003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37593 : (runProg 6 (evenMask 217) (s37593,get4 s37593 0) p37593).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h56 h63 h64 h68 h76 h84 h87 h90 h93 h99 h100 h106 h107 h110 h111 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37593 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R (R Z7446 u28 28) u99 99),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R Z4997 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1876,(R Z5696 u100 100),Z1876,Z1876⟩,⟨(R u57 Z2941 57),(R (R Z6791 u52 52) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4240 u117 117),Z7601,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R (R Z5144 u84 84) u117 117),Z1103,Z1103⟩,⟨(R u56 Z2047 56),(R Z6028 u68 68),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6893,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4751 u12 12) u76 76) u84 84),Z7787,(R u1 Z402 1)⟩,⟨(R Z1364 u28 28),(R Z5294 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u111 (R Z2450 u107 107) 111) u127 127),(R Z6324 u99 99),(R (R u111 (R Z2450 u107 107) 111) u127 127),(R (R u111 (R Z2450 u107 107) 111) u127 127)⟩,⟨Z3498,Z7022,Z3498,Z3498⟩⟩,⟨⟨Z689,(R (R (R Z4850 u12 12) u76 76) u107 107),Z689,Z689⟩,⟨Z1642,(R Z5476 u107 107),Z1642,Z1642⟩,⟨Z2648,(R Z6652 u99 99),Z2648,Z2648⟩,⟨Z3675,(R Z7220 u99 99),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z3988 u12 12) u76 76) u90 90),Z7496,(R u65 Z25 65)⟩,⟨(R Z913 u84 84),(R Z5047 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1925,(R Z5743 u117 117),Z1925,Z1925⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6811 u68 68) u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z295,(R (R Z4375 u93 93) u100 100),(R (R Z7650 u28 28) u52 52),Z295⟩,⟨Z1123,(R Z5197 u90 90),Z1123,Z1123⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6104,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3333,Z6924,Z3333,Z3333⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z4773 u12 12) u76 76),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1391,(R Z5345 u90 90),Z1391,Z1391⟩,⟨(R u111 Z2490 111),Z6408,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3534,Z7064,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4883 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R (R Z5527 u93 93) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2732,(R (R Z6721 u28 28) u68 68),Z2732,Z2732⟩,⟨Z3739,(R Z7274 u99 99),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4026 u12 12) u76 76),(R Z7523 u28 28),(R u1 Z41 1)⟩,⟨Z958,(R (R Z5075 u84 84) u90 90),Z958,Z958⟩,⟨Z1951,(R Z5874 u68 68),Z1951,Z1951⟩,⟨(R u121 Z3059 121),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4500 u100 100) u117 117),(R Z7713 u99 99),(R u71 Z322 71)⟩,⟨Z1182,(R Z5228 u93 93),Z1182,Z1182⟩,⟨Z2242,Z6180,Z2242,Z2242⟩,⟨Z3382,Z6948,Z3382,Z3382⟩⟩,⟨⟨Z615,(R (R (R Z4797 u12 12) u76 76) u90 90),Z615,Z615⟩,⟨(R u126 Z1546 126),(R (R Z5384 u90 90) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2581 u52 52),Z6476,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3593,(R Z7105 u52 52),Z3593,Z3593⟩⟩,⟨⟨Z782,(R (R Z4917 u84 84) u117 117),Z782,Z782⟩,⟨Z1744,(R (R Z5577 u93 93) u117 117),Z1744,Z1744⟩,⟨(R u62 Z2792 62),(R (R Z6741 u68 68) u99 99),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3803,(R Z7322 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4123 u84 84),(R Z7566 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,(R (R Z5110 u84 84) u93 93),Z1046,Z1046⟩,⟨(R u7 Z1987 7),(R Z5972 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3119 u122 122),(R (R Z6868 u68 68) u99 99),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4715 u117 117),(R (R Z7750 u28 28) u99 99),(R u7 Z343 7)⟩,⟨(R u57 Z1245 57),Z5260,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6256 u28 28),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3441,Z6983,Z3441,Z3441⟩⟩,⟨⟨Z654,(R (R (R Z4824 u12 12) u76 76) u93 93),Z654,Z654⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5431 u100 100),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R Z2611 u122 122),(R Z6568 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3633,Z7163,Z3633,Z3633⟩⟩,⟨⟨Z811,Z4959,Z811,Z811⟩,⟨Z1819,(R Z5658 u100 100),Z1819,Z1819⟩,⟨(R u63 Z2842 63),(R Z6760 u68 68),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3859,(R Z7378 u99 99),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R Z7461 u99 99),(R u1 Z12 1)⟩,⟨Z868,Z5006,Z868,Z868⟩,⟨Z1893,(R Z5718 u107 107),Z1893,Z1893⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z6796 u28 28) u68 68),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z268,(R Z4263 u90 90),(R Z7612 u99 99),Z268⟩,⟨Z1107,(R Z5166 u84 84),Z1107,Z1107⟩,⟨Z2071,Z6040,Z2071,Z2071⟩,⟨(R u126 Z3306 126),Z6897,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z4756 u12 12) u76 76) u84 84) u100 100),(R (R Z7801 u52 52) u99 99),(R u65 Z422 65)⟩,⟨Z1373,(R (R Z5315 u90 90) u100 100),Z1373,Z1373⟩,⟨Z2454,Z6348,Z2454,Z2454⟩,⟨Z3505,Z7037,Z3505,Z3505⟩⟩,⟨⟨(R Z700 u110 110),(R (R (R Z4855 u12 12) u76 76) u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1649,Z5488,Z1649,Z1649⟩,⟨(R Z2663 u99 99),Z6672,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3691,(R Z7241 u99 99),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3998 u12 12) u76 76),(R Z7505 u99 99),(R u65 Z29 65)⟩,⟨Z917,(R Z5060 u84 84),Z917,Z917⟩,⟨Z1931,(R (R Z5798 u107 107) u117 117),Z1931,Z1931⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6818 u68 68),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4390 u93 93),(R Z7688 u28 28),(R u7 Z304 7)⟩,⟨Z1127,(R (R Z5204 u90 90) u117 117),Z1127,Z1127⟩,⟨(R u106 Z2166 106),Z6120,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3341,Z6928,Z3341,Z3341⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4779 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5354 u90 90) u100 100) u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2506 u110 110),Z6420,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3548,Z7073,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4889 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R Z5535 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2743 u61 61),(R Z6726 u68 68),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3760,(R Z7285 u52 52),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4041 u12 12) u76 76),(R (R Z7529 u28 28) u52 52),(R u1 Z45 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5080 u84 84) u90 90),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1957,Z5898,Z1957,Z1957⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6847 u28 28) u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4539 u117 117),(R Z7725 u52 52),(R u71 Z329 71)⟩,⟨(R u56 Z1197 56),Z5239,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2259,(R Z6196 u28 28),Z2259,Z2259⟩,⟨Z3388,Z6954,Z3388,Z3388⟩⟩,⟨⟨Z623,(R (R (R Z4804 u12 12) u76 76) u107 107),Z623,Z623⟩,⟨Z1555,(R Z5397 u90 90),Z1555,Z1555⟩,⟨(R Z2586 u52 52),Z6500,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3609,(R (R Z7130 u28 28) u99 99),Z3609,Z3609⟩⟩,⟨⟨Z788,Z4929,Z788,Z788⟩,⟨Z1757,(R Z5592 u100 100),Z1757,Z1757⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6746 u52 52) u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3823,(R Z7336 u99 99),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4138 u84 84),Z7583,(R Z162 u12 12)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5119 u84 84),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u71 Z2007 71),(R Z5988 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6876 u52 52) u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4736 u12 12) u76 76),(R Z7755 u28 28),(R u71 Z364 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5264 u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2339,Z6272,Z2339,Z2339⟩,⟨Z3447,(R Z6990 u52 52),Z3447,Z3447⟩⟩,⟨⟨Z663,(R (R Z4831 u12 12) u76 76),Z663,Z663⟩,⟨Z1614,Z5438,Z1614,Z1614⟩,⟨Z2626,Z6581,Z2626,Z2626⟩,⟨Z3645,Z7183,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z825 1),(R Z4968 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1825,(R (R Z5673 u100 100) u107 107),Z1825,Z1825⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z6767 u68 68),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3863,Z7407,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3939 u107 107),(R Z7469 u99 99),(R u1 Z16 1)⟩,⟨Z879,(R Z5021 u107 107),Z879,Z879⟩,⟨Z1898,Z5727,Z1898,Z1898⟩,⟨(R u121 Z2957 121),(R Z6801 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z287,(R (R Z4279 u90 90) u107 107),Z7623,Z287⟩,⟨Z1112,(R Z5172 u84 84),Z1112,Z1112⟩,⟨(R (R Z2081 u100 100) u120 120),Z6056,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3320,Z6912,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4761 u12 12) u76 76) u84 84),(R Z7813 u52 52),(R u65 Z430 65)⟩,⟨Z1377,(R Z5320 u90 90),Z1377,Z1377⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6364 u28 28),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3519,Z7049,Z3519,Z3519⟩⟩,⟨⟨(R Z704 u110 110),(R (R (R Z4870 u12 12) u76 76) u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1653,(R (R Z5509 u93 93) u100 100),Z1653,Z1653⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6712 u52 52),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3725,(R Z7252 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4004 u12 12) u76 76) u100 100),(R Z7512 u28 28),(R u65 Z33 65)⟩,⟨Z926,(R Z5065 u84 84),Z926,Z926⟩,⟨Z1937,Z5821,Z1937,Z1937⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6831 u68 68),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4408 u93 93) u117 117),(R Z7693 u28 28),(R u7 Z311 7)⟩,⟨(R u7 Z1137 7),Z5211,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6140,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3355,(R Z6936 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4786 u12 12) u76 76) u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1459,(R (R Z5361 u90 90) u100 100),Z1459,Z1459⟩,⟨(R u57 Z2518 57),Z6436,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3566,Z7078,Z3566,Z3566⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z4896 u12 12) u76 76),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u65 Z1704 65),(R (R (R Z5555 u93 93) u107 107) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2777 62),(R Z6732 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3776,Z7298,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4059 u90 90),(R Z7544 u52 52),(R u65 Z69 65)⟩,⟨Z976,(R (R Z5090 u84 84) u100 100),Z976,Z976⟩,⟨Z1969,(R Z5926 u99 99),Z1969,Z1969⟩,⟨Z3105,(R (R Z6854 u52 52) u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u7 Z335 7),Z4623,(R (R Z7739 u28 28) u52 52),(R u7 Z335 7)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5245,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u106 Z2280 106),Z6212,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3415,(R Z6964 u99 99),Z3415,Z3415⟩⟩,⟨⟨Z632,(R (R (R Z4813 u12 12) u76 76) u93 93),Z632,Z632⟩,⟨Z1564,(R Z5418 u93 93),Z1564,Z1564⟩,⟨Z2596,(R Z6525 u52 52),Z2596,Z2596⟩,⟨Z3614,Z7141,Z3614,Z3614⟩⟩,⟨⟨Z800,(R Z4941 u90 90),Z800,Z800⟩,⟨Z1768,Z5626,Z1768,Z1768⟩,⟨(R u56 Z2828 56),(R Z6751 u68 68),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3829,Z7349,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4176 u84 84) u117 117),(R Z7589 u28 28),Z194⟩,⟨Z1077,(R (R Z5123 u84 84) u117 117),Z1077,Z1077⟩,⟨(R u71 Z2019 71),(R (R Z6001 u68 68) u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3197 126),Z6885,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4740 u12 12) u76 76),(R (R Z7764 u28 28) u52 52),(R Z386 u68 68)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5281 u107 107) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2358 62),Z6292,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3458,(R (R Z6999 u28 28) u52 52),Z3458,Z3458⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4836 u12 12) u76 76),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1633,(R Z5447 u100 100),Z1633,Z1633⟩,⟨Z2632,Z6600,Z2632,Z2632⟩,⟨Z3656,Z7202,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z840 65),(R Z4979 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1833,(R (R Z5678 u100 100) u107 107),Z1833,Z1833⟩,⟨(R u56 Z2888 56),(R (R Z6772 u68 68) u99 99),(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨Z3873,Z7418,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z3979 u12 12) u76 76) u84 84),(R Z7481 u52 52),(R u65 Z20 65)⟩,⟨Z897,Z5031,Z897,Z897⟩,⟨(R Z1921 u117 117),Z5733,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2961 121),(R Z6807 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z291,(R Z4291 u90 90),(R Z7636 u99 99),Z291⟩,⟨Z1116,(R Z5193 u90 90),Z1116,Z1116⟩,⟨(R u57 Z2097 57),Z6072,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3325,Z6920,Z3325,Z3325⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4766 u12 12) u76 76) u84 84),(R (R Z7828 u52 52) u99 99),(R Z461 u12 12)⟩,⟨Z1386,(R (R Z5333 u90 90) u93 93),Z1386,Z1386⟩,⟨(R u111 Z2486 111),Z6380,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3527,Z7060,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4876 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1657,(R Z5516 u93 93),Z1657,Z1657⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z6716 u68 68),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3733,(R Z7265 u99 99),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4016 u12 12) u76 76) u107 107),Z7517,(R u1 Z37 1)⟩,⟨Z940,(R (R Z5069 u84 84) u117 117),Z940,Z940⟩,⟨Z1947,(R Z5833 u117 117),Z1947,Z1947⟩,⟨(R u57 Z3033 57),(R Z6835 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4455 u117 117),(R Z7703 u52 52),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R Z5222 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2204,Z6152,Z2204,Z2204⟩,⟨Z3373,Z6940,Z3373,Z3373⟩⟩,⟨⟨Z599,(R (R (R Z4792 u12 12) u76 76) u90 90),Z599,Z599⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5367 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),Z6460,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3575,(R Z7093 u52 52),Z3575,Z3575⟩⟩,⟨⟨Z773,(R Z4910 u84 84),Z773,Z773⟩,⟨Z1724,(R Z5564 u93 93),Z1724,Z1724⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6737 u68 68),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3786,Z7303,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z88,Z4094,(R Z7555 u52 52),Z88⟩,⟨Z1023,(R (R Z5102 u84 84) u93 93),Z1023,Z1023⟩,⟨(R Z1976 u110 110),(R Z5960 u68 68),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3115,(R (R Z6861 u52 52) u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z339 7),(R Z4659 u117 117),(R Z7744 u28 28),(R u7 Z339 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5253 u100 100),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2313,Z6240,Z2313,Z2313⟩,⟨Z3425,Z6976,Z3425,Z3425⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R Z4818 u12 12) u76 76) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1574,(R Z5423 u93 93),Z1574,Z1574⟩,⟨Z2605,(R (R Z6544 u28 28) u99 99),Z2605,Z2605⟩,⟨Z3618,(R Z7153 u99 99),Z3618,Z3618⟩⟩,⟨⟨(R Z807 u76 76),(R Z4952 u93 93),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1787,(R (R Z5654 u100 100) u107 107),Z1787,Z1787⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z6756 u68 68),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,⟨Z3837,(R Z7358 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4203,(R Z7593 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5140 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u56 Z2036 56),(R Z6012 u68 68),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3208 126),Z6889,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4745 u12 12) u76 76),Z7772,(R u1 Z395 1)⟩,⟨Z1358,(R Z5288 u117 117),Z1358,Z1358⟩,⟨(R u111 Z2429 111),Z6308,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3472,Z7012,Z3472,Z3472⟩⟩,⟨⟨Z681,(R (R (R Z4843 u12 12) u76 76) u100 100),Z681,Z681⟩,⟨Z1638,Z5457,Z1638,Z1638⟩,⟨Z2640,(R Z6632 u99 99),Z2640,Z2640⟩,⟨Z3665,Z7211,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z849 65),(R Z4991 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1843 u52 52),(R Z5685 u100 100),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R Z6786 u68 68) u99 99),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,⟨Z3877,(R Z7437 u99 99),Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R Z7448 u28 28),(R u1 Z5 1)⟩,⟨Z859,(R (R Z4998 u100 100) u117 117),Z859,Z859⟩,⟨Z1879,(R (R Z5698 u100 100) u117 117),Z1879,Z1879⟩,⟨(R u57 Z2945 57),(R Z6793 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z247,(R Z4255 u90 90),(R Z7605 u99 99),Z247⟩,⟨Z1104,(R (R Z5158 u84 84) u107 107),Z1104,Z1104⟩,⟨Z2048,Z6029,Z2048,Z2048⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z6894 u99 99),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R Z7792 u52 52),(R u65 Z415 65)⟩,⟨Z1368,(R Z5299 u117 117),Z1368,Z1368⟩,⟨(R (R u111 Z2451 111) u127 127),Z6328,(R (R u111 Z2451 111) u127 127),(R (R u111 Z2451 111) u127 127)⟩,⟨Z3500,Z7023,Z3500,Z3500⟩⟩,⟨⟨Z690,(R (R Z4851 u12 12) u76 76),Z690,Z690⟩,⟨Z1643,(R (R Z5477 u107 107) u117 117),Z1643,Z1643⟩,⟨(R Z2660 u99 99),Z6653,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3677,Z7222,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3990 u12 12) u76 76),Z7497,(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5057 u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1926,(R Z5790 u107 107),Z1926,Z1926⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6813 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z296,(R (R Z4376 u93 93) u100 100),(R Z7651 u28 28),Z296⟩,⟨Z1124,(R (R Z5199 u90 90) u107 107),Z1124,Z1124⟩,⟨(R u121 Z2126 121),Z6108,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3335,(R Z6925 u99 99),Z3335,Z3335⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4775 u12 12) u76 76) u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1392,(R Z5346 u90 90),Z1392,Z1392⟩,⟨Z2497,(R Z6409 u28 28),Z2497,Z2497⟩,⟨Z3545,(R Z7066 u52 52),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4884 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,(R Z6722 u68 68),Z2735,Z2735⟩,⟨Z3741,(R (R Z7276 u52 52) u99 99),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4030 u12 12) u76 76),(R (R Z7524 u28 28) u99 99),(R u1 Z42 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R (R Z5076 u84 84) u90 90) u100 100),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1953,Z5878,Z1953,Z1953⟩,⟨Z3071,(R (R Z6843 u28 28) u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z324 71),Z4524,(R Z7714 u99 99),(R u71 Z324 71)⟩,⟨Z1187,(R (R Z5231 u93 93) u117 117),Z1187,Z1187⟩,⟨Z2247,Z6184,Z2247,Z2247⟩,⟨Z3384,Z6950,Z3384,Z3384⟩⟩,⟨⟨Z618,(R (R (R Z4799 u12 12) u76 76) u93 93),Z618,Z618⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5390 u90 90),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R Z2582 u52 52),(R Z6488 u52 52),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3594,(R Z7111 u99 99),Z3594,Z3594⟩⟩,⟨⟨(R Z783 u12 12),(R Z4921 u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u106 Z1746 106),(R Z5587 u100 100),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u126 Z2815 126),(R Z6742 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3805,(R Z7325 u99 99),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4125 u84 84) u90 90),(R Z7568 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1047,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1047,Z1047⟩,⟨(R u7 Z1990 7),(R Z5976 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3120 u122 122),(R Z6870 u68 68),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4733 u12 12) u76 76) u84 84),(R (R (R Z7752 u28 28) u52 52) u99 99),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),Z5261,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2332 111),Z6260,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3443,(R Z6985 u99 99),Z3443,Z3443⟩⟩,⟨⟨Z657,(R (R (R Z4826 u12 12) u76 76) u100 100),Z657,Z657⟩,⟨(R (R Z1604 u87 87) u127 127),Z5432,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2612 u122 122),Z6572,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3641,(R Z7165 u52 52),Z3641,Z3641⟩⟩,⟨⟨(R u1 Z814 1),Z4960,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1820,(R (R Z5659 u100 100) u117 117),Z1820,Z1820⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z6762 u52 52) u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3860,Z7383,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3886,Z7463,(R u1 Z13 1)⟩,⟨Z873,Z5007,Z873,Z873⟩,⟨Z1894,(R (R Z5721 u107 107) u117 117),Z1894,Z1894⟩,⟨(R u121 Z2954 121),(R Z6798 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z269,(R Z4264 u90 90),(R Z7613 u99 99),Z269⟩,⟨Z1108,(R Z5167 u84 84),Z1108,Z1108⟩,⟨(R (R Z2077 u100 100) u120 120),Z6044,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3317,(R Z6899 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4757 u12 12) u76 76) u84 84),Z7804,(R u65 Z424 65)⟩,⟨Z1374,(R Z5316 u90 90),Z1374,Z1374⟩,⟨Z2467,Z6352,Z2467,Z2467⟩,⟨Z3506,Z7038,Z3506,Z3506⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4857 u12 12) u76 76),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1650,Z5489,Z1650,Z1650⟩,⟨(R Z2664 u99 99),Z6685,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3696,Z7243,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3999 u12 12) u76 76),Z7506,(R u65 Z30 65)⟩,⟨Z918,(R (R Z5061 u84 84) u100 100),Z918,Z918⟩,⟨Z1933,(R (R Z5803 u107 107) u117 117),Z1933,Z1933⟩,⟨(R u57 Z3020 57),(R Z6824 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4392 u93 93),(R Z7689 u28 28),(R u7 Z305 7)⟩,⟨Z1128,(R Z5208 u93 93),Z1128,Z1128⟩,⟨(R u106 Z2171 106),Z6124,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3351,(R Z6930 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4780 u12 12) u76 76) u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5356 u90 90) u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2507,(R Z6424 u99 99),Z2507,Z2507⟩,⟨Z3550,Z7074,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),(R Z5536 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2744 u61 61),(R Z6727 u68 68),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3762,(R Z7288 u52 52),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4042 u12 12) u76 76),(R Z7530 u28 28),(R u65 Z66 65)⟩,⟨(R Z969 u87 87),(R (R Z5081 u84 84) u90 90),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1962,Z5902,Z1962,Z1962⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z6849 u68 68) u99 99),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4595 u107 107),(R Z7728 u52 52),(R u71 Z331 71)⟩,⟨(R u56 Z1200 56),Z5241,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R Z2264 u12 12) u42 42),Z6200,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3390,Z6955,Z3390,Z3390⟩⟩,⟨⟨Z625,(R (R Z4806 u12 12) u76 76),Z625,Z625⟩,⟨(R u63 Z1557 63),(R Z5398 u90 90),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2589,(R Z6508 u99 99),Z2589,Z2589⟩,⟨Z3610,(R Z7132 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z794,Z4930,Z794,Z794⟩,⟨(R u106 Z1758 106),(R Z5599 u107 107),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2825,(R Z6748 u68 68),Z2825,Z2825⟩,⟨Z3826,Z7337,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4139 u84 84),Z7584,(R Z163 u12 12)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5120 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R (R Z5992 u28 28) u68 68),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u62 Z3191 62),(R (R Z6879 u52 52) u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4737 u12 12) u76 76) u93 93),(R (R Z7757 u28 28) u52 52),(R u71 Z368 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5278 u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2346 u110 110),Z6273,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3451,(R (R Z6994 u28 28) u99 99),Z3451,Z3451⟩⟩,⟨⟨Z665,(R (R Z4832 u12 12) u76 76),Z665,Z665⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5439 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2629,Z6584,Z2629,Z2629⟩,⟨Z3647,Z7184,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z827 1),(R Z4971 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1827,(R (R Z5674 u100 100) u107 107),Z1827,Z1827⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6768 u68 68),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨Z3864,(R Z7409 u52 52),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3967,(R Z7470 u99 99),(R u1 Z17 1)⟩,⟨Z882,(R (R Z5025 u107 107) u117 117),Z882,Z882⟩,⟨Z1902,(R Z5728 u117 117),Z1902,Z1902⟩,⟨(R u121 Z2958 121),(R Z6802 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z288,(R Z4283 u90 90),(R Z7628 u52 52),Z288⟩,⟨Z1113,(R Z5173 u84 84),Z1113,Z1113⟩,⟨(R (R Z2082 u100 100) u120 120),Z6060,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3321,Z6913,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4762 u12 12) u76 76) u84 84),(R Z7823 u99 99),(R u65 Z431 65)⟩,⟨Z1379,(R Z5321 u90 90),Z1379,Z1379⟩,⟨(R (R Z2478 u47 47) u64 64),Z6368,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3521,Z7055,Z3521,Z3521⟩⟩,⟨⟨Z705,(R (R (R Z4871 u12 12) u76 76) u107 107),Z705,Z705⟩,⟨Z1654,(R Z5510 u93 93),Z1654,Z1654⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6713 u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3727,(R Z7253 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4006 u12 12) u76 76),Z7513,(R u65 Z34 65)⟩,⟨Z928,(R Z5066 u84 84),Z928,Z928⟩,⟨Z1939,(R Z5824 u117 117),Z1939,Z1939⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z6832 u68 68) u99 99),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4415 u93 93),(R (R Z7695 u28 28) u52 52),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),Z5215,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6144 u99 99),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3357,Z6937,Z3357,Z3357⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R (R Z4787 u12 12) u76 76) u90 90) u100 100),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1461,(R (R Z5364 u90 90) u107 107),Z1461,Z1461⟩,⟨(R u57 Z2522 57),Z6448,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3568,(R Z7080 u52 52),Z3568,Z3568⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R Z1706 u99 99),(R Z5560 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u62 Z2780 62),(R Z6733 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3778,Z7299,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4067 u93 93),(R Z7547 u99 99),(R u65 Z70 65)⟩,⟨Z982,(R Z5091 u84 84),Z982,Z982⟩,⟨(R Z1971 u110 110),Z5934,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3106,(R (R Z6856 u68 68) u99 99),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z336 7),Z4624,(R Z7740 u28 28),(R u7 Z336 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5247 u100 100),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6213,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3417,Z6967,Z3417,Z3417⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R (R Z4814 u12 12) u76 76) u93 93) u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u63 Z1566 63),(R (R Z5419 u93 93) u100 100),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2598,(R Z6528 u52 52),Z2598,Z2598⟩,⟨Z3615,(R Z7145 u99 99),Z3615,Z3615⟩⟩,⟨⟨Z804,(R Z4944 u90 90),Z804,Z804⟩,⟨Z1770,(R Z5628 u117 117),Z1770,Z1770⟩,⟨(R u56 Z2829 56),(R Z6752 u68 68),(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3830,(R (R Z7355 u28 28) u99 99),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4182 u84 84),(R (R Z7590 u28 28) u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R Z5125 u84 84),Z1079,Z1079⟩,⟨(R u111 (R u71 Z2023 71) 111),(R (R Z6004 u68 68) u99 99),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u126 Z3199 126),Z6886,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z387,(R (R (R Z4742 u12 12) u76 76) u107 107),(R Z7765 u28 28),Z387⟩,⟨Z1341,Z5285,Z1341,Z1341⟩,⟨(R u62 Z2362 62),Z6296,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3469,(R Z7000 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z4838 u12 12) u76 76) u100 100),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1634,(R (R Z5450 u100 100) u117 117),Z1634,Z1634⟩,⟨Z2633,(R Z6604 u99 99),Z2633,Z2633⟩,⟨Z3658,Z7204,Z3658,Z3658⟩⟩,⟨⟨(R u65 Z843 65),(R Z4982 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,(R Z5680 u100 100),Z1836,Z1836⟩,⟨(R u56 Z2894 56),(R Z6775 u68 68),(R u56 Z2894 56),(R u56 Z2894 56)⟩,⟨Z3874,Z7419,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3982 u12 12) u76 76),(R Z7484 u52 52),(R u65 Z21 65)⟩,⟨Z909,(R Z5032 u117 117),Z909,Z909⟩,⟨(R Z1922 u117 117),(R Z5734 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2962 121),(R (R Z6808 u28 28) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z292,(R (R Z4299 u90 90) u117 117),Z7639,Z292⟩,⟨Z1118,(R (R Z5194 u90 90) u93 93),Z1118,Z1118⟩,⟨(R u57 Z2099 57),(R Z6076 u99 99),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3326,Z6921,Z3326,Z3326⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R (R Z4768 u12 12) u76 76) u90 90),(R Z7829 u99 99),(R (R Z462 u12 12) u42 42)⟩,⟨Z1388,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1388,Z1388⟩,⟨(R u111 Z2487 111),Z6384,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3528,(R Z7061 u99 99),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4877 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1658,(R (R Z5517 u93 93) u117 117),Z1658,Z1658⟩,⟨Z2722,(R Z6717 u68 68),Z2722,Z2722⟩,⟨Z3735,Z7267,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4017 u12 12) u76 76),Z7518,(R u1 Z38 1)⟩,⟨Z941,(R Z5071 u84 84),Z941,Z941⟩,⟨Z1948,(R Z5839 u117 117),Z1948,Z1948⟩,⟨(R u57 Z3034 57),(R (R Z6837 u52 52) u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4472 u100 100),(R Z7705 u99 99),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R (R Z5223 u93 93) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2209,Z6168,Z2209,Z2209⟩,⟨Z3375,Z6941,Z3375,Z3375⟩⟩,⟨⟨Z605,(R (R (R Z4793 u12 12) u76 76) u90 90),Z605,Z605⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5368 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),Z6464,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3579,(R Z7097 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z774,(R Z4914 u84 84),Z774,Z774⟩,⟨(R Z1734 u42 42),(R Z5566 u93 93),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z6738 u28 28) u68 68),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3787,(R Z7305 u52 52),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4107 u117 117),Z7557,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1024,(R (R Z5104 u84 84) u93 93),Z1024,Z1024⟩,⟨Z1977,(R Z5961 u68 68),Z1977,Z1977⟩,⟨Z3116,(R (R Z6864 u68 68) u99 99),Z3116,Z3116⟩⟩,⟨⟨(R u7 Z340 7),Z4666,(R (R Z7746 u28 28) u52 52),(R u7 Z340 7)⟩,⟨Z1235,(R (R Z5254 u100 100) u117 117),Z1235,Z1235⟩,⟨(R (R Z2316 u47 47) u61 61),Z6244,(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨Z3427,Z6978,Z3427,Z3427⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4819 u12 12) u76 76) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1585,(R Z5424 u93 93),Z1585,Z1585⟩,⟨(R Z2607 u122 122),(R Z6548 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3619,(R Z7154 u99 99),Z3619,Z3619⟩⟩,⟨⟨Z808,Z4953,Z808,Z808⟩,⟨Z1788,(R Z5655 u100 100),Z1788,Z1788⟩,⟨(R u63 (R u56 Z2834 56) 63),(R (R Z6757 u68 68) u99 99),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,⟨Z3840,Z7366,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4208 u100 100),(R (R Z7595 u28 28) u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1100 u30 30),(R Z5141 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2041,(R Z6016 u68 68),Z2041,Z2041⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6890,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4746 u12 12) u76 76),(R Z7777 u99 99),(R u1 Z396 1)⟩,⟨Z1360,Z5290,Z1360,Z1360⟩,⟨(R u111 Z2431 111),(R Z6312 u28 28),(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3475,(R Z7017 u99 99),Z3475,Z3475⟩⟩,⟨⟨Z683,(R (R (R Z4844 u12 12) u76 76) u100 100),Z683,Z683⟩,⟨Z1639,Z5458,Z1639,Z1639⟩,⟨Z2643,(R Z6633 u99 99),Z2643,Z2643⟩,⟨Z3670,(R Z7213 u52 52),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4993 u100 100) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1844 u52 52),(R Z5687 u100 100),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z6787 u68 68),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩,⟨Z3878,Z7440,Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3883,(R Z7449 u28 28),(R u1 Z6 1)⟩,⟨Z864,(R Z5003 u107 107),Z864,Z864⟩,⟨Z1885,(R (R Z5703 u100 100) u117 117),Z1885,Z1885⟩,⟨(R u57 Z2946 57),(R Z6794 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z264,(R (R Z4259 u90 90) u93 93),Z7607,Z264⟩,⟨Z1105,(R (R Z5160 u84 84) u107 107),Z1105,Z1105⟩,⟨Z2052,Z6032,Z2052,Z2052⟩,⟨(R u126 Z3302 126),Z6895,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R Z7798 u99 99),(R u65 Z418 65)⟩,⟨Z1369,(R Z5303 u117 117),Z1369,Z1369⟩,⟨(R (R u111 (R Z2452 u107 107) 111) u127 127),Z6329,(R (R u111 (R Z2452 u107 107) 111) u127 127),(R (R u111 (R Z2452 u107 107) 111) u127 127)⟩,⟨Z3501,Z7026,Z3501,Z3501⟩⟩,⟨⟨Z692,(R (R Z4852 u12 12) u76 76),Z692,Z692⟩,⟨Z1644,Z5481,Z1644,Z1644⟩,⟨Z2661,Z6656,Z2661,Z2661⟩,⟨Z3689,Z7223,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z3994 u12 12) u76 76) u93 93),(R Z7499 u52 52),(R u65 Z27 65)⟩,⟨(R Z915 u90 90),(R Z5058 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1928,(R (R Z5792 u107 107) u117 117),Z1928,Z1928⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6814 u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z297,(R Z4379 u93 93),Z7663,Z297⟩,⟨Z1125,(R Z5200 u90 90),Z1125,Z1125⟩,⟨(R u121 Z2128 121),Z6112,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3337,Z6926,Z3337,Z3337⟩⟩,⟨⟨Z493,(R (R Z4776 u12 12) u76 76),Z493,Z493⟩,⟨Z1393,(R (R Z5348 u90 90) u117 117),Z1393,Z1393⟩,⟨Z2498,(R Z6412 u28 28),Z2498,Z2498⟩,⟨Z3546,Z7069,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1674 1),(R (R Z5530 u93 93) u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2740 u61 61),(R (R Z6724 u68 68) u99 99),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3756,Z7278,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4031 u12 12) u76 76),(R Z7526 u28 28),(R u1 Z43 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5077 u84 84) u90 90),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1954,Z5890,Z1954,Z1954⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z6844 u28 28) u68 68),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4526,(R (R Z7716 u52 52) u99 99),(R u71 Z326 71)⟩,⟨Z1193,Z5236,Z1193,Z1193⟩,⟨Z2248,Z6188,Z2248,Z2248⟩,⟨Z3385,(R Z6952 u99 99),Z3385,Z3385⟩⟩,⟨⟨Z620,(R (R Z4800 u12 12) u76 76),Z620,Z620⟩,⟨Z1553,(R Z5391 u90 90),Z1553,Z1553⟩,⟨(R Z2584 u52 52),Z6492,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3595,Z7124,Z3595,Z3595⟩⟩,⟨⟨(R Z784 u12 12),(R Z4925 u100 100),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u106 Z1755 106),(R (R Z5589 u100 100) u107 107),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u126 Z2816 126),(R Z6743 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3806,Z7328,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4127 u84 84) u90 90),(R Z7578 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,(R Z5116 u84 84),Z1049,Z1049⟩,⟨(R u7 Z1993 7),(R Z5980 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3121 u122 122),(R (R Z6872 u52 52) u68 68),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4734 u12 12) u76 76),(R (R Z7753 u28 28) u99 99),(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),Z5262,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 Z2334 111),Z6264,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3445,Z6986,Z3445,Z3445⟩⟩,⟨⟨Z659,(R (R (R Z4829 u12 12) u76 76) u107 107),Z659,Z659⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5434 u107 107),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2613,(R Z6576 u99 99),Z2613,Z2613⟩,⟨Z3642,(R Z7168 u52 52),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z817 1),(R Z4962 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,(R Z5661 u100 100),Z1822,Z1822⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6764 u68 68),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3861,(R Z7393 u52 52),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3895 u12 12) u76 76),Z7464,(R u1 Z14 1)⟩,⟨Z875,(R Z5008 u117 117),Z875,Z875⟩,⟨Z1895,Z5725,Z1895,Z1895⟩,⟨(R u121 Z2955 121),(R (R Z6799 u68 68) u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z270,(R (R Z4267 u90 90) u100 100),(R Z7614 u99 99),Z270⟩,⟨Z1109,(R (R Z5168 u84 84) u117 117),Z1109,Z1109⟩,⟨(R Z2078 u100 100),Z6048,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3318,Z6900,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),Z7808,(R u65 Z427 65)⟩,⟨Z1375,(R (R Z5318 u90 90) u107 107),Z1375,Z1375⟩,⟨Z2469,Z6356,Z2469,Z2469⟩,⟨Z3512,(R Z7046 u99 99),Z3512,Z3512⟩⟩,⟨⟨(R Z702 u110 110),(R (R (R Z4868 u12 12) u76 76) u107 107),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1651,(R Z5490 u117 117),Z1651,Z1651⟩,⟨(R Z2665 u99 99),Z6688,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3716,Z7244,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4002 u12 12) u76 76) u100 100),Z7508,(R u65 Z31 65)⟩,⟨Z919,(R Z5062 u84 84),Z919,Z919⟩,⟨Z1935,Z5817,Z1935,Z1935⟩,⟨(R u57 Z3021 57),(R (R Z6827 u52 52) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4405 u93 93) u117 117),(R (R Z7690 u28 28) u99 99),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),Z5209,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u106 Z2177 106),Z6128,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3352,Z6931,Z3352,Z3352⟩⟩,⟨⟨Z519,(R (R Z4782 u12 12) u76 76),Z519,Z519⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5357 u90 90) u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u57 Z2509 57),Z6428,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,(R Z7075 u99 99),Z3563,Z3563⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z4892 u12 12) u76 76),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u65 Z1695 65),(R Z5537 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2772,(R (R Z6729 u52 52) u68 68),Z2772,Z2772⟩,⟨Z3763,Z7294,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4050 u84 84),Z7535,(R u65 Z67 65)⟩,⟨Z971,(R (R Z5088 u84 84) u93 93),Z971,Z971⟩,⟨Z1963,Z5906,Z1963,Z1963⟩,⟨Z3102,(R Z6851 u68 68),Z3102,Z3102⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4607 u107 107) u117 117),(R (R Z7734 u28 28) u99 99),(R (R u71 Z333 71) u87 87)⟩,⟨Z1203,Z5242,Z1203,Z1203⟩,⟨(R (R Z2265 u12 12) u42 42),Z6204,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3412,(R Z6957 u52 52),Z3412,Z3412⟩⟩,⟨⟨Z626,(R (R Z4807 u12 12) u76 76),Z626,Z626⟩,⟨(R u63 Z1560 63),(R Z5401 u90 90),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2590,Z6512,Z2590,Z2590⟩,⟨Z3611,(R Z7133 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z798,(R Z4933 u117 117),Z798,Z798⟩,⟨(R Z1761 u100 100),Z5603,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u56 Z2826 56),(R Z6749 u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3827,Z7338,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z164,(R Z4162 u84 84),(R Z7586 u52 52),Z164⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5121 u84 84),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u71 Z2013 71),(R Z5996 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z6883 u52 52) u68 68),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4738 u12 12) u76 76),(R Z7759 u28 28),(R u71 Z369 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5279 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2351 62),Z6276,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3455,(R Z6996 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z667,(R (R Z4833 u12 12) u76 76),Z667,Z667⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5443 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2630,Z6588,Z2630,Z2630⟩,⟨Z3649,(R Z7195 u99 99),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z828 1),(R Z4973 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1829,(R (R Z5675 u100 100) u107 107),Z1829,Z1829⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z6769 u28 28) u68 68),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z3866,(R Z7413 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3974 u12 12) u76 76),(R (R Z7472 u52 52) u99 99),(R u1 Z18 1)⟩,⟨Z885,Z5029,Z885,Z885⟩,⟨Z1919,Z5730,Z1919,Z1919⟩,⟨(R u121 Z2959 121),(R (R Z6804 u52 52) u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z289,(R Z4287 u90 90),(R Z7632 u52 52),Z289⟩,⟨Z1114,(R (R Z5174 u84 84) u117 117),Z1114,Z1114⟩,⟨Z2083,(R Z6064 u28 28),Z2083,Z2083⟩,⟨Z3322,Z6918,Z3322,Z3322⟩⟩,⟨⟨Z436,(R (R (R Z4763 u12 12) u76 76) u84 84),(R (R Z7825 u52 52) u99 99),Z436⟩,⟨Z1381,(R (R (R Z5331 u90 90) u93 93) u107 107),Z1381,Z1381⟩,⟨(R Z2480 u64 64),Z6372,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3522,(R Z7058 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1655,(R (R Z5512 u93 93) u107 107),Z1655,Z1655⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z6714 u68 68),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3729,(R (R Z7255 u28 28) u52 52),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4014 u12 12) u76 76) u107 107),(R Z7515 u99 99),Z35⟩,⟨Z935,(R Z5067 u84 84),Z935,Z935⟩,⟨Z1940,Z5826,Z1940,Z1940⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6833 u68 68),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4427,(R Z7696 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),Z5216,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6148,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3359,Z6938,Z3359,Z3359⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z4788 u12 12) u76 76) u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5365 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),Z6452,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3570,(R Z7088 u99 99),Z3570,Z3570⟩⟩,⟨⟨Z758,(R (R Z4905 u84 84) u90 90),Z758,Z758⟩,⟨Z1712,(R Z5561 u93 93),Z1712,Z1712⟩,⟨(R u62 Z2781 62),(R Z6734 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3780,(R Z7300 u99 99),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4071,(R Z7548 u99 99),(R u65 Z71 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5095 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1974 u110 110),(R Z5956 u68 68),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3107,(R Z6858 u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z337 7),(R Z4633 u117 117),(R (R Z7741 u28 28) u99 99),(R u7 Z337 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5249 u100 100) u107 107),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2295,Z6232,Z2295,Z2295⟩,⟨Z3422,(R Z6969 u52 52),Z3422,Z3422⟩⟩,⟨⟨Z647,(R (R (R Z4815 u12 12) u76 76) u93 93),Z647,Z647⟩,⟨(R u63 Z1568 63),(R Z5420 u93 93),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2599,Z6532,Z2599,Z2599⟩,⟨Z3616,Z7147,Z3616,Z3616⟩⟩,⟨⟨(R Z805 u76 76),(R Z4945 u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1771,Z5630,Z1771,Z1771⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6753 u68 68),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z3832,(R Z7356 u28 28),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4191 u90 90),(R Z7591 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R (R Z5127 u84 84) u100 100),Z1082,Z1082⟩,⟨Z2030,(R Z6005 u68 68),Z2030,Z2030⟩,⟨(R u126 Z3201 126),Z6887,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4743 u12 12) u76 76),(R (R Z7768 u28 28) u52 52),(R u1 Z389 1)⟩,⟨Z1353,Z5286,Z1353,Z1353⟩,⟨(R u62 Z2364 62),Z6300,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3470,Z7003,Z3470,Z3470⟩⟩,⟨⟨Z679,(R (R (R (R Z4840 u12 12) u76 76) u100 100) u107 107),Z679,Z679⟩,⟨Z1635,(R Z5455 u107 107),Z1635,Z1635⟩,⟨(R Z2634 u52 52),Z6616,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3661,(R Z7208 u99 99),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z845 65),Z4986,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1839 u52 52),(R Z5681 u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R Z6777 u52 52) u68 68),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,⟨Z3875,(R Z7421 u52 52),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3983 u12 12) u76 76),(R Z7491 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5038 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),Z5736,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2963 121),(R Z6809 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z293,(R Z4307 u90 90),(R Z7641 u52 52),Z293⟩,⟨Z1119,(R Z5195 u90 90),Z1119,Z1119⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6084,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3327,(R Z6922 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R (R Z466 u12 12) u42 42),(R (R Z4771 u12 12) u76 76),(R Z7844 u52 52),(R (R Z466 u12 12) u42 42)⟩,⟨Z1389,(R Z5341 u90 90),Z1389,Z1389⟩,⟨(R u111 Z2488 111),Z6400,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3530,Z7062,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4879 u12 12) u76 76) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,(R (R Z5521 u93 93) u100 100),Z1659,Z1659⟩,⟨Z2723,(R Z6718 u68 68),Z2723,Z2723⟩,⟨Z3737,Z7268,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4019 u12 12) u76 76),(R Z7520 u52 52),(R u1 Z39 1)⟩,⟨Z942,(R (R Z5073 u84 84) u90 90),Z942,Z942⟩,⟨Z1949,(R Z5843 u117 117),Z1949,Z1949⟩,⟨(R u121 Z3046 121),(R (R Z6839 u28 28) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4480 u100 100) u107 107),Z7707,(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),(R Z5224 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2210 u47 47),Z6172,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3376,Z6942,Z3376,Z3376⟩⟩,⟨⟨Z606,(R (R (R Z4794 u12 12) u76 76) u90 90),Z606,Z606⟩,⟨(R u126 Z1541 126),(R (R Z5369 u90 90) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2548 121),(R Z6468 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,(R Z7100 u99 99),Z3589,Z3589⟩⟩,⟨⟨(R Z779 u12 12),(R Z4915 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1735,(R (R Z5568 u93 93) u117 117),Z1735,Z1735⟩,⟨(R u62 Z2789 62),(R Z6739 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3789,(R Z7313 u99 99),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4108 u117 117),(R Z7559 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R (R Z5107 u84 84) u93 93),Z1032,Z1032⟩,⟨(R u7 Z1981 7),(R Z5964 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3117,(R (R Z6865 u68 68) u99 99),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z341 7),(R Z4679 u117 117),(R Z7747 u28 28),(R u7 Z341 7)⟩,⟨(R u57 Z1239 57),(R Z5256 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2318 u47 47) u61 61),Z6248,(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨Z3428,(R Z6980 u52 52),Z3428,Z3428⟩⟩,⟨⟨Z652,(R (R (R Z4820 u12 12) u76 76) u93 93),Z652,Z652⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5426 u93 93),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R Z2608 u122 122),(R Z6549 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3620,(R (R Z7156 u52 52) u99 99),Z3620,Z3620⟩⟩,⟨⟨(R Z809 u76 76),Z4955,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1789,(R Z5656 u100 100),Z1789,Z1789⟩,⟨(R u63 Z2836 63),(R Z6758 u68 68),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3854,(R Z7370 u99 99),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4218 u107 107),(R Z7596 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1101 u30 30),(R Z5142 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u56 Z2042 56),(R (R Z6021 u52 52) u68 68),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u63 Z3229 63),(R Z6891 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4747 u12 12) u76 76) u117 117),(R Z7778 u99 99),(R u1 Z398 1)⟩,⟨Z1361,Z5292,Z1361,Z1361⟩,⟨(R (R u111 (R Z2448 u107 107) 111) u127 127),Z6316,(R (R u111 (R Z2448 u107 107) 111) u127 127),(R (R u111 (R Z2448 u107 107) 111) u127 127)⟩,⟨Z3488,(R Z7018 u99 99),Z3488,Z3488⟩⟩,⟨⟨Z684,(R (R (R (R Z4845 u12 12) u76 76) u100 100) u117 117),Z684,Z684⟩,⟨Z1640,(R Z5460 u117 117),Z1640,Z1640⟩,⟨Z2644,(R Z6636 u99 99),Z2644,Z2644⟩,⟨Z3671,Z7216,Z3671,Z3671⟩⟩,⟨⟨(R u65 Z853 65),(R Z4994 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,(R Z5688 u100 100),Z1871,Z1871⟩,⟨(R u57 Z2935 57),(R Z6788 u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3879,(R Z7444 u28 28),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3884,(R (R Z7451 u28 28) u52 52),(R u1 Z7 1)⟩,⟨Z866,Z5005,Z866,Z866⟩,⟨Z1888,(R Z5717 u107 107),Z1888,Z1888⟩,⟨(R u57 Z2947 57),(R Z6795 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z267,(R (R Z4260 u90 90) u93 93),Z7608,Z267⟩,⟨Z1106,(R Z5165 u84 84),Z1106,Z1106⟩,⟨Z2058,Z6036,Z2058,Z2058⟩,⟨(R u126 Z3303 126),Z6896,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4755 u12 12) u76 76) u84 84),(R Z7799 u99 99),(R u65 Z421 65)⟩,⟨Z1372,(R Z5308 u117 117),Z1372,Z1372⟩,⟨(R (R u111 (R Z2453 u107 107) 111) u127 127),Z6332,(R (R u111 (R Z2453 u107 107) 111) u127 127),(R (R u111 (R Z2453 u107 107) 111) u127 127)⟩,⟨Z3503,Z7027,Z3503,Z3503⟩⟩,⟨⟨Z695,(R (R Z4853 u12 12) u76 76),Z695,Z695⟩,⟨Z1646,(R Z5484 u117 117),Z1646,Z1646⟩,⟨(R Z2662 u99 99),Z6660,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3690,(R Z7231 u99 99),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z3995 u12 12) u76 76) u93 93),Z7503,(R u65 Z28 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5059 u84 84) u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1929,(R Z5794 u107 107),Z1929,Z1929⟩,⟨Z3018,(R (R Z6816 u52 52) u68 68),Z3018,Z3018⟩⟩,⟨⟨Z298,(R (R Z4387 u93 93) u107 107),(R Z7668 u99 99),Z298⟩,⟨Z1126,(R Z5201 u90 90),Z1126,Z1126⟩,⟨(R u106 Z2164 106),Z6116,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3339,Z6927,Z3339,Z3339⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4778 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1427,(R (R Z5352 u90 90) u100 100),Z1427,Z1427⟩,⟨Z2500,Z6416,Z2500,Z2500⟩,⟨Z3547,(R Z7072 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z4887 u12 12) u76 76),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u1 Z1675 1),(R Z5534 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2741 u61 61),(R Z6725 u68 68),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3759,Z7283,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4035 u12 12) u76 76) u117 117),(R Z7527 u28 28),(R u1 Z44 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1956,Z5894,Z1956,Z1956⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z6846 u28 28) u52 52) u68 68),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4528,Z7723,(R u71 Z327 71)⟩,⟨(R u56 Z1195 56),(R Z5238 u107 107),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2250,Z6192,Z2250,Z2250⟩,⟨Z3386,Z6953,Z3386,Z3386⟩⟩,⟨⟨Z621,(R (R (R Z4801 u12 12) u76 76) u100 100),Z621,Z621⟩,⟨Z1554,(R Z5395 u90 90),Z1554,Z1554⟩,⟨Z2585,(R Z6496 u28 28),Z2585,Z2585⟩,⟨Z3596,(R Z7129 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z787,Z4926,Z787,Z787⟩,⟨(R u106 Z1756 106),(R Z5590 u100 100),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u126 Z2818 126),(R Z6744 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3809,Z7335,Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z160,(R Z4131 u84 84),(R Z7581 u99 99),Z160⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z5118 u84 84) u107 107),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u7 Z1996 7),(R Z5984 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3123 u122 122),(R Z6874 u68 68),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4735 u12 12) u76 76) u90 90),(R Z7754 u28 28),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),Z5263,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u111 Z2336 111),(R Z6268 u99 99),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3446,Z6988,Z3446,Z3446⟩⟩,⟨⟨Z661,(R (R Z4830 u12 12) u76 76),Z661,Z661⟩,⟨Z1606,Z5435,Z1606,Z1606⟩,⟨Z2625,Z6580,Z2625,Z2625⟩,⟨Z3644,(R Z7181 u99 99),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z823 1),(R Z4966 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1823,(R (R Z5672 u100 100) u107 107),Z1823,Z1823⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z6765 u68 68),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨Z3862,(R Z7404 u99 99),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3923,(R Z7466 u52 52),(R u1 Z15 1)⟩,⟨Z877,Z5010,Z877,Z877⟩,⟨Z1897,Z5726,Z1897,Z1897⟩,⟨(R u121 Z2956 121),(R Z6800 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z271,(R Z4271 u90 90),(R (R Z7616 u52 52) u99 99),Z271⟩,⟨Z1110,(R Z5170 u84 84),Z1110,Z1110⟩,⟨(R (R Z2079 u100 100) u120 120),Z6052,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3319,(R Z6910 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4760 u12 12) u76 76) u84 84),(R Z7810 u52 52),(R u65 Z428 65)⟩,⟨Z1376,(R Z5319 u90 90),Z1376,Z1376⟩,⟨Z2472,Z6360,Z2472,Z2472⟩,⟨Z3517,Z7048,Z3517,Z3517⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z4869 u12 12) u76 76) u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1652,(R Z5495 u117 117),Z1652,Z1652⟩,⟨Z2694,Z6700,Z2694,Z2694⟩,⟨Z3722,(R (R Z7250 u28 28) u99 99),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4003 u12 12) u76 76) u100 100),(R Z7510 u52 52),(R u65 Z32 65)⟩,⟨Z922,(R (R Z5064 u84 84) u107 107),Z922,Z922⟩,⟨Z1936,(R Z5819 u117 117),Z1936,Z1936⟩,⟨(R u57 Z3022 57),(R (R Z6829 u28 28) u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4407 u93 93) u117 117),(R Z7692 u28 28),(R u7 Z308 7)⟩,⟨(R u7 Z1135 7),(R Z5210 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6136,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3353,Z6933,Z3353,Z3353⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5358 u90 90) u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2512 57),Z6432,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,Z7077,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),(R (R Z5538 u93 93) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6731 u68 68),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3775,(R Z7297 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4052 u84 84),(R Z7537 u52 52),(R u65 Z68 65)⟩,⟨Z973,(R Z5089 u84 84),Z973,Z973⟩,⟨Z1966,Z5910,Z1966,Z1966⟩,⟨Z3104,(R Z6852 u68 68),Z3104,Z3104⟩⟩,⟨⟨Z334,(R Z4614 u107 107),(R Z7737 u28 28),Z334⟩,⟨Z1222,(R Z5243 u117 117),Z1222,Z1222⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z6208 u99 99),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3413,(R Z6961 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z629,(R (R (R Z4809 u12 12) u76 76) u117 117),Z629,Z629⟩,⟨(R u63 Z1562 63),(R (R Z5413 u90 90) u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2592,Z6516,Z2592,Z2592⟩,⟨Z3613,(R (R Z7135 u28 28) u52 52),Z3613,Z3613⟩⟩,⟨⟨Z799,(R (R Z4940 u90 90) u100 100),Z799,Z799⟩,⟨Z1767,(R Z5604 u117 117),Z1767,Z1767⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6750 u68 68),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3828,(R Z7346 u99 99),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4171 u84 84),(R Z7588 u28 28),(R Z166 u12 12)⟩,⟨Z1076,(R Z5122 u84 84),Z1076,Z1076⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z6000 u68 68),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u126 Z3195 126),Z6884,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4739 u12 12) u76 76) u100 100),(R (R Z7761 u28 28) u52 52),(R u71 Z370 71)⟩,⟨(R Z1312 u28 28),(R Z5280 u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2356 62),(R Z6288 u52 52),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3456,(R Z6997 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z670,(R (R (R Z4834 u12 12) u76 76) u117 117),Z670,Z670⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5445 u100 100) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2631,(R Z6596 u52 52),Z2631,Z2631⟩,⟨Z3651,Z7197,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4975 u93 93) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1831,(R (R (R Z5676 u100 100) u107 107) u117 117),Z1831,Z1831⟩,⟨(R u56 Z2881 56),(R Z6770 u68 68),(R u56 Z2881 56),(R u56 Z2881 56)⟩,⟨Z3868,(R Z7416 u99 99),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z3978 u12 12) u76 76) u84 84),Z7479,(R u65 Z19 65)⟩,⟨Z887,Z5030,Z887,Z887⟩,⟨(R Z1920 u117 117),Z5732,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2960 121),(R Z6806 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z290,(R Z4288 u90 90),Z7634,Z290⟩,⟨Z1115,(R (R Z5183 u84 84) u117 117),Z1115,Z1115⟩,⟨(R u57 Z2095 57),Z6068,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3323,Z6919,Z3323,Z3323⟩⟩,⟨⟨Z440,(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R Z7826 u99 99),Z440⟩,⟨Z1384,(R (R Z5332 u90 90) u93 93),Z1384,Z1384⟩,⟨(R u111 Z2485 111),(R Z6376 u99 99),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3524,Z7059,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1656,(R Z5513 u93 93),Z1656,Z1656⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6715 u68 68),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3732,(R Z7258 u99 99),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4015 u12 12) u76 76) u107 107),Z7516,(R u1 Z36 1)⟩,⟨Z938,(R Z5068 u84 84),Z938,Z938⟩,⟨Z1945,(R Z5828 u117 117),Z1945,Z1945⟩,⟨(R u57 Z3032 57),(R Z6834 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4443,(R Z7698 u99 99),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R Z5218 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2198,Z6149,Z2198,Z2198⟩,⟨Z3372,(R Z6939 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5366 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),(R Z6456 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3572,Z7090,Z3572,Z3572⟩⟩,⟨⟨Z762,(R Z4906 u84 84),Z762,Z762⟩,⟨Z1718,(R (R Z5562 u93 93) u117 117),Z1718,Z1718⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6735 u68 68),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3783,Z7302,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4076 u100 100),(R (R Z7550 u52 52) u99 99),(R Z87 u68 68)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5098 u84 84) u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1975 u110 110),(R Z5957 u68 68),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3114,(R Z6859 u68 68),Z3114,Z3114⟩⟩,⟨⟨(R u7 Z338 7),Z4643,(R Z7743 u28 28),(R u7 Z338 7)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5252 u100 100),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2304,Z6236,Z2304,Z2304⟩,⟨Z3424,Z6973,Z3424,Z3424⟩⟩,⟨⟨(R Z649 u93 93),(R (R (R (R Z4817 u12 12) u76 76) u93 93) u107 107),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u63 Z1569 63),(R (R Z5422 u93 93) u107 107),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2602,(R Z6536 u28 28),Z2602,Z2602⟩,⟨Z3617,(R Z7152 u99 99),Z3617,Z3617⟩⟩,⟨⟨(R Z806 u76 76),(R Z4946 u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1773,(R Z5639 u117 117),Z1773,Z1773⟩,⟨(R u56 Z2832 56),(R (R Z6754 u28 28) u68 68),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3833,(R Z7357 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4192 u90 90),(R Z7592 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1088,Z1088⟩,⟨Z2031,(R Z6008 u68 68),Z2031,Z2031⟩,⟨(R u126 Z3203 126),Z6888,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4744 u12 12) u76 76),(R Z7769 u99 99),(R u1 Z392 1)⟩,⟨Z1355,Z5287,Z1355,Z1355⟩,⟨(R u62 Z2368 62),Z6304,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3471,(R Z7009 u99 99),Z3471,Z3471⟩⟩,⟨⟨Z680,(R (R (R Z4842 u12 12) u76 76) u100 100),Z680,Z680⟩,⟨Z1637,Z5456,Z1637,Z1637⟩,⟨(R Z2635 u52 52),Z6628,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3663,Z7210,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z847 65),(R Z4987 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1842 u52 52),(R (R Z5683 u100 100) u117 117),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R Z6783 u28 28) u68 68),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,⟨Z3876,(R Z7434 u28 28),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3986 u12 12) u76 76) u90 90),(R Z7494 u99 99),(R u65 Z23 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5040,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1924,(R Z5739 u117 117),Z1924,Z1924⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6810 u68 68),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z294,(R Z4371 u93 93),(R Z7647 u28 28),Z294⟩,⟨Z1121,(R (R Z5196 u90 90) u100 100),Z1121,Z1121⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6100,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3328,Z6923,Z3328,Z3328⟩⟩,⟨⟨(R u106 Z473 106),(R (R (R Z4772 u12 12) u76 76) u100 100),(R Z7851 u52 52),(R u106 Z473 106)⟩,⟨Z1390,(R Z5344 u90 90),Z1390,Z1390⟩,⟨(R u111 Z2489 111),Z6404,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3531,Z7063,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4881 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R (R (R Z5523 u93 93) u100 100) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2731,(R Z6720 u68 68),Z2731,Z2731⟩,⟨Z3738,(R Z7273 u99 99),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4022 u12 12) u76 76),(R Z7522 u28 28),(R u1 Z40 1)⟩,⟨Z943,(R (R (R Z5074 u84 84) u90 90) u93 93),Z943,Z943⟩,⟨Z1950,(R Z5858 u117 117),Z1950,Z1950⟩,⟨(R u121 Z3048 121),(R (R Z6840 u28 28) u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4484 u100 100),Z7708,(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),(R Z5227 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2212 u47 47),Z6176,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3378,(R Z6944 u52 52),Z3378,Z3378⟩⟩,⟨⟨Z609,(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),Z609,Z609⟩,⟨(R u126 Z1542 126),(R (R Z5383 u90 90) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2560,Z6472,Z2560,Z2560⟩,⟨Z3591,Z7102,Z3591,Z3591⟩⟩,⟨⟨(R Z780 u12 12),(R Z4916 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u106 Z1743 106),(R (R Z5573 u93 93) u117 117),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u62 Z2790 62),(R Z6740 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3801,Z7316,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4122 u84 84),(R Z7562 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,(R (R Z5108 u84 84) u93 93),Z1044,Z1044⟩,⟨(R u7 Z1984 7),(R Z5968 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3118 u122 122),(R (R (R Z6867 u52 52) u68 68) u99 99),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z342 7),Z4686,(R (R Z7749 u28 28) u99 99),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),(R Z5259 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2319 u47 47) u61 61),Z6252,(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨Z3430,(R Z6982 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z653,(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),Z653,Z653⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5427 u93 93) u117 117),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R Z2610 u122 122),(R Z6552 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3632,Z7159,Z3632,Z3632⟩⟩,⟨⟨(R Z810 u76 76),Z4958,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1791,(R Z5657 u100 100),Z1791,Z1791⟩,⟨(R u63 Z2839 63),(R Z6759 u68 68),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3858,(R Z7377 u99 99),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4226,(R Z7598 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1102 u30 30),(R Z5143 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u56 Z2044 56),(R (R Z6024 u52 52) u68 68),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z6892,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4749 u12 12) u76 76),(R (R Z7780 u52 52) u99 99),(R u1 Z401 1)⟩,⟨(R Z1363 u28 28),Z5293,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u111 (R Z2449 u107 107) 111),Z6320,(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,⟨Z3489,(R (R Z7020 u52 52) u99 99),Z3489,Z3489⟩⟩,⟨⟨Z686,(R (R (R Z4847 u12 12) u76 76) u100 100),Z686,Z686⟩,⟨Z1641,(R Z5474 u107 107),Z1641,Z1641⟩,⟨Z2646,(R Z6640 u99 99),Z2646,Z2646⟩,⟨Z3672,(R Z7217 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z854 65),(R Z4995 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1873,(R (R Z5689 u100 100) u117 117),Z1873,Z1873⟩,⟨(R u57 Z2939 57),(R Z6789 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3880,(R Z7445 u28 28),Z3880,Z3880⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37593 ok37593)
