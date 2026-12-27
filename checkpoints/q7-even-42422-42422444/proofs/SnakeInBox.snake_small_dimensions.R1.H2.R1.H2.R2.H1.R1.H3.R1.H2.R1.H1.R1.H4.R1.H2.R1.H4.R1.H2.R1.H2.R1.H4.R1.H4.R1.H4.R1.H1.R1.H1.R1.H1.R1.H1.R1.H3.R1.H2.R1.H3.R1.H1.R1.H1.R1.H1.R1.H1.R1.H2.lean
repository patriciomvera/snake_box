import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s30361 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109958276907019) (lf 57349) (lf 57349)) (node (lf 90068884478223274941366282) (lf 8265006136212335362102) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107603027) (lf 138000118136864) (lf 6107603027) (lf 6107603027)) (node (lf 2056379) (lf 81370840432660) (lf 2056379) (lf 2056379))) (node (node (lf 3020136461) (lf 819740901202378780) (lf 3020136461) (lf 3020136461)) (node (lf 105015777091763) (lf 136352327729216) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967087323) (lf 138000118644778) (lf 14967087323) (lf 14967087323)) (node (lf 3309863) (lf 107764488896580) (lf 3309863) (lf 3309863))) (node (node (lf 10537312389) (lf 100062672109608) (lf 10537312389) (lf 10537312389)) (node (lf 106115624304824) (lf 868438) (lf 106115624304824) (lf 106115624304824)) (node (lf 1099008066820260036) (lf 7305541231908302716936) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3539285) (lf 107764488405060) (lf 3539285) (lf 3539285))) (node (node (lf 6375858207) (lf 8412724198492798189612) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874309) (lf 1103464381473275916) (lf 57729796874309) (lf 57729796874309)) (node (lf 1949932) (lf 999873891047030792) (lf 1949932) (lf 1949932)) (lf 1008892084880637963))) (node (node (node (lf 1204359) (lf 1106006) (lf 1204359) (lf 1204359)) (node (lf 103915728511141) (lf 119858981978166) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311307530437) (lf 134701315817510) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260675) (lf 8191327228716233981974) (lf 3260675) (lf 3260675))) (node (node (lf 647215) (lf 116558702215196) (lf 647215) (lf 647215)) (node (lf 9076653869361651925142) (lf 123158724870216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034767) (lf 16443179088) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244337) (lf 828759099599880230) (lf 3244337) (lf 3244337))) (node (node (lf 10134659209) (lf 1026937269984591912) (lf 10134659209) (lf 10134659209)) (node (lf 1613893) (lf 1035951066711900256) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 891787497707929608) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490145) (lf 891817185193279550) (lf 3490145) (lf 3490145))) (node (node (lf 2886000675) (lf 1116992771199516724) (lf 2886000675) (lf 2886000675)) (node (lf 110514207752328) (lf 1103500665357533196) (lf 110514207752328) (lf 110514207752328)) (node (lf 2023669) (lf 8781316788803793485836) (lf 2023669) (lf 2023669)) (lf 94561490010123))) (node (node (node (lf 13221568645) (lf 15436144742) (lf 13221568645) (lf 13221568645)) (node (lf 7449600047) (lf 109963645616186) (lf 7449600047) (lf 7449600047)) (node (lf 65427317907479) (lf 138003206144088) (lf 65427317907479) (lf 65427317907479)) (node (lf 3195149) (lf 101166881308704) (lf 3195149) (lf 3195149))) (node (node (lf 3288604689) (lf 9150611967044938924060) (lf 3288604689) (lf 3288604689)) (node (lf 12953559227) (lf 119860995244116) (lf 12953559227) (lf 12953559227)) (node (lf 53332287299617) (lf 134703328395332) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522875) (lf 891803992664358950) (lf 3522875) (lf 3522875))) (node (node (lf 10671595667) (lf 15435874344) (lf 10671595667) (lf 10671595667)) (node (lf 1026937276495052932) (lf 1130480481410842632) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500754985) (lf 8191102041038283653128) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457387) (lf 972885278631592004) (lf 3457387) (lf 3457387))) (node (node (lf 125355399856260) (lf 116554004594740) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436432397) (lf 1130512368053829652) (lf 5436432397) (lf 5436432397)) (node (lf 958565) (lf 855785093665898508) (lf 958565) (lf 958565)) (lf 5771788299))) (node (node (node (lf 1630343) (lf 10469310492) (lf 1630343) (lf 1630343)) (node (lf 12550856883) (lf 8486457142587358347328) (lf 12550856883) (lf 12550856883)) (node (lf 123709622493385) (lf 137999850012710) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227927) (lf 118754235842592) (lf 3227927) (lf 3227927))) (node (node (lf 14161191059) (lf 100059182432296) (lf 14161191059) (lf 14161191059)) (node (lf 105015911309471) (lf 1035947767908483158) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504023779) (lf 1130534361910591562) (lf 15504023779) (lf 15504023779)) (node (lf 3457353) (lf 999900284157935664) (lf 3457353) (lf 3457353))) (node (node (lf 18143888187405) (lf 9150449846254446313516) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486430125394151096454) (lf 1103489669972656136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893035) (lf 855758702970912776) (lf 893035) (lf 893035)) (node (lf 3449251) (lf 118754235842640) (lf 3449251) (lf 3449251))) (node (node (lf 126455045701766) (lf 14630469684) (lf 126455045701766) (lf 126455045701766)) (node (lf 7449731147) (lf 1130507970141470742) (lf 7449731147) (lf 7449731147)) (node (lf 136356019617974) (lf 90169886441492) (lf 136356019617974) (lf 136356019617974)) (lf 1008906378532012043)))) (node (node (node (node (lf 548869) (lf 116554004594699) (lf 548869) (lf 548869)) (node (lf 102266125508770) (lf 8412616117599299239990) (lf 102266125508770) (lf 102266125508770)) (node (lf 14295916739) (lf 138001460477984) (lf 14295916739) (lf 14295916739)) (node (lf 2056413) (lf 82470351667222) (lf 2056413) (lf 2056413))) (node (node (lf 774704907479523460) (lf 9150422815860589019164) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 105015777091735) (lf 954873079279550536) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967070923) (lf 1130514568956166192) (lf 14967070923) (lf 14967070923)) (node (lf 3522857) (lf 12349374568) (lf 3522857) (lf 3522857))) (node (node (lf 954848892909928580) (lf 105558888153128) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4765294659) (lf 123159932829786) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820014244) (lf 7231790284410349322248) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3227993) (lf 999907981276201030) (lf 3227993) (lf 3227993))) (node (node (lf 12819095703) (lf 123156845821996) (lf 12819095703) (lf 12819095703)) (node (lf 57729259970569) (lf 137998104789004) (lf 57729259970569) (lf 57729259970569)) (node (lf 1933488) (lf 6124985642184786214924) (lf 1933488) (lf 1933488)) (lf 94560953106443))) (node (node (node (lf 1597587) (lf 14630838362) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486540) (lf 9150593966940080570422) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510330671253) (lf 138000521789488) (lf 121510330671253) (lf 121510330671253)) (node (lf 3416479) (lf 12349374496) (lf 3416479) (lf 3416479))) (node (node (lf 1695889) (lf 85769021210652) (lf 1695889) (lf 1695889)) (node (lf 12953526455) (lf 126457259802696) (lf 12953526455) (lf 12953526455)) (node (lf 123710025195727) (lf 138003608961118) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424565) (lf 891813892429758502) (lf 3424565) (lf 3424565))) (node (node (lf 14563860617) (lf 14227767336) (lf 14563860617) (lf 14563860617)) (node (lf 6778691653) (lf 15033253984) (lf 6778691653) (lf 6778691653)) (node (lf 135805726941351) (lf 747687707224096776) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424613) (lf 972881979022901310) (lf 3424613) (lf 3424613))) (node (node (lf 15235063971) (lf 900825483422728244) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 1103464382010146836) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 765702106002046988) (lf 2056439) (lf 2056439)) (lf 954857684640038923))) (node (node (node (lf 11074183301) (lf 1106026) (lf 11074183301) (lf 11074183301)) (node (lf 91880723694654925561987088) (lf 102261695627322) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1777753) (lf 11006861416) (lf 1777753) (lf 1777753)) (node (lf 3326221) (lf 108863999754272) (lf 3326221) (lf 3326221))) (node (node (lf 11879456909) (lf 10469851164) (lf 11879456909) (lf 11879456909)) (node (lf 12953559197) (lf 9150593983432754987092) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401054597152) (lf 134703462613062) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3350935) (lf 999890383721447462) (lf 3350935) (lf 3350935))) (node (node (lf 14698127507) (lf 1008900880973856812) (lf 14698127507) (lf 14698127507)) (node (lf 47834058006599) (lf 1130485978969063432) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731139051561) (lf 828759097586614280) (lf 57731139051561) (lf 57731139051561)) (node (lf 3244399) (lf 8191264204709729747014) (lf 3244399) (lf 3244399))) (node (node (lf 30239321546787) (lf 116555346772020) (lf 30239321546787) (lf 30239321546787)) (node (lf 5436383245) (lf 1130525562193559572) (lf 5436383245) (lf 5436383245)) (node (lf 2007269) (lf 972878683977744396) (lf 2007269) (lf 2007269)) (lf 126452897726516))) (node (node (node (lf 9740205138888510980100) (lf 819740897712701468) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12550824083) (lf 105560230510656) (lf 12550824083) (lf 12550824083)) (node (lf 14564368585) (lf 1130525563401519142) (lf 14564368585) (lf 14564368585)) (node (lf 3375389) (lf 909818395200405542) (lf 3375389) (lf 3375389))) (node (node (lf 1466515) (lf 123151745187880) (lf 1466515) (lf 1466515)) (node (lf 105565935550622) (lf 1026943867054456918) (lf 105565935550622) (lf 105565935550622)) (node (lf 15504007331) (lf 138003608223824) (lf 15504007331) (lf 15504007331)) (node (lf 3490125) (lf 96764003221552) (lf 3490125) (lf 3490125))) (node (node (lf 1279039888305586188) (lf 900814490588217388) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1646665) (lf 1130514566271811592) (lf 1646665) (lf 1646665)) (node (lf 892973) (lf 8191237149027105013768) (lf 892973) (lf 892973)) (lf 3187075)) (node (node (lf 26940786663433) (lf 15033172020) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893198023) (lf 134700241387542) (lf 13893198023) (lf 13893198023)) (node (lf 1693419988264583256) (lf 101165002522644) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 12483354682)))) (node (node (node (node (lf 286739) (lf 1117009263874179083) (lf 286739) (lf 286739)) (node (lf 59926672416781) (lf 8412670160794827784246) (lf 59926672416781) (lf 59926672416781)) (node (lf 981901281160872082) (lf 16442327072) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2007229) (lf 747680008495218710) (lf 2007229) (lf 2007229))) (node (node (lf 94568470126724) (lf 105563585773596) (lf 94568470126724) (lf 94568470126724)) (node (lf 135802102669463) (lf 109958277021768) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832853205) (lf 1130534360165761072) (lf 14832853205) (lf 14832853205)) (node (lf 3309867) (lf 999907979934023750) (lf 3309867) (lf 3309867))) (node (node (lf 10256777031044682629126) (lf 954873077803057192) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 14161584323) (lf 126458467762266) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616103) (lf 666607518621007880) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473755) (lf 972888582535184458) (lf 3473755) (lf 3473755))) (node (node (lf 53330676293663) (lf 126455380754476) (lf 53330676293663) (lf 53330676293663)) (node (lf 57730333745161) (lf 134702523580428) (lf 57730333745161) (lf 57730333745161)) (node (lf 974899) (lf 7010429357724455305228) (lf 974899) (lf 974899)) (lf 9060401192))) (node (node (node (lf 872488965) (lf 123152416636939) (lf 872488965) (lf 872488965)) (node (lf 3288719399) (lf 125356540198966) (lf 3288719399) (lf 3288719399)) (node (lf 9003002017000365523092) (lf 134703329083460) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3383707) (lf 11006705696) (lf 3383707) (lf 3383707))) (node (node (lf 113260302041222) (lf 9150566931048665137180) (lf 113260302041222) (lf 113260302041222)) (node (lf 136352328261814) (lf 1026937269984608340) (lf 136352328261814) (lf 136352328261814)) (node (lf 123160269373598) (lf 138001460625470) (lf 123160269373598) (lf 123160269373598)) (node (lf 3359031) (lf 999900283486847014) (lf 3359031) (lf 3359031))) (node (node (lf 14564139157) (lf 136347495612456) (lf 14564139157) (lf 14564139157)) (node (lf 125908377215173) (lf 15301689444) (lf 125908377215173) (lf 125908377215173)) (node (lf 1071983720075411622) (lf 891802895300214792) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359079) (lf 999903577860980798) (lf 3359079) (lf 3359079))) (node (node (lf 12013887651) (lf 12885426228) (lf 12013887651) (lf 12013887651)) (node (lf 58829979607107) (lf 134701181468692) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056419) (lf 972867688861466636) (lf 2056419) (lf 2056419)) (lf 1026915279751708683))) (node (node (node (lf 1105927) (lf 774704900767809564) (lf 1105927) (lf 1105927)) (node (lf 12953460909) (lf 125356808634426) (lf 12953460909) (lf 12953460909)) (node (lf 53332287348809) (lf 1130500274633703462) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260687) (lf 104458973855776) (lf 3260687) (lf 3260687))) (node (node (lf 1543675923) (lf 900814488306286632) (lf 1543675923) (lf 1543675923)) (node (lf 35738356244535) (lf 9150611997831264501844) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101313240) (lf 1130525565549002822) (lf 15101313240) (lf 15101313240)) (node (lf 3506497) (lf 891806190077001770) (lf 3506497) (lf 3506497))) (node (node (lf 14698373279) (lf 11543150636) (lf 14698373279) (lf 14698373279)) (node (lf 98530627489893313900199942) (lf 137999716253704) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 59930565173291) (lf 891813890416492552) (lf 59930565173291) (lf 59930565173291)) (node (lf 3482023) (lf 108858631127110) (lf 3482023) (lf 3482023))) (node (node (lf 30239724199971) (lf 123151745466420) (lf 30239724199971) (lf 30239724199971)) (node (lf 1495254455284170764) (lf 137998775877654) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 8121147479) (lf 891789699013197836) (lf 8121147479) (lf 8121147479)) (lf 425995))) (node (node (node (lf 13490004101) (lf 85769020932124) (lf 13490004101) (lf 13490004101)) (node (lf 169332575739924) (lf 8412724209487914467392) (lf 169332575739924) (lf 169332575739924)) (node (lf 16711950553) (lf 134702523826218) (lf 16711950553) (lf 16711950553)) (node (lf 3178785) (lf 101166479605802) (lf 3178785) (lf 3178785))) (node (node (lf 46731190509573) (lf 426024) (lf 46731190509573) (lf 46731190509573)) (node (lf 175926223028272) (lf 15033172054) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930430971973) (lf 1130525566756962392) (lf 59930430971973) (lf 59930430971973)) (node (lf 3244369) (lf 104465953325118) (lf 3244369) (lf 3244369))) (node (node (lf 14832345229) (lf 954857686116761644) (lf 14832345229) (lf 14832345229)) (node (lf 40136939708425) (lf 1130522262853320712) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 8191246156226359771144) (lf 1957999) (lf 1957999)) (lf 3416479)) (node (node (lf 1333122667527872550) (lf 15435874356) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 16040714439) (lf 1103503964563554326) (lf 16040714439) (lf 16040714439)) (node (lf 136905708437688) (lf 7305793440084505690132) (lf 136905708437688) (lf 136905708437688)) (lf 105560230330375)))) (node (node (node (node (lf 1106053) (lf 123151745466379) (lf 1106053) (lf 1106053)) (node (lf 1351139265060642828) (lf 1008906378532274230) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 12544308436063486623812) (lf 134705073340448) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1126034063100707004) (lf 891795194960723990) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 385035) (lf 109961632350236) (lf 385035) (lf 385035)) (node (lf 105015642742935) (lf 119860189937736) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832803997) (lf 134703463465030) (lf 14832803997) (lf 14832803997)) (node (lf 3457325) (lf 999917875538673752) (lf 3457325) (lf 3457325))) (node (node (lf 12282159251) (lf 1117002666804314152) (lf 12282159251) (lf 12282159251)) (node (lf 15235342531) (lf 8486529217773582450784) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798918) (lf 8191029983444245594120) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3318163) (lf 999917876880851032) (lf 3318163) (lf 3318163))) (node (node (lf 10625756950164884652048) (lf 900819985864507444) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 110514274869385) (lf 1103492968776024076) (lf 110514274869385) (lf 110514274869385)) (node (lf 811091) (lf 666609716033650700) (lf 811091) (lf 811091)) (lf 126452897726504))) (node (node (node (lf 4630683653) (lf 125351439925259) (lf 4630683653) (lf 4630683653)) (node (lf 4228243499) (lf 7379562422871689527354) (lf 4228243499) (lf 4228243499)) (node (lf 52232775720983) (lf 134703731736650) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260681) (lf 999890383049900064) (lf 3260681) (lf 3260681))) (node (node (lf 5435957261) (lf 9150593952646429409308) (lf 5435957261) (lf 5435957261)) (node (lf 12819341499) (lf 14227783764) (lf 12819341499) (lf 12819341499)) (node (lf 1843297) (lf 138001460822078) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 855775195645329446) (lf 3359035) (lf 3359035))) (node (node (lf 118759605059732) (lf 1117015860944044072) (lf 118759605059732) (lf 118759605059732)) (node (lf 1026937276696404162) (lf 16643981418) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66527500755045) (lf 90169081135112) (lf 66527500755045) (lf 66527500755045)) (node (lf 3228009) (lf 891820485338775620) (lf 3228009) (lf 3228009))) (node (node (lf 125905692565637) (lf 1026930672914726964) (lf 125905692565637) (lf 125905692565637)) (node (lf 14631395522) (lf 134702523645972) (lf 14631395522) (lf 14631395522)) (node (lf 1859763) (lf 8191102043237306908684) (lf 1859763) (lf 1859763)) (lf 109960223064116))) (node (node (node (lf 581639) (lf 1008892084880736284) (lf 581639) (lf 581639)) (node (lf 1466419) (lf 7822320312737077985344) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 138001058676774) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195157) (lf 891820483057057824) (lf 3195157) (lf 3195157))) (node (node (lf 5570224147) (lf 1026915279751708712) (lf 5570224147) (lf 5570224147)) (node (lf 11732412989545260630046) (lf 1117009263874359380) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7181475939) (lf 138002265931850) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 855785096081817648) (lf 3227975) (lf 3227975))) (node (node (lf 119859250970780) (lf 100067101294636) (lf 119859250970780) (lf 119859250970780)) (node (lf 127007083520195) (lf 1130500272620437512) (lf 127007083520195) (lf 127007083520195)) (node (lf 109412288176133265261609034) (lf 101164197412872) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3252619) (lf 8781650087062056714310) (lf 3252619) (lf 3252619))) (node (node (lf 88859811120685952419553286) (lf 704564) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6376005711) (lf 1130494776001740822) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 972854492306014220) (lf 7986667575) (lf 7986667575)) (lf 954863182198259723))) (node (node (node (lf 352267) (lf 7822239228152575868956) (lf 352267) (lf 352267)) (node (lf 65424633159703) (lf 125357211287616) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765696389844703002698) (lf 138000118448170) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326241) (lf 101166882258992) (lf 3326241) (lf 3326241))) (node (node (lf 10182981046450943836164) (lf 100061329932328) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115691421873) (lf 15301640278) (lf 106115691421873) (lf 106115691421873)) (node (lf 13134604257418382426180) (lf 1130534363252768862) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3391829) (lf 891820490707484740) (lf 3391829) (lf 3391829))) (node (node (lf 4228128799) (lf 94565114232876) (lf 4228128799) (lf 4228128799)) (node (lf 57730333745223) (lf 137997836943368) (lf 57730333745223) (lf 57730333745223)) (node (lf 1648378493358686254) (lf 999873890375827464) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3539325)) (node (node (lf 58827026571307) (lf 8264979114614571089974) (lf 58827026571307) (lf 58827026571307)) (node (lf 6510223433) (lf 1130534358420930582) (lf 6510223433) (lf 6510223433)) (node (lf 1007723) (lf 891794095449096212) (lf 1007723) (lf 1007723)) (lf 109960223178824))))) (node (node (node (node (node (lf 90117) (lf 1117002667811340360) (lf 90117) (lf 90117)) (node (lf 102815948431523) (lf 8486367065097252634678) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107619411) (lf 138000520839200) (lf 6107619411) (lf 6107619411)) (node (lf 1007725) (lf 999880488116797460) (lf 1007725) (lf 1007725))) (node (node (lf 80999653353768227677749252) (lf 9150404801462079504412) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101717107957927) (lf 954873077937373256) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853195) (lf 1130534359763107882) (lf 14832853195) (lf 14832853195)) (node (lf 3326247) (lf 111063023779914) (lf 3326247) (lf 3326247))) (node (node (lf 14295474325) (lf 12214255656) (lf 14295474325) (lf 14295474325)) (node (lf 106115624304816) (lf 16643981398) (lf 106115624304816) (lf 106115624304816)) (node (lf 1099008066820260004) (lf 630578719991365640) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3359063) (lf 909835988728627270) (lf 3359063) (lf 3359063))) (node (node (lf 1302679) (lf 8486511174787770613804) (lf 1302679) (lf 1302679)) (node (lf 44535120437257) (lf 1130485979237498892) (lf 44535120437257) (lf 44535120437257)) (node (lf 15973843120) (lf 5534689831825006821388) (lf 15973843120) (lf 15973843120)) (lf 1116978477548142603))) (node (node (node (lf 1335431) (lf 704523) (lf 1335431) (lf 1335431)) (node (lf 97318390243469) (lf 8412724203990356328502) (lf 97318390243469) (lf 97318390243469)) (node (lf 117112149942421) (lf 137999850700838) (lf 117112149942421) (lf 117112149942421)) (node (lf 3285391) (lf 999881587628425238) (lf 3285391) (lf 3285391))) (node (node (lf 81605370723245044590002182) (lf 981870486714236956) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076626847213796245654) (lf 1026930673317609544) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690001999) (lf 16845832272) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309873) (lf 8191147093527231856678) (lf 3309873) (lf 3309873))) (node (node (lf 12416376981) (lf 1035944469373550632) (lf 12416376981) (lf 12416376981)) (node (lf 5704851525) (lf 9150621011627589025888) (lf 5704851525) (lf 5704851525)) (node (lf 131407143526567) (lf 74772159660040) (lf 131407143526567) (lf 131407143526567)) (node (lf 3514795) (lf 7969885257028256448574) (lf 3514795) (lf 3514795))) (node (node (lf 11208532131) (lf 12214255668) (lf 11208532131) (lf 11208532131)) (node (lf 972888033719779464) (lf 1103503963892465676) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2056437) (lf 6124994649384040972300) (lf 2056437) (lf 2056437)) (lf 819749693805658123))) (node (node (node (lf 10000375941) (lf 15435874315) (lf 10000375941) (lf 10000375941)) (node (lf 1450033) (lf 954865382698156090) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 134705073913950) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244301) (lf 891809487940616224) (lf 3244301) (lf 3244301))) (node (node (lf 5436088337) (lf 125354795368476) (lf 5436088337) (lf 5436088337)) (node (lf 12685107373) (lf 8412724220483030745172) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401457315920) (lf 1103500669115629636) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244351) (lf 91266445082662) (lf 3244351) (lf 3244351))) (node (node (lf 12550660253) (lf 868392) (lf 12550660253) (lf 12550660253)) (node (lf 1026937276696404100) (lf 1103463281693196296) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 57731273269289) (lf 747672311913824264) (lf 57731273269289) (lf 57731273269289)) (node (lf 3506539) (lf 999906876395864132) (lf 3506539) (lf 3506539))) (node (node (lf 1026915284114751620) (lf 981901273039798324) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7315480645) (lf 1130514567077117972) (lf 7315480645) (lf 7315480645)) (node (lf 958549) (lf 882806691430170636) (lf 958549) (lf 958549)) (lf 119852807651339))) (node (node (node (lf 1122313) (lf 774704904928591900) (lf 1122313) (lf 1122313)) (node (lf 12282388643) (lf 116561118134336) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930389) (lf 1103500667102363686) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277079) (lf 122052770775072) (lf 3277079) (lf 3277079))) (node (node (lf 1237139) (lf 109955995041832) (lf 1237139) (lf 1237139)) (node (lf 864796144299327646) (lf 119853881704534) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15369789635) (lf 134704670638160) (lf 15369789635) (lf 15369789635)) (node (lf 3490121) (lf 101166881767472) (lf 3490121) (lf 3490121))) (node (node (lf 156132798865428) (lf 105564659515436) (lf 156132798865428) (lf 156132798865428)) (node (lf 1035937878814244998) (lf 1103490769484300296) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315742765) (lf 7305793433487435923464) (lf 7315742765) (lf 7315742765)) (node (lf 3473785) (lf 122052770775120) (lf 3473785) (lf 3473785))) (node (node (lf 1035927981061849222) (lf 1026943867054456884) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 1103490770423824406) (lf 6375989319) (lf 6375989319)) (node (lf 2039929) (lf 828753600833699860) (lf 2039929) (lf 2039929)) (lf 1035927978913873974)))) (node (node (node (node (lf 155659) (lf 1008922871206674443) (lf 155659) (lf 155659)) (node (lf 12483649698) (lf 8486403093894271664182) (lf 12483649698) (lf 12483649698)) (node (lf 14295916691) (lf 134703328296992) (lf 14295916691) (lf 14295916691)) (node (lf 2056381) (lf 828753600967917590) (lf 2056381) (lf 2056381))) (node (node (lf 85771571798148) (lf 102265050841116) (lf 85771571798148) (lf 85771571798148)) (node (lf 135802505339063) (lf 9150539933640156676168) (lf 135802505339063) (lf 135802505339063)) (node (lf 14698569931) (lf 138000521101360) (lf 14698569931) (lf 14698569931)) (node (lf 3162411) (lf 130854233079918) (lf 3162411) (lf 3162411))) (node (node (lf 1237015) (lf 105560230330408) (lf 1237015) (lf 1237015)) (node (lf 5033746499) (lf 1026940568922259546) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 7305577260705321746440) (lf 1892455) (lf 1892455)) (node (lf 3359067) (lf 108864000032838) (lf 3359067) (lf 3359067))) (node (node (lf 14966579351) (lf 1026915280154820652) (lf 14966579351) (lf 14966579351)) (node (lf 57730333810761) (lf 134701181403148) (lf 57730333810761) (lf 57730333810761)) (node (lf 1007735) (lf 6272559594774731063308) (lf 1007735) (lf 1007735)) (lf 100064618266664))) (node (node (node (lf 1597603) (lf 14630469643) (lf 1597603) (lf 1597603)) (node (lf 8707709974640019669132) (lf 123157516910646) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002018649834406084) (lf 16443179172) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3449251) (lf 108862657576992) (lf 3449251) (lf 3449251))) (node (node (lf 1302663) (lf 1116978477548617756) (lf 1302663) (lf 1302663)) (node (lf 136902151184567) (lf 13422641224) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025195679) (lf 16443179112) (lf 123710025195679) (lf 123710025195679)) (node (lf 3473717) (lf 909828290939273254) (lf 3473717) (lf 3473717))) (node (node (lf 14564139159) (lf 119852807929896) (lf 14564139159) (lf 14564139159)) (node (lf 117111478853827) (lf 136354475212896) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143297191) (lf 792723703497883656) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457381) (lf 999903577189777470) (lf 3457381) (lf 3457381))) (node (node (lf 11476983971) (lf 1035933474257109044) (lf 11476983971) (lf 11476983971)) (node (lf 7181262915) (lf 1130485979774369812) (lf 7181262915) (lf 7181262915)) (node (lf 2023651) (lf 101166076755980) (lf 2023651) (lf 2023651)) (lf 94563771711499))) (node (node (node (lf 13221666949) (lf 868363) (lf 13221666949) (lf 13221666949)) (node (lf 11215841098488869093392) (lf 12482953274) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332287348821) (lf 16845668456) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162383) (lf 12348686368) (lf 3162383) (lf 3162383))) (node (node (lf 11879456905) (lf 136349911810076) (lf 11879456905) (lf 11879456905)) (node (lf 12684992669) (lf 123159530176596) (lf 12684992669) (lf 12684992669)) (node (lf 123709958095064) (lf 138001997496390) (lf 123709958095064) (lf 123709958095064)) (node (lf 3375425) (lf 8781650069469870669862) (lf 3375425) (lf 3375425))) (node (node (lf 14698373277) (lf 1026915279751774252) (lf 14698373277) (lf 14698373277)) (node (lf 56630151028807) (lf 134699301470216) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500509225) (lf 8191147077034557440008) (lf 66527500509225) (lf 66527500509225)) (node (lf 3285391) (lf 909835983359918150) (lf 3285391) (lf 3285391))) (node (node (lf 30239724216359) (lf 1117009263874179124) (lf 30239724216359) (lf 30239724216359)) (node (lf 1495254455284219972) (lf 134700107366420) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 2007253) (lf 101164465848332) (lf 2007253) (lf 2007253)) (lf 7113965579))) (node (node (node (lf 79791760605864921497911300) (lf 900805692213329948) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 837769598262853778) (lf 1116998268757917760) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16711885013) (lf 137999850209318) (lf 16711885013) (lf 16711885013)) (node (lf 3440925) (lf 91270471614502) (lf 3440925) (lf 3440925))) (node (node (lf 1728659) (lf 125351036878888) (lf 1728659) (lf 1728659)) (node (lf 105015844192414) (lf 1035951066443415638) (lf 105015844192414) (lf 105015844192414)) (node (lf 1876069) (lf 16442523728) (lf 1876069) (lf 1876069)) (node (lf 3539277) (lf 882809992917844030) (lf 3539277) (lf 3539277))) (node (node (lf 10537312397) (lf 109962706092076) (lf 10537312397) (lf 10537312397)) (node (lf 44535120453701) (lf 134699301863432) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941733) (lf 882780300735184904) (lf 1941733) (lf 1941733)) (lf 3219847)) (node (node (lf 57727649128487) (lf 125351439925300) (lf 57727649128487) (lf 57727649128487)) (node (lf 14966972619) (lf 137998776270870) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988130267224) (lf 999900282278887444) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 12482723851)))) (node (node (node (node (lf 548883) (lf 14228185172) (lf 548883) (lf 548883)) (node (lf 1351106279510458380) (lf 954863183674900534) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1744981) (lf 16844980256) (lf 1744981) (lf 1744981)) (node (lf 1941725) (lf 101165136740374) (lf 1941725) (lf 1941725))) (node (node (lf 139275) (lf 8265042150715703230492) (lf 139275) (lf 139275)) (node (lf 105015642841255) (lf 1117002666804428872) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832853149) (lf 138001461477438) (lf 14832853149) (lf 14832853149)) (node (lf 3326251) (lf 999910178957279306) (lf 3326251) (lf 3326251))) (node (node (lf 10256777044239291965446) (lf 1008916274136809512) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 15235326147) (lf 1117012562409242714) (lf 15235326147) (lf 15235326147)) (node (lf 57731273252903) (lf 828744803935240200) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490139) (lf 111063023288394) (lf 3490139) (lf 3490139))) (node (node (lf 53330676293661) (lf 1116987273641803820) (lf 53330676293661) (lf 53330676293661)) (node (lf 99135754527527676485877828) (lf 1130507969470382092) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1007715) (lf 7231790286609372577804) (lf 1007715) (lf 1007715)) (lf 123154362794024))) (node (node (node (lf 1409359877) (lf 1117015861950873696) (lf 1409359877) (lf 1409359877)) (node (lf 4228259887) (lf 126456051843126) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834291348) (lf 138001863966788) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178761) (lf 792724797103849504) (lf 3178761) (lf 3178761))) (node (node (lf 1187857) (lf 119857237147676) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 1035944469373567060) (lf 1531963) (lf 1531963)) (node (lf 1008928926708908190) (lf 1103500668712976446) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408183) (lf 101166210678822) (lf 3408183) (lf 3408183))) (node (node (lf 14564139145) (lf 704552) (lf 14564139145) (lf 14564139145)) (node (lf 117111478853765) (lf 136354743648356) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108012517094375590) (lf 909817293809729544) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3408231) (lf 7453376426261984362564) (lf 3408231) (lf 3408231))) (node (node (lf 15235113123) (lf 954873077803057204) (lf 15235113123) (lf 15235113123)) (node (lf 120410416439491) (lf 1103473178103300116) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056403) (lf 828753600296828940) (lf 2056403) (lf 2056403)) (lf 94565113888779))) (node (node (node (lf 73735) (lf 85765396955164) (lf 73735) (lf 73735)) (node (lf 11879686289) (lf 126456320278586) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769431) (lf 101166210785318) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293455) (lf 972881979022753824) (lf 3293455) (lf 3293455))) (node (node (lf 3422724115) (lf 954857684640038952) (lf 3422724115) (lf 3422724115)) (node (lf 35738356211759) (lf 125358553464916) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101296856) (lf 134703462809670) (lf 15101296856) (lf 15101296856)) (node (lf 3522881) (lf 909820588586516522) (lf 3522881) (lf 3522881))) (node (node (lf 14698373267) (lf 7379517379178834346028) (lf 14698373267) (lf 14698373267)) (node (lf 98531217785703672605851654) (lf 1103473177297993736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930564976683) (lf 101164197216264) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359091) (lf 8191327255104513048646) (lf 3359091) (lf 3359091))) (node (node (lf 88858040197222780681601030) (lf 125351037157428) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695823) (lf 134701181485078) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 8191264172823892541452) (lf 8121147447) (lf 8121147447)) (lf 864791188308672523))) (node (node (node (lf 13490069641) (lf 1116978477548339228) (lf 13490069641) (lf 13490069641)) (node (lf 1499191) (lf 8486511185782886891584) (lf 1499191) (lf 1499191)) (node (lf 16711885001) (lf 1130507971483648042) (lf 16711885001) (lf 16711885001)) (node (lf 3211553) (lf 909820594223661098) (lf 3211553) (lf 3211553))) (node (node (lf 46732801187861) (lf 837769590141796392) (lf 46732801187861) (lf 46732801187861)) (node (lf 175926223028256) (lf 1035953265466703958) (lf 175926223028256) (lf 175926223028256)) (node (lf 107598678076773038304280644) (lf 134704670769240) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260753) (lf 999903583229689918) (lf 3260753) (lf 3260753))) (node (node (lf 990895282651824268) (lf 9150539918246993887276) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 48933703852103) (lf 1103503963624030216) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076833871) (lf 891787499989942280) (lf 61030076833871) (lf 61030076833871)) (lf 3441021)) (node (node (lf 1333122667058085896) (lf 136347495776308) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 16040845519) (lf 1130525562327777302) (lf 16040845519) (lf 16040845519)) (node (lf 1121531563521802424) (lf 7453367392674450538516) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 12886007872)))) (node (node (node (node (lf 1204357) (lf 126452897726550) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 1116992771199778870) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544308436063486623764) (lf 138003608223776) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3162371) (lf 8191246163922941165590) (lf 3162371) (lf 3162371))) (node (node (lf 647179) (lf 8265096193911231774748) (lf 647179) (lf 647179)) (node (lf 135802505322647) (lf 8486511190180933402696) (lf 135802505322647) (lf 135802505322647)) (node (lf 1008927827197329564) (lf 138001998348358) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3506477) (lf 118758262505560) (lf 3506477) (lf 3506477))) (node (node (lf 12282224791) (lf 13422362664) (lf 12282224791) (lf 12282224791)) (node (lf 14161633475) (lf 1026943867457142880) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 675614717875765256) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375457) (lf 118759604682840) (lf 3375457) (lf 3375457))) (node (node (lf 87046201075363972919820304) (lf 954863182198259764) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 119310502125705) (lf 1130514566540247052) (lf 119310502125705) (lf 119310502125705)) (node (lf 811059) (lf 7969660049559096819724) (lf 811059) (lf 811059)) (lf 327687))) (node (node (node (lf 9463472261) (lf 1117018059967332363) (lf 9463472261) (lf 9463472261)) (node (lf 7449468971) (lf 864793390150582330) (lf 7449468971) (lf 7449468971)) (node (lf 48934106488855) (lf 138002266619978) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293449) (lf 91266444738592) (lf 3293449) (lf 3293449))) (node (node (lf 2214731785) (lf 123155772080156) (lf 2214731785) (lf 2214731785)) (node (lf 12685107379) (lf 8265123246295321624660) (lf 12685107379) (lf 12685107379)) (node (lf 53332690018385) (lf 1130534361105285182) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391803) (lf 891803991053746214) (lf 3391803) (lf 3391803))) (node (node (lf 972878684649324680) (lf 15033172008) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 954873085387358340) (lf 16442679328) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 57731273498697) (lf 828753600028393480) (lf 57731273498697) (lf 57731273498697)) (node (lf 3309929) (lf 972885277557784644) (lf 3309929) (lf 3309929))) (node (node (lf 94569074278532) (lf 1035937872303685684) (lf 94569074278532) (lf 94569074278532)) (node (lf 119860593516738) (lf 1130507970007253012) (lf 119860593516738) (lf 119860593516738)) (node (lf 1728691) (lf 747674510937079820) (lf 1728691) (lf 1728691)) (lf 109955995041803))) (node (node (node (lf 1122439) (lf 1026906483658653724) (lf 1122439) (lf 1122439)) (node (lf 3691421747) (lf 8486403099391829803072) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865737) (lf 1130507971215212582) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227925) (lf 108857020432416) (lf 3227925) (lf 3227925))) (node (node (lf 10134659219) (lf 94565113888808) (lf 10134659219) (lf 10134659219)) (node (lf 106115691405495) (lf 14227947604) (lf 106115691405495) (lf 106115691405495)) (node (lf 7181492323) (lf 1103500669518282826) (lf 7181492323) (lf 7181492323)) (node (lf 3260743) (lf 882806693846089776) (lf 3260743) (lf 3260743))) (node (node (lf 119859250954386) (lf 837764095804915756) (lf 119859250954386) (lf 119859250954386)) (node (lf 127007486189767) (lf 134702523547656) (lf 127007486189767) (lf 127007486189767)) (node (lf 109412288167125515646877738) (lf 7305766411889671651336) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3375481) (lf 999910174259544138) (lf 3375481) (lf 3375481))) (node (node (lf 88859811120685952352403462) (lf 1008926169741606964) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449747535) (lf 1130496975025029142) (lf 7449747535) (lf 7449747535)) (node (lf 16712130791) (lf 999876090070286348) (lf 16712130791) (lf 16712130791)) (lf 100064618528822))) (node (node (node (lf 614411) (lf 819740899860201500) (lf 614411) (lf 614411)) (node (lf 11437512784544503578662) (lf 1035933474525855808) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558312547588464722) (lf 1130522265135022122) (lf 1558312547588464722) (lf 1558312547588464722)) (node (lf 3162407) (lf 909823892758544432) (lf 3162407) (lf 3162407))) (node (node (lf 10537312403) (lf 1008906378532012072) (lf 10537312403) (lf 10537312403)) (node (lf 106115691389105) (lf 126450951569494) (lf 106115691389105) (lf 106115691389105)) (node (lf 13134604257418583777348) (lf 5460866824533992112136) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3424597) (lf 909834889216999492) (lf 3424597) (lf 3424597))) (node (node (lf 6375612447) (lf 11543429164) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964745) (lf 1130534357481406472) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911055) (lf 74773770665992) (lf 16040911055) (lf 16040911055)) (lf 3383707)) (node (node (lf 58827831877675) (lf 9150422830154240180278) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396644407632502259728) (lf 16443015200) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007707) (lf 8191246162823429537812) (lf 1007707) (lf 1007707)) (lf 1008916276754251848))))) (node (node (node (node (node (lf 155653) (lf 13422878792) (lf 155653) (lf 155653)) (node (lf 11544125602) (lf 900819986804178998) (lf 11544125602) (lf 11544125602)) (node (lf 5839151123) (lf 16443179040) (lf 5839151123) (lf 5839151123)) (node (lf 208915397509228) (lf 747680004065984534) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 86321394720901) (lf 100066027552796) (lf 86321394720901) (lf 86321394720901)) (node (lf 101717107957911) (lf 8265096218100487585864) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066955) (lf 1130507971886301232) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408169) (lf 12349374544) (lf 3408169) (lf 3408169))) (node (node (lf 14295408773) (lf 102261695397928) (lf 14295408773) (lf 14295408773)) (node (lf 106115490054320) (lf 8412724223781565628506) (lf 106115490054320) (lf 106115490054320)) (node (lf 1099004218327990436) (lf 8190984947447971807240) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424599) (lf 108863999836230) (lf 3424599) (lf 3424599))) (node (node (lf 1564831) (lf 1008900881645305900) (lf 1564831) (lf 1564831)) (node (lf 57730333745221) (lf 134699569905676) (lf 57730333745221) (lf 57730333745221)) (node (lf 15973843120) (lf 666609712812425228) (lf 15973843120) (lf 15973843120)) (lf 10470088732))) (node (node (node (lf 1597575) (lf 119853881704459) (lf 1597575) (lf 1597575)) (node (lf 130303739076749) (lf 8486511180285328752694) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510599237829) (lf 134701584252970) (lf 121510599237829) (lf 121510599237829)) (node (lf 3318163) (lf 91270471270432) (lf 3318163) (lf 3318163))) (node (node (lf 1187975) (lf 1008892084881113116) (lf 1187975) (lf 1187975)) (node (lf 9076653869361651826838) (lf 9150611991234194735176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909938767) (lf 134704671424600) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375413) (lf 855785095410728998) (lf 3375413) (lf 3375413))) (node (node (lf 14563860629) (lf 116555346772008) (lf 14563860629) (lf 14563860629)) (node (lf 6778593349) (lf 126458870415456) (lf 6778593349) (lf 6778593349)) (node (lf 127008828350631) (lf 999873890375434248) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375461) (lf 8191246185913173721150) (lf 3375461) (lf 3375461))) (node (node (lf 11476967587) (lf 102261695397940) (lf 11476967587) (lf 11476967587)) (node (lf 118760746303624) (lf 1130525561656688652) (lf 118760746303624) (lf 118760746303624)) (node (lf 2007267) (lf 675616916899020812) (lf 2007267) (lf 2007267)) (lf 837764092583575563))) (node (node (node (lf 11074117765) (lf 136347495776267) (lf 11074117765) (lf 11074117765)) (node (lf 35737416622121) (lf 116560715481146) (lf 35737416622121) (lf 35737416622121)) (node (lf 103367511432038939215151126) (lf 138003608797278) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260685) (lf 96764002959392) (lf 3260685) (lf 3260685))) (node (node (lf 5436219409) (lf 126454307012636) (lf 5436219409) (lf 5436219409)) (node (lf 12685107357) (lf 8486511196778003169364) (lf 12685107357) (lf 12685107357)) (node (lf 1585320401457315872) (lf 134703328591940) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277119) (lf 8191327237512327004198) (lf 3277119) (lf 3277119))) (node (node (lf 14698143901) (lf 16643981352) (lf 14698143901) (lf 14698143901)) (node (lf 1630279) (lf 1130484879457419272) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 7305676339897124077576) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539307) (lf 909835981749305414) (lf 3539307) (lf 3539307))) (node (node (lf 125355869642884) (lf 1008922871206674484) (lf 125355869642884) (lf 125355869642884)) (node (lf 5033730061) (lf 134700107169812) (lf 5033730061) (lf 5033730061)) (node (lf 958517) (lf 909828289194442764) (lf 958517) (lf 958517)) (lf 123151745187851))) (node (node (node (lf 40134926016521) (lf 9150359765465805717532) (lf 40134926016521) (lf 40134926016521)) (node (lf 12282388627) (lf 1008911876090413120) (lf 12282388627) (lf 12282388627)) (node (lf 15101272277) (lf 1130522264866586662) (lf 15101272277) (lf 15101272277)) (node (lf 3293463) (lf 792724804888559654) (lf 3293463) (lf 3293463))) (node (node (lf 12013723795) (lf 116553870114856) (lf 12013723795) (lf 12013723795)) (node (lf 105565935583414) (lf 1117012562409111638) (lf 105565935583414) (lf 105565935583414)) (node (lf 15369789603) (lf 138003205521488) (lf 15369789603) (lf 15369789603)) (node (lf 3375437) (lf 7305766433879904206896) (lf 3375437) (lf 3375437))) (node (node (lf 156132798865420) (lf 8265042159511796252716) (lf 156132798865420) (lf 156132798865420)) (node (lf 1035941177416278150) (lf 1130512367248523272) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 893029) (lf 882780299124572168) (lf 893029) (lf 893029)) (node (lf 3506553) (lf 999917871512141912) (lf 3506553) (lf 3506553))) (node (node (lf 126456052375686) (lf 123152416636980) (lf 126456052375686) (lf 126456052375686)) (node (lf 7449731143) (lf 1130512368188047382) (lf 7449731143) (lf 7449731143)) (node (lf 13872496543863466164312) (lf 7305658332095684329492) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 12214919222)))) (node (node (node (node (lf 286731) (lf 1035944471588290644) (lf 286731) (lf 286731)) (node (lf 1417261) (lf 900819988146356278) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 134703462531104) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 7969741119849947774998) (lf 2007277) (lf 2007277))) (node (node (lf 94567664820356) (lf 7379562406379015110684) (lf 94567664820356) (lf 94567664820356)) (node (lf 101717107859607) (lf 116561655005256) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675210) (lf 1130522265537675312) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195179) (lf 972885282658123844) (lf 3195179) (lf 3195179))) (node (node (lf 47832447049751) (lf 1116998268757737512) (lf 47832447049751) (lf 47832447049751)) (node (lf 13356277955) (lf 125358956118106) (lf 13356277955) (lf 13356277955)) (node (lf 57731273482311) (lf 666607517010395144) (lf 57731273482311) (lf 57731273482311)) (node (lf 3391835) (lf 1071965575314260038) (lf 3391835) (lf 3391835))) (node (node (lf 14966841503) (lf 9150611975841031946284) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852041) (lf 1103473177566429196) (lf 48933703852041) (lf 48933703852041)) (node (lf 974947) (lf 6493920523659648335884) (lf 974947) (lf 974947)) (lf 109960223064104))) (node (node (node (lf 873787397950718084) (lf 1026943867054456843) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8707709976289488437388) (lf 8486529194683838267446) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9003002018649834406036) (lf 12349374587) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3514795) (lf 11006509088) (lf 3514795) (lf 3514795))) (node (node (lf 1695879) (lf 10469687324) (lf 1695879) (lf 1695879)) (node (lf 16711622839) (lf 136352864600136) (lf 16711622839) (lf 16711622839)) (node (lf 123160269373646) (lf 1130512370872401982) (lf 123160269373646) (lf 123160269373646)) (node (lf 3506485) (lf 101166210482214) (lf 3506485) (lf 3506485))) (node (node (lf 12416360585) (lf 123151745466408) (lf 12416360585) (lf 12416360585)) (node (lf 125907571876035) (lf 126459138850916) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720846534) (lf 101166076723208) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3506533) (lf 104460584615998) (lf 3506533) (lf 3506533))) (node (node (lf 12013854883) (lf 105560230330420) (lf 12013854883) (lf 12013854883)) (node (lf 7181393995) (lf 134700106776596) (lf 7181393995) (lf 7181393995)) (node (lf 2023635) (lf 882795696313892876) (lf 2023635) (lf 2023635)) (lf 981879282806915083))) (node (node (node (lf 13221798021) (lf 16644104312) (lf 13221798021) (lf 13221798021)) (node (lf 11215908654132681342992) (lf 119859250413626) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106603593) (lf 138004682539118) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211535) (lf 12348882976) (lf 3211535) (lf 3211535))) (node (node (lf 96766755176584) (lf 94561490010152) (lf 96766755176584) (lf 96766755176584)) (node (lf 864795044787617948) (lf 8486529211176512684116) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123709958095064) (lf 1103500669249847366) (lf 123709958095064) (lf 123709958095064)) (node (lf 3408193) (lf 7305703380186586021930) (lf 3408193) (lf 3408193))) (node (node (lf 12550660243) (lf 94565113954348) (lf 12550660243) (lf 12550660243)) (node (lf 56630687899719) (lf 137997836353544) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282128667113555558440) (lf 855785093397463048) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3309935) (lf 972886377069412422) (lf 3309935) (lf 3309935))) (node (node (lf 56628003282983) (lf 14227767348) (lf 56628003282983) (lf 56628003282983)) (node (lf 1495254455284219916) (lf 137998642249748) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 2023543) (lf 855760901994168332) (lf 2023543) (lf 2023543)) (lf 136347495333899))) (node (node (node (lf 9740205152083120300038) (lf 1008892084880834588) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 169332575739954) (lf 12885606464) (lf 169332575739954) (lf 169332575739954)) (node (lf 136904298930377) (lf 1130534359494672422) (lf 136904298930377) (lf 136904298930377)) (node (lf 3490077) (lf 999890387747979302) (lf 3490077) (lf 3490077))) (node (node (lf 1220629) (lf 126450682724392) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 123152416637014) (lf 1581121) (lf 1581121)) (node (lf 59930430972003) (lf 138004682096720) (lf 59930430972003) (lf 59930430972003)) (node (lf 3178833) (lf 891817192172601406) (lf 3178833) (lf 3178833))) (node (node (lf 14832345237) (lf 954857684774584364) (lf 14832345237) (lf 14832345237)) (node (lf 48933166964805) (lf 137997836746760) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941677) (lf 891787498379329544) (lf 1941677) (lf 1941677)) (lf 3375485)) (node (node (lf 57727112241161) (lf 1117018059967332404) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040714443) (lf 1103500666028621846) (lf 16040714443) (lf 16040714443)) (node (lf 136905775325369) (lf 101165002719252) (lf 136905775325369) (lf 136905775325369)) (lf 954868679756480523)))) (node (node (node (node (lf 548899) (lf 14227767307) (lf 548899) (lf 548899)) (node (lf 1351139265060642858) (lf 9150539923744552026166) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 46734814781461) (lf 134704670638112) (lf 46734814781461) (lf 46734814781461)) (node (lf 1941693) (lf 999900282413105174) (lf 1941693) (lf 1941693))) (node (node (lf 647185) (lf 8486403079600620503068) (lf 647185) (lf 647185)) (node (lf 105015642841239) (lf 13422477384) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305045) (lf 134703329247300) (lf 15101305045) (lf 15101305045)) (node (lf 3375405) (lf 122056797306960) (lf 3375405) (lf 3375405))) (node (node (lf 84023517546408279781031942) (lf 1026930672914726952) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13624729795) (lf 14630600794) (lf 13624729795) (lf 13624729795)) (node (lf 61029808365639) (lf 7305586267904576503816) (lf 61029808365639) (lf 61029808365639)) (node (lf 3539291) (lf 118759604551760) (lf 3539291) (lf 3539291))) (node (node (lf 53330676293649) (lf 11543593004) (lf 53330676293649) (lf 53330676293649)) (node (lf 99135754527523827993837576) (lf 1103489670241091596) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1007699) (lf 7305577262904345001996) (lf 1007699) (lf 1007699)) (lf 125353386082344))) (node (node (node (lf 4630585349) (lf 15033491552) (lf 4630585349) (lf 4630585349)) (node (lf 7449485359) (lf 12214681654) (lf 7449485359) (lf 7449485359)) (node (lf 48934106587159) (lf 134703463301190) (lf 48934106587159) (lf 48934106587159)) (node (lf 3211529) (lf 101166210138144) (lf 3211529) (lf 3211529))) (node (node (lf 1140957193) (lf 8412724189696705167388) (lf 1140957193) (lf 1140957193)) (node (lf 1414197357364863026) (lf 116555346788436) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 123160269275294) (lf 1130522266477199422) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424567) (lf 1071957877524906022) (lf 3424567) (lf 3424567))) (node (node (lf 101165137297544) (lf 14630469672) (lf 101165137297544) (lf 101165137297544)) (node (lf 125907571875973) (lf 15435907174) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108016365720617126) (lf 90169080938504) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457383) (lf 891820483728162884) (lf 3457383) (lf 3457383))) (node (node (lf 8338730055520019054755) (lf 109956934729780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13826089154) (lf 1130494775867523092) (lf 13826089154) (lf 13826089154)) (node (lf 2056371) (lf 7010510422517748121612) (lf 2056371) (lf 2056371)) (lf 1116987273641295883))) (node (node (node (lf 188423) (lf 819740897712603164) (lf 188423) (lf 188423)) (node (lf 12953460881) (lf 12483117114) (lf 12953460881) (lf 12953460881)) (node (lf 66526426882121) (lf 134702523793446) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326223) (lf 999903577189629984) (lf 3326223) (lf 3326223))) (node (node (lf 5570207763) (lf 94563771711528) (lf 5570207763) (lf 5570207763)) (node (lf 34638576148527) (lf 9150621005030519259220) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859683) (lf 1130534361642156102) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 8191264189316566958122) (lf 3547567) (lf 3547567))) (node (node (lf 102265185861778) (lf 8412535047308448284716) (lf 102265185861778) (lf 102265185861778)) (node (lf 98531217821735768226848774) (lf 1130494775062216712) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076604459) (lf 972878683709308936) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424627) (lf 972886378143219782) (lf 3424627) (lf 3424627))) (node (node (lf 88859811084653856798556166) (lf 7114244148) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465227) (lf 137999716368406) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 909804097522712588) (lf 7986798679) (lf 7986798679)) (lf 900819990092513334))) (node (node (node (lf 900799099506311300) (lf 10469408796) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 30239992635415) (lf 123158187999296) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867454554312) (lf 1130512369530224682) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244321) (lf 93469494870058) (lf 3244321) (lf 3244321))) (node (node (lf 46732801122309) (lf 900819985864507432) (lf 46732801122309) (lf 46732801122309)) (node (lf 1441187619047604256) (lf 125351439925334) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13134604257418583777378) (lf 118755511042136) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3342673) (lf 104465953521726) (lf 3342673) (lf 3342673))) (node (node (lf 1302559) (lf 116559775957036) (lf 1302559) (lf 1302559)) (node (lf 57729796874311) (lf 1130525561388253192) (lf 57729796874311) (lf 57729796874311)) (node (lf 13503516619794991923246) (lf 909801896888844296) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3473789)) (node (node (lf 1333122667527872520) (lf 868404) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 1071978770998051014) (lf 134700241584150) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136905573990584) (lf 882786896194338836) (lf 136905573990584) (lf 136905573990584)) (lf 12885426187)))) (node (node (node (node (lf 1335429) (lf 7114244107) (lf 1335429) (lf 1335429)) (node (lf 97318390292621) (lf 12214517814) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308434414017740820) (lf 16442523680) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3187075) (lf 891795196571336726) (lf 3187075) (lf 3187075))) (node (node (lf 385055) (lf 8412670146501176623132) (lf 385055) (lf 385055)) (node (lf 7010591510958326464662) (lf 1008916274808094792) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 134703731900490) (lf 1826911) (lf 1826911)) (node (lf 3522861) (lf 122056797388894) (lf 3522861) (lf 3522861))) (node (node (lf 100615985488019) (lf 116554004594728) (lf 100615985488019) (lf 100615985488019)) (node (lf 15235375299) (lf 9150612004428334268512) (lf 15235375299) (lf 15235375299)) (node (lf 108203214755541699262988326) (lf 90169080545288) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3408225) (lf 122058139566174) (lf 3408225) (lf 3408225))) (node (node (lf 10625756967207516225552) (lf 100061329932340) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 119310502109321) (lf 134699570298892) (lf 119310502109321) (lf 119310502109321)) (node (lf 679987) (lf 8191020978444014092300) (lf 679987) (lf 679987)) (lf 1105960))) (node (node (node (lf 10000343173) (lf 15301927012) (lf 10000343173) (lf 10000343173)) (node (lf 4228243495) (lf 105565599039546) (lf 4228243495) (lf 4228243495)) (node (lf 47834326425623) (lf 16443015248) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326217) (lf 891806189405683744) (lf 3326217) (lf 3326217))) (node (node (lf 3288473609) (lf 8486529180390187106332) (lf 3288473609) (lf 3288473609)) (node (lf 12819325099) (lf 981901274113589332) (lf 12819325099) (lf 12819325099)) (node (lf 53332690018337) (lf 1103490773510832196) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440955) (lf 7969885243834116915238) (lf 3440955) (lf 3440955))) (node (node (lf 118759605059720) (lf 125351439925288) (lf 118759605059720) (lf 118759605059720)) (node (lf 1026930679425286276) (lf 138001460928574) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273498665) (lf 7305658325498614562824) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359083) (lf 999906875724660804) (lf 3359083) (lf 3359083))) (node (node (lf 125355869642914) (lf 1117002666804314164) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436432453) (lf 1103489670777962516) (lf 5436432453) (lf 5436432453)) (node (lf 9224480056518695862450) (lf 7453250294686092181516) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 116553870114827))) (node (node (node (lf 1237127) (lf 85769020833820) (lf 1237127) (lf 1237127)) (node (lf 3959857203) (lf 9150485886046581620800) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769417) (lf 1130512369261789222) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162391) (lf 108858631045152) (lf 3162391) (lf 3162391))) (node (node (lf 1220755) (lf 1116987273641295912) (lf 1220755) (lf 1220755)) (node (lf 106115691405471) (lf 136353669906516) (lf 106115691405471) (lf 106115691405471)) (node (lf 6913024067) (lf 1130522267282505802) (lf 6913024067) (lf 6913024067)) (node (lf 3293511) (lf 891813893100847152) (lf 3293511) (lf 3293511))) (node (node (lf 119859250970770) (lf 8412580083304722071596) (lf 119859250970770) (lf 119859250970770)) (node (lf 127007486173379) (lf 138001058430984) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941613) (lf 855758701360300040) (lf 1941613) (lf 1941613)) (node (lf 3408249) (lf 972888577166475338) (lf 3408249) (lf 3408249))) (node (node (lf 127005875298467) (lf 119853881704500) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302214727) (lf 1130500273559961622) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 675621314945531924) (lf 16712130743) (lf 16712130743)) (lf 1008906378532012039))) (node (node (node (lf 1155085) (lf 8264961085922410414108) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578646) (lf 126456722931776) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558312547588464714) (lf 1130525563669954602) (lf 1558312547588464714) (lf 1558312547588464714)) (node (lf 3227943) (lf 96768029950000) (lf 3227943) (lf 3227943))) (node (node (lf 14295408787) (lf 1026920777309929512) (lf 14295408787) (lf 14295408787)) (node (lf 106115557171377) (lf 15435874390) (lf 106115557171377) (lf 106115557171377)) (node (lf 125909316706469) (lf 5534653800828964536328) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473749) (lf 107764488208452) (lf 3473749) (lf 3473749))) (node (node (lf 4228112407) (lf 981879283881033772) (lf 4228112407) (lf 4228112407)) (node (lf 57729259986953) (lf 1103463281961631756) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040902862) (lf 8191327221019652587528) (lf 16040902862) (lf 16040902862)) (lf 9060401163)) (node (node (lf 58827831894059) (lf 102266795671606) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 16845668384) (lf 1728595) (lf 1728595)) (node (lf 1007675) (lf 891794097059708948) (lf 1007675) (lf 1007675)) (lf 1008916274136809483))))) (node (node (node (node (node (lf 286725) (lf 13422362635) (lf 286725) (lf 286725)) (node (lf 12483657899) (lf 8265042165009354391606) (lf 12483657899) (lf 12483657899)) (node (lf 14698586323) (lf 16845832224) (lf 14698586323) (lf 14698586323)) (node (lf 2056429) (lf 891795194289324054) (lf 2056429) (lf 2056429))) (node (node (lf 95118293082253) (lf 837755299711893532) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015777091751) (lf 8486457146985404858440) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967070931) (lf 1130512369932877872) (lf 14967070931) (lf 14967070931)) (node (lf 3457321) (lf 118759605174360) (lf 3457321) (lf 3457321))) (node (node (lf 117108525670533) (lf 12482723880) (lf 117108525670533) (lf 117108525670533)) (node (lf 1597507) (lf 1008926170412744794) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 630578721601978376) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490135) (lf 972886383511928902) (lf 3490135) (lf 3490135))) (node (node (lf 1826975) (lf 9150593961442522431532) (lf 1826975) (lf 1826975)) (node (lf 48933166948361) (lf 76974068596748) (lf 48933166948361) (lf 48933166948361)) (node (lf 1949872) (lf 738671712144621580) (lf 1949872) (lf 1949872)) (lf 10469212171))) (node (node (node (lf 1335443) (lf 1117012562409111563) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486564) (lf 1008906379203444790) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311307415701) (lf 138000119136298) (lf 119311307415701) (lf 119311307415701)) (node (lf 3350935) (lf 93469494558752) (lf 3350935) (lf 3350935))) (node (node (lf 1302673) (lf 1026906483659030556) (lf 1302673) (lf 1302673)) (node (lf 9076653868811560468630) (lf 125357748158536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105784551419033653416149022) (lf 134705074077790) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391797) (lf 882806693175001126) (lf 3391797) (lf 3391797))) (node (node (lf 12416376969) (lf 1117009263874179112) (lf 12416376969) (lf 12416376969)) (node (lf 55531042054213) (lf 1117015860944126048) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941383) (lf 74773770272776) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391845) (lf 891817186803892286) (lf 3391845) (lf 3391845))) (node (node (lf 12013838499) (lf 12482723892) (lf 12013838499) (lf 12013838499)) (node (lf 118760746287240) (lf 134699570495500) (lf 118760746287240) (lf 118760746287240)) (node (lf 2007219) (lf 891789696731185164) (lf 2007219) (lf 2007219)) (lf 864785690750451723))) (node (node (node (lf 13221601413) (lf 868359) (lf 13221601413) (lf 13221601413)) (node (lf 35737416605737) (lf 1008908577555529786) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511405016791359471638) (lf 16443015272) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293453) (lf 107764488110112) (lf 3293453) (lf 3293453))) (node (node (lf 9731940489) (lf 1116978477548781596) (lf 9731940489) (lf 9731940489)) (node (lf 12953559213) (lf 1008922871877861460) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457250336) (lf 1130514570432561222) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309887) (lf 972868785957175334) (lf 3309887) (lf 3309887))) (node (node (lf 12550643859) (lf 864785690750517292) (lf 12550643859) (lf 12550643859)) (node (lf 47833655337027) (lf 1103464381204840456) (lf 47833655337027) (lf 47833655337027)) (node (lf 66527500738601) (lf 765686708812726280) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162479) (lf 7969903275824812474438) (lf 3162479) (lf 3162479))) (node (node (lf 1368103) (lf 1026937269984591924) (lf 1368103) (lf 1368103)) (node (lf 7315529797) (lf 1103500665894404116) (lf 7315529797) (lf 7315529797)) (node (lf 2040053) (lf 101164465651724) (lf 2040053) (lf 2040053)) (lf 125351036878859))) (node (node (node (lf 9740061023700435124228) (lf 94568469331996) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12550824099) (lf 1035933474257289280) (lf 12550824099) (lf 12550824099)) (node (lf 136903762026697) (lf 1103503965637296166) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326231) (lf 101166211170342) (lf 3326231) (lf 3326231))) (node (node (lf 14161207443) (lf 5771788328) (lf 14161207443) (lf 14161207443)) (node (lf 105565935583390) (lf 14630469718) (lf 105565935583390) (lf 105565935583390)) (node (lf 15504007363) (lf 134705073340496) (lf 15504007363) (lf 15504007363)) (node (lf 3457357) (lf 891809488611885104) (lf 3457357) (lf 3457357))) (node (node (lf 156132597465100) (lf 8412616112101741101100) (lf 156132597465100) (lf 156132597465100)) (node (lf 1035941177349128326) (lf 1103492968507588616) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315693613) (lf 7969876220142187741192) (lf 7315693613) (lf 7315693613)) (node (lf 3539321) (lf 1071978764487688286) (lf 3539321) (lf 3539321))) (node (node (lf 1035927981061849222) (lf 1117015860944044084) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449862223) (lf 1130514567211335702) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988264583272) (lf 747678908983590932) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1116994970222805003)))) (node (node (node (node (lf 548875) (lf 116555346771979) (lf 548875) (lf 548875)) (node (lf 26941055131661) (lf 109963377180726) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 138002265882656) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 8191102048734865047574) (lf 2007261) (lf 2007261))) (node (node (lf 94568470151309) (lf 8486367050803601473564) (lf 94568470151309) (lf 94568470151309)) (node (lf 135802102669479) (lf 1008916274136924232) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305051) (lf 1130525564072607792) (lf 15101305051) (lf 15101305051)) (node (lf 3244331) (lf 108862657658950) (lf 3244331) (lf 3244331))) (node (node (lf 10256632915856606773254) (lf 12885426216) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 13624713411) (lf 1035947768177016922) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616135) (lf 8191020976244990836744) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440987) (lf 111063023091786) (lf 3440987) (lf 3440987))) (node (node (lf 53328528793629) (lf 125355869110316) (lf 53328528793629) (lf 53328528793629)) (node (lf 57729796874249) (lf 1130494775330652172) (lf 57729796874249) (lf 57729796874249)) (node (lf 974931) (lf 828743704692031500) (lf 974931) (lf 974931)) (lf 116557292929064))) (node (node (node (lf 1089541) (lf 1035951068658057312) (lf 1089541) (lf 1089541)) (node (lf 3288719403) (lf 1026920777712959542) (lf 3288719403) (lf 3288719403)) (node (lf 9002984002601856041108) (lf 138001461313598) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3547567) (lf 122056797306912) (lf 3547567) (lf 3547567))) (node (node (lf 1695903) (lf 981870487788011548) (lf 1695903) (lf 1695903)) (node (lf 16711688377) (lf 1008922871206690900) (lf 16711688377) (lf 16711688377)) (node (lf 1008928926708908190) (lf 1130514569895690302) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522869) (lf 972878685722574886) (lf 3522869) (lf 3522869))) (node (node (lf 14563844233) (lf 125351037157416) (lf 14563844233) (lf 14563844233)) (node (lf 125908377182403) (lf 1117018059967381604) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846502) (lf 882795696045457416) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539301) (lf 8191327250706466537534) (lf 3539301) (lf 3539301))) (node (node (lf 15235080355) (lf 1116998268757737524) (lf 15235080355) (lf 15235080355)) (node (lf 58829979639883) (lf 137998641659924) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023603) (lf 909817294078165004) (lf 2023603) (lf 2023603)) (lf 1008900880973791243))) (node (node (node (lf 7231862348606289805445) (lf 16643981323) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11215908654132681310224) (lf 123157785346106) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 66526426882133) (lf 1130496976098770982) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244303) (lf 891817184522125344) (lf 3244303) (lf 3244303))) (node (node (lf 1204243) (lf 819749693805658152) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 1026937270387376212) (lf 1564735) (lf 1564735)) (node (lf 15101313244) (lf 1103503967784779846) (lf 15101313244) (lf 15101313244)) (node (lf 3440961) (lf 101166479114282) (lf 3440961) (lf 3440961))) (node (node (lf 14698143891) (lf 1116987273641361452) (lf 14698143891) (lf 14698143891)) (node (lf 56630687948871) (lf 134701181370376) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196222757367775272) (lf 882806691161735176) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3342703) (lf 999907975236288582) (lf 3342703) (lf 3342703))) (node (node (lf 56628540153895) (lf 119852807929908) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495254454881517580) (lf 134700240994326) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 8121147495) (lf 891789697402585100) (lf 8121147495) (lf 8121147495)) (lf 1105972))) (node (node (node (lf 9731907717) (lf 1035913683047710748) (lf 9731907717) (lf 9731907717)) (node (lf 1387172460461703188) (lf 119859653066816) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101272265) (lf 1130500274902138922) (lf 15101272265) (lf 15101272265)) (node (lf 3522845) (lf 91270471811110) (lf 3522845) (lf 3522845))) (node (node (lf 46732801122323) (lf 136347495333928) (lf 46732801122323) (lf 46732801122323)) (node (lf 35738356162593) (lf 1117015860944044118) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731139264581) (lf 1103503968992739416) (lf 57731139264581) (lf 57731139264581)) (node (lf 3211601) (lf 909831590682116158) (lf 3211601) (lf 3211601))) (node (node (lf 12684861581) (lf 8265096202707324796972) (lf 12684861581) (lf 12684861581)) (node (lf 57729259987013) (lf 1103500665089097736) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676909) (lf 7969885227341442498568) (lf 15906676909) (lf 15906676909)) (lf 3391869)) (node (node (lf 57727649128457) (lf 15301640244) (lf 57727649128457) (lf 57727649128457)) (node (lf 14966972615) (lf 1130522263792844822) (lf 14966972615) (lf 14966972615)) (node (lf 136905708437720) (lf 855765300040679444) (lf 136905708437720) (lf 136905708437720)) (lf 105562176667712)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154362794070) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351139264859291660) (lf 116560447045686) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 48933972254741) (lf 138003205521440) (lf 48933972254741) (lf 48933972254741)) (node (lf 1810621) (lf 101165136936982) (lf 1810621) (lf 1810621))) (node (node (lf 253963) (lf 9150485866255372320796) (lf 253963) (lf 253963)) (node (lf 100617327796375) (lf 981894677043822664) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101304989) (lf 107764488560708) (lf 15101304989) (lf 15101304989)) (node (lf 3440941) (lf 11006705744) (lf 3440941) (lf 3440941))) (node (node (lf 10671546515) (lf 1035937872303685672) (lf 10671546515) (lf 10671546515)) (node (lf 14161600707) (lf 136354072559706) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 675614716265152520) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244383) (lf 12348883024) (lf 3244383) (lf 3244383))) (node (node (lf 10625612834976808796176) (lf 136350985551916) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 119310502125765) (lf 1103490769752735756) (lf 119310502125765) (lf 119310502125765)) (node (lf 1007667) (lf 7453151215494289850380) (lf 1007667) (lf 1007667)) (lf 125351036780555))) (node (node (node (lf 1409392645) (lf 15033171979) (lf 1409392645) (lf 1409392645)) (node (lf 3154468903) (lf 136351656640566) (lf 3154468903) (lf 3154468903)) (node (lf 52232775721031) (lf 138001998184518) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227913) (lf 891803990382395424) (lf 3227913) (lf 3227913))) (node (node (lf 2214731789) (lf 8486511165991677591580) (lf 2214731789) (lf 2214731789)) (node (lf 1414197357163462698) (lf 1117009263874195540) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 122610177917086) (lf 1130525565012131902) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522871) (lf 8191210143922015158310) (lf 3522871) (lf 3522871))) (node (node (lf 118757323341960) (lf 1026943867054456872) (lf 118757323341960) (lf 118757323341960)) (node (lf 125908377182341) (lf 136354877866086) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870067985174806694) (lf 999889286357303304) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539303) (lf 7969885260326791331908) (lf 3539303) (lf 3539303))) (node (node (lf 125905692565667) (lf 1008916274136809524) (lf 125905692565667) (lf 125905692565667)) (node (lf 14631420107) (lf 1130496974890811412) (lf 14631420107) (lf 14631420107)) (node (lf 1859795) (lf 7305658327697637818380) (lf 1859795) (lf 1859795)) (lf 105557411659787))) (node (node (node (lf 319495) (lf 85767678656540) (lf 319495) (lf 319495)) (node (lf 105564995944592) (lf 136351925076026) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332287332425) (lf 101166210834470) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178773) (lf 104460584468512) (lf 3178773) (lf 3178773))) (node (node (lf 3422740499) (lf 981879282806915112) (lf 3422740499) (lf 3422740499)) (node (lf 96111964126363120197550110) (lf 126458065109076) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913040483) (lf 134703731048522) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 909820590197129258) (lf 3162439) (lf 3162439))) (node (node (lf 119857371906194) (lf 9150404810258172526636) (lf 119857371906194) (lf 119857371906194)) (node (lf 98531217821735768159698950) (lf 1130496974085505032) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 58830516477995) (lf 999900281473581064) (lf 58830516477995) (lf 58830516477995)) (node (lf 3506547) (lf 999907975907491910) (lf 3506547) (lf 3506547))) (node (node (lf 88859811120682653817520134) (lf 136347495612468) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465223) (lf 1103473178237517846) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 76972793921548) (lf 7986798647) (lf 7986798647)) (lf 954863185621057590))) (node (node (node (lf 106507) (lf 7379517370382741323804) (lf 106507) (lf 106507)) (node (lf 34638307581975) (lf 9150611986836148224064) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 1130514568553513002) (lf 1794139) (lf 1794139)) (node (lf 3277089) (lf 999892586771234858) (lf 3277089) (lf 3277089))) (node (node (lf 10182836931262867980292) (lf 954863182198259752) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 175926222913568) (lf 1117018059967332438) (lf 175926222913568) (lf 175926222913568)) (node (lf 13134604255219359170628) (lf 138003608305758) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3375445) (lf 1071961177267748926) (lf 3375445) (lf 3375445))) (node (node (lf 2214846487) (lf 1008900880974135340) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453641) (lf 134699302060040) (lf 44535120453641) (lf 44535120453641)) (node (lf 1648378493627121710) (lf 972852292208951304) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 3506557)) (node (node (lf 1400875) (lf 16643981364) (lf 1400875) (lf 1400875)) (node (lf 5436465225) (lf 137998776467478) (lf 5436465225) (lf 5436465225)) (node (lf 2056315) (lf 882786897804951572) (lf 2056315) (lf 2056315)) (lf 954873081225707592)))) (node (node (node (node (lf 1597573) (lf 136348502523990) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 8412697182392592056374) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308436063486509076) (lf 16845176864) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3195139) (lf 82470352060438) (lf 3195139) (lf 3195139))) (node (node (lf 647199) (lf 9150539909450900865052) (lf 647199) (lf 647199)) (node (lf 9076653869361651925158) (lf 9150593976835685220424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034775) (lf 138002266783818) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178801) (lf 828755801064947750) (lf 3178801) (lf 3178801))) (node (node (lf 819742003734659206) (lf 1008922871206674472) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8338874188302428700867) (lf 125359358771296) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563297027211302) (lf 101164196823048) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440993) (lf 7453367415764194721854) (lf 3440993) (lf 3440993))) (node (node (lf 1335331) (lf 1026920777309929524) (lf 1335331) (lf 1335331)) (node (lf 118760746303684) (lf 137998105182220) (lf 118760746303684) (lf 118760746303684)) (node (lf 111830139851395718072385586) (lf 666609717644263436) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 327691))) (node (node (node (lf 11074084997) (lf 15301640203) (lf 11074084997) (lf 11074084997)) (node (lf 7449468967) (lf 900822187169611834) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 134704671260760) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178765) (lf 909820588183601184) (lf 3178765) (lf 3178765))) (node (node (lf 5435957257) (lf 1026906484061798428) (lf 5435957257) (lf 5435957257)) (node (lf 9224227824150620029098) (lf 9150566961834990714964) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332689952801) (lf 1103492972534120516) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506491) (lf 8191246172719034187814) (lf 3506491) (lf 3506491))) (node (node (lf 118759605043336) (lf 15301640232) (lf 118759605043336) (lf 118759605043336)) (node (lf 8412670170696942895236) (lf 1103458883646619656) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755017) (lf 747672310303211528) (lf 66527500755017) (lf 66527500755017)) (node (lf 3441003) (lf 107759119499332) (lf 3441003) (lf 3441003))) (node (node (lf 1026915284114751620) (lf 13422362676) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7315529803) (lf 1103490770289606676) (lf 7315529803) (lf 7315529803)) (node (lf 991349) (lf 8191120057635816423436) (lf 991349) (lf 991349)) (lf 9060401204))) (node (node (node (lf 1368199) (lf 1116978477548240924) (lf 1368199) (lf 1368199)) (node (lf 3959873587) (lf 109964048269376) (lf 3959873587) (lf 3959873587)) (node (lf 12691792317210438565960) (lf 1130514568285077542) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3211543) (lf 6979977248) (lf 3211543) (lf 3211543))) (node (node (lf 12013707411) (lf 11543085096) (lf 12013707411) (lf 12013707411)) (node (lf 106115691372703) (lf 1008926169741606998) (lf 106115691372703) (lf 106115691372703)) (node (lf 6913024035) (lf 1130525565817438282) (lf 6913024035) (lf 6913024035)) (node (lf 3342663) (lf 101166881570864) (lf 3342663) (lf 3342663))) (node (node (lf 1286173) (lf 864785693569187884) (lf 1286173) (lf 1286173)) (node (lf 927851487757353094) (lf 1130507969201946632) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315742821) (lf 8191210127429340741640) (lf 7315742821) (lf 7315742821)) (node (lf 3424633) (lf 999910174930747466) (lf 3424633) (lf 3424633))) (node (node (lf 100066766635142) (lf 1117012562409111604) (lf 100066766635142) (lf 100066766635142)) (node (lf 6375989323) (lf 134702523662358) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 81370840039444) (lf 16577781943) (lf 16577781943)) (lf 1008906381149601846))) (node (node (node (lf 1946296333) (lf 8412535038512355262492) (lf 1946296333) (lf 1946296333)) (node (lf 11437512780695877238806) (lf 12885770304) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558312547387064394) (lf 134701583761450) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3260711) (lf 104465954013246) (lf 3260711) (lf 3260711))) (node (node (lf 117108525670547) (lf 1035927976698888232) (lf 117108525670547) (lf 117108525670547)) (node (lf 869299194305118384) (lf 136347495776342) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 130307497435301) (lf 7010393326728413020168) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490133) (lf 972885284000301124) (lf 3490133) (lf 3490133))) (node (node (lf 6375596055) (lf 119858310889516) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852101) (lf 1130484879725854732) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040960177) (lf 972852293282758664) (lf 16040960177) (lf 16040960177)) (lf 864776894657298443)) (node (node (lf 90067113590792198824411146) (lf 7379562420672666271798) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839167571) (lf 137999849668640) (lf 5839167571) (lf 5839167571)) (node (lf 2056411) (lf 909808493958610964) (lf 2056411) (lf 2056411)) (lf 1035937874518523976))))))
set_option maxRecDepth 524288 in
private def p30361 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41bc51d82cf060618242ff86011756056c0b98bd50c1641bc51d82cf0606422e022822301192eae05381c51756006c0a08bd5119205845c18223011141e60e2819b0c1641bc51d82cf060642045ea419b8c1641bc51d82cf0606212413b819b1fd2009c0ef9081184531962f388478c0a1d743b8876e833709dc424860b0c1217fc300819b02e623240ad802703be2ed40b08b8e8337061c05381c50bfe18040cd815b0036022a0cdc277108e212c305906f14760b3c180817902be41e45da8c6518d203440998b550176065c0cd86752066044283cc27704be182c8378a3b059e0c0c12183011092168c2d886071fe627d42e2826d0d560abc59c87510d0e07c42a39078a1131aac843c7510d0d421683d8849146a07145e8827717fe3fcc5fe501381e62b6a678c01b007612960b9815a85ab41ec2ff860101ba056c7f4818719e1066e2ff82d5162a127c2529013033533c6305906f14760b3c18086090bfe040c1578131099a2c5456d8b3916022ca4227849f19e1319630484cd17b22ffc6348c65087212f457650838c1604b4180462d8c5a1bfa7dbcfb7098941ee83d8f8ca0fb182c30480a720fa095a83dd07b146942062ff860102ba05643058609004e006c06e907d037541fe25e8439093a1334576507d844605ca386c7710e1941ee12f89f50b8a17dc15a86b90ef61a9413689f4a0f3140c59846cb8d961ae23afc7610ebd41de32980a2a0eb07145f0507385520c0237cc7710df141c62e2825d04dd41be176906f1f1928ee3008a3b20df28d41688a7ea0db0974136506b8c02081a834c18505d518a63148604838b060c0e250658bfe180483250678bfe1804018803317262eec832c0dd02d6056a831c6070b11414e1f183df20a5418606e900ea0bf180482f46318b8a18c282fc2eb05520b9a82ecc0f02ee2f9a318c25d0c61416e0ba8c0102ee07145ed468b8ed21a2a82cc5ff18ee3eb463a50578eb219f282ac6750c6f1d6431b503d80ae07a481e505398be3eb462e505180aa028c8188114a09f0314051504d8ef61ae2825c0c1017a2d32821c5c504da3f8c2f3503d8066019a802c76b0c813fee7fd824a9f03167c3028f810ea51c9627a859f200a1c92817c04501111a363b5868ca05b40bc33e467b80ae410a313c3ef2079189636f80a30c4e195230ec67b0d02187431286330dba40b2824c64f014540b6816806aa08f028c1a9864f208b1d6436c504383420752820c5ff076d40fe185843f06ad40f62ff84b6a077009c10550398cc2043a81bc067000a043a81ad0310145188e31180a2a0671d6433050318cc240be3ac864e8c47188c32846a38c4a1a8a816c00906a540ae3b4865ca053019c7fcc0a31ff218ca619c05f050e077a5a8cc3316a20dc461b502785da065a812d01d0ce1188e3118663021d401e803867aa0471da433d50218c16181c3008229045a407e0d2820aa03b1da436b501b8ed6193280cc61d202f19c40cc5015832e404e0518ff90ce1404630085ff02b1403e0c28fe8a01b198c3a5867ea017043c03390098cba401e3b486328cb31dac32c50058ef61d4a801c6250d01400634080a30c4a194a0e2c6010bfe3ff20dec1bd003a07127ffc1a103a53ff6071815c849309247fdc0a30d3e3fe63b4864a99c317fc1f183df19ab33547d68ce09fef3fcc6264ff5814e0baa7f9c1a303bd3fc630385809fdf018418683629fdb007c7f5c02b03751db63b686049fd318042ff815c9f9f11544bd46b7815e0b9a317c62f0d6d18c615a86b90c621a9413641af9f9e1ae20d6c1ad035e16f2706c1cf1c193f9e2e384670bdd18b631687649fcb173c29f85e49fc71d74353c7710d4d3f862ee8fdf8b8e0ab42f84fdd8baa0d342214fd38bba171c15685f2898f18142638fd30edd3f6e390862d0da20bca7eccf9700591b2e31886cb05e51ac63bd86b09faf11cc7df4fd58c2616027e9c7710e393f460c982f29f9f1dec3524fcd84de3e663028f990d5117a62df85e89f970fe42614fc984b6073c13d47558eaa167a7e3c66b0df71d8437d470b8e161dec3344fc585f6161a7e1c6f71f831dec3854fbf8b8e17ba381c77b0e053ef63b086a89f7709540584fb98bca130c7dbc75f0ec21c7a7dac5c90a02184c2154fb38b8611341ff84189f63006c014833a9f5f06941024fad87d20c541dd4fab9f5635dc1ba8d6e9f573e946bd83791ad93ea6125867b0ed21a7a257c3ef031612ba7d3c2c70c313e961c583731ae50d7e030835e80030024002800107ae0dcc21d835102223e8e36d8fa18e96198a7cfc0ad00593e762e084fb1f3718143948f998ec21dca7cbc1a7035216f27cac06107d20d7a7c9c5811f230fcc0584f8f805204222fac5c70be93e363008a549f17016c06580749f131b5c7b7c7690dd912c630484d2895b12c405784ac8c571814178876f0ee21b32314c7730c561aa43b786290eba3dba7c3c5fb075a15847c2c4791f0718143858f818ef61db27bfc5bf0bce13d43ae87278ee21c9a7bec5fb0ad23dee10a8f798c0a1a643a887749eef17ec1d6847e9eeb03ac0ab4f738b7e152c22e85ea881716fc2e985e888131024205802c9ee316fc7b7c5e90b2209b27b6c5fb093e100c23c4f6b88a20fe41c94a059ed6281422e8a189ed7114c22a8a069ed3073c0f845e58b7e17921c9c34d0725) (ReplayFast.packedGroup 6 0x5d402985ff0b6a16a4325864f0ca21da43ac874b0c6619c4330806700d2043c06880d7094a42a40cc8a2105420ab44f08b170b8a09bc7f18f72894b2e248328bae83f3057c16a863102ea014c03e80b50c8208340fc80a30c961da433890a5034612940dd4641816a19fc0f38653030a05d405780ab00a6020c84a86430c820da43ac876b0cc2193408980a3087e08e411d8cad197614ac1b2467f85aa079c3298187030a05d405380530bfe180465b8c1b18fa02ec03c82390cfe028c325864f0ed21d6431f86710cc232e408782ed05de033c00280d1191e056c5e4825702be41941068083174919fe0c385ff186e337c7d68cd107ae33a20f3c1c7030e09cc0f38c690cfe311261bc0af07ba0f846688cf9184714ac2be41e7838e18040f38be1189e082c0d28c2297c3071c6178be1030a316c84e817500a601e411c80a30c961da43198c6b00d20e3c6304c2f806200cc5c790651769309e0298035071201a25f0c5ff20a5079e05785ff03ce2e4e1ef83e707c633842be852b076e331a5c1c0bb017e304a0f3c1e70db21d643278273030a05d4029867f170630bc5fe8079047202ec0514b5185de093a0f3c2730ca602ac0f38ff3015e014c03185ff18763eb41dd8c37060e0c3c21f8b5106a12e0e16a8b8283cf0b54139863103ce15545c1cc270cff02ac7f941e784e6194c055805303ce142c81f867f0a563fcc61b467f84e602ac7fb41e7815e02ac0f3857d03463132329c1c5030e2fcc853818517c2071c5ec82d517b608e45e880bb02ea014c03c80a30ca61c643a6864b0ed21bb40558bd503460784285857917f214ac5fb8be517d60df41d5c4bf07f5071e3188187030a07140ba80530bfe16d42d48601038e0a9c5c9867f17a22f845f980bb047a429c62590ab204e028c5c1864b0c9a00c43b4876b0c7e187c5ea909717b606841d5815b02be020c0fd89fc989707140c2867f17c208f45e880bb172616d42d481c7054e014c305830317ba07a417787d3216119fe0318c4b0cfe30a605d904b180519fe6258b93038a06142da85a9038e0a9c318818702ea02bc029900b03d2323c6018c290cfe1d2c85490aea0172e4c0ba907d047a1a0602990370e321a040e98011000e402a81bc0530c76199481b4c4b98962e4c0e281850b6a16a40e382a7120540b681681d8a0fb2e4c0e281850b6a16a40e382a7030e014c2ff9067181232dc05d80670c721d2c8548a20989707b483e8b93038a06142da85a9038e0a9c318818702ea02bc0298c4b0cfe1d2c8578187183e42a467b50af8bfe2882854c6770cc605d402985ff0c02043c08980cf093e056c0af81989897312c84b8c80a0fb02ec60f4cb982ea014c2ff8601021e065c06790a89727061483e8277172607b465c507d830a0714029860b17a22f8405d823d215e0c0c83e81e905de1fd4858c1c517a206145f082ef030e2fcc85381750146192c3b4869f049d42be0e29027170600c40c38bf3214e06145f0823d17a202ec0ba80532156028c326876b0c3e192c3b486710c6618fc31880a70bfe180403381c90756056c0af819701060bb4856c20d04ad0eae0e280af0bfe00a406783bb002e0eac5f35027838a061c5f990a7030a2f8411e8bd1017605d402990ab0146192c3b4867120ca2f548138baaa15701e403b8bdb21422e0a853c5ff07be0f8c5f38fad17c92e4e0c280530bfe180413b9067181202ec03386330c6a1da43b5864b0cba19048538099046208dc6428c7320d64284105820d1726009c04190a982be056a853c185181202ec0c38cb702ea014c2ff90a717760344088843f195a3eb4657807b07be028a853c185181202ec0c38cb702ea02bc0299065172601dc05183df208232ba83ecc8504ee2f72813c15f038a05d45ea8bd1204e41f2852c175014e182c303822b17fa409c12b467f846e068403c86510cfe028c0ed850b0ae615f46708cf8a1471804834501b802e028c80d861e98531804614901f18dd425e0d290968dbf1b2436f50a18c020874103509f834a06ea7b7c0a307f63dbc325509d81762ffa84dc0d1038a2f6284cc5ff0c02043c067815aa12f180410d82089867068c619509580a602d404180690c6e190a849c403093e11ea848c6012119423e02f8ff2a11b061417341ff80f207fa35cc60b0c1217fc3008257014e03240ac86a99fd203740b94687848e0bda252c60b0c1217fc300801b0092011425242d58c020b52318c60114aa27d42e2825d04da18c42fb89430336018c842860114aa0aa453f89f5055a2ce412e85c5038a182c30386af0d4a1aa436a877b0ec21d9c35c86cf056e0bdc0fb824303de091c2f58995089208a483281368c6317dc4a1819b00c642143008a55055229fc4fa82ad167218c40e285b50b52423415381c704ba171442485ff162a168c2d8860705de09b435786ab0daa1d44380868703e2152c2a0854715562cd459881dd0a061404190804d06620cb456d802d0802037420c8449026d42362fb82cf0c6142160e285b50b5204d483082a08d771dc435d507f80a602ec0bb8197021e41ee8198674a0f31124266506f8c1217fc26984ac8d23182483f46478d221c64323502f8192088c12b4f8d821e00441004bab8192088c8174a3b8ebe1b3a16ac1ab0415066e4a1907b1f1a0b548428a35038a066c83c80a70c16)) (q (ReplayFast.packedGroup 6 0xc2c1ba904698470fc46114c2980b600fc03a453787de14da601c3d5209d2fe61ea80a3018a030c6014bf788de134a5dbccd90186303a5d2ccb1018630225c1c0d7169a030c5b646318c6208e411b8c5a8c6318c463943b1875a129206bc3b11706035c30082eb050e180406b83b105d6018c8424b8fa122428c17d82a29707418c1d880d70b6a16a430082e705d60bec0e282a28c9b014c05180530c9e1d64330864c8ed70f841ea8cec8c4f0834125461f8c3e2fe2312cc8918de155464843b18762418a0fec1fd171e31ba1d8c3b11fe1187e2aa8bda8763035c30586090bfe18045c183b1196240440ae802101ba187c83a906700a60f4c1f683f307e232bc65b8cad061640da1d8c6250c4e18941d880d70b6a16a464180611f7612940e282a68c4f017c06b8ff71f76094c35c4625876217fc313862520fa071461d8bea8c4f0fcc32083f107a602b45c180d700a617fc300909b00f208e40e2815d01462f94067864f0eb21984087876b04ee3172312c3f307da0ec42ff862519be071461d8be68c4b189c16a83f30c820f4c0568b8301ae014c2ff8601038a057401380cf03c2142c65c86250db608e43a58c7d17b6198c829462787e619041f683d31706035c2ff86010c4e317c84b8cdf047a01e45d2462787e619041e980d70bfe18040e2815d004e082c31382390c6308f46274627861601ec1bb8b8300a61894051864f0eb21b645fb835087632e0c06b860b0c1217fc30083b1196240440ae802101ba187c83a90670c62014c1e983ed07e60fc46578cb720b232b21d8cb8301ae182c30485ff0c020ec4808815d0042037430fd09d01610ec61f9864107e20fb41e980ad0c4e08e403c80530146193c3ac86610762187c3b5c0d700a617fc30081c502ba2f9401380cf0c9b30a4087461f81ae014c2ff860120fe337c0e2815d17ce033c82943b18c4e01e411c83f30c820f4c02980a30c9a1dac30f83f107da2edc03c863101ae014c2ff860118ba331c0ae81a10762033c06e801700662f025dbc3f30c820fb41e980d70bfe180483f8cdf18be2e960e2815d17ce033c13b8ba48c4f035c30586090bfe180467c862705aa31e45da901102ba03745db8ff7213b03240b94bb7838a2f6c2ff860101ae057406e8bb7006618c402983ed07e60fc484b8c7d213641661d8903786ee10fc0348351183f4074319462799f2035c84e8c830afa01841a2850b206e416463c8c4f190201ec1ea823d071e189c3208c1ea13b0fb483f909699f302d405f8cf8a137035c2ff8601207631d284bc0d70bfe180463b903ba076057283fc3ad0c6119060be8181038a2fca312c05300f6189465c44a58c821292625cc8f087e2f725dac3d307ae0f6c1ea8c4b18462ed283ec3f319d141ee83d819ca0d717fc3008a4ca0a710fc088504184a202325ffcbff181140b681680a29fff08dc7ff4cf78dda0fea60fc0530146192c3b486ed207207b467b83ab183d40e602980a30c961da4319806b000e19fa81bc601040e31a612980b097ef2fdc2898c69087e2f625fbccf7087e2fda818c0a320620442813c0a30c96193c3b487590c661b64034800906a1402e0648ff69f130f5c2be850b1f1140062ff83ba9f130d547c483fa9fef017c0584cf9973e428463c4c838b6216a46414c5180a63142670c2770d01335666a8cc719970f546654cd587ba0f5c66c4cd18e321d342bc4cb987aa014c1858cb89977014c65cc37706a531ae63580a2990714cc2be4c6b8c9e18dc0354c619846332a628c00900d1195632a80a2989b2fe41f08be6989717fc66a4c3b887e2b9a617c053022130a613981de97ff08e46004be18bfe1bc437a87590d921b6432a835301460c1c1858239077631da5e4c4bf1edd2ed68208cc6974b10fc8284b938c96028a5c7c1fd046631ca523c5ff07be0f8c6578fad19591b16362823f0482316a362cc6d047a32ea33fd00103a9194e25c83fa8c8317fc30090af05a22932252c5ff14dd0b66128830283cf18dc35041c78a1615f206bc175015e17fc2da85a90c0207140c28187038e194c0f380d7054e427462d8c6917fe30bc5f08c4f20d6082c10680270056056c1dd815f18be01ec16c82ef215e314485490a10e962e3c322808285b330bc84e819720fe19dc84d874b176a19148328083171d035e3298187015e17fc16a867f03f22e4c06b41f98c1201e403d8c0120b210fc2678c79097e206206bc67f05aa079c3298187030a05d402981f918e6300405d82d90146193c06b8759000a40e216cc2d5180202bc3048241190615f429584cf18f231d425f843f15e1035e32982d5180202ec0c28c730cfe079c0ba80a700a617fc300864b0c9e1da43ac863f0ce219840878cb9019e0bb4177815b18de057c12b80d7041a020a0fccb8303ce194c0c2817500a607e40029067021e08e481a41f9970619fc0f38653030a05d405780ab00a617fc30081f902b6009c01480cf0776043c331874b0ca21b6c0518239047607846578cbb0a1614ac81f8cac83f3018c0fc8c29030a07e40fe815f0cfe079c318817500a6028c32880d70e961904362820f03f60b6464241fd847208bc64241f982be19fc3298631030e06140ba80af00a6182430081f91706035c0518239047607f46048cbb0afa14ac2678cb1195a12fc21f8a4681af079c3298185038a) (ReplayFast.packedGroup 6 0x194421a45ef982e10e48378c1a8aaf017c1e980b0894b40440af81b50c160c0c16a81fd01460ebc0be805500f6129406082ef202912963058609202205cc06385ff0c020574067802700f606d416a81fd038a323425286250d2241bc64744a580be308c05881df190e0fcc1398c4b1916030c82843af80f606d416a81fd0c160c0c0e28bd117ba0bbc25283af07ba31346118be4894b0b5402c87f117ca308c30f40a380f6071406b8b5920962d245a6805502fa0bbc2ab8b4501a217bc0c38b7507be028c325864f0ed21d643388661033a043c0888273093e12922f7c0d7038a2d2402a807b0bfe40440af81970cee1d2c32880a307a60f7c25b8b748aaf035c5ab8b590c16181c8328b410452083c4b144a7836a071406b8bd9094e41d45af8caf18b630246428177025a01ec0608231177603440998cb50aae40440c38cb7148e168e21c90308aaf32d46048c5b046205dc5ec855382be32c4060807b1806130480c864a894f07145ec81b501ae129c5b48c5f191241746078be7025a09dc06082ef17860c7c099865d19ba1da4338819d09823362253c1b5038a16d42d482a70c160c0c25283ad033510d603d8bf90146322c0608c12875f07145e88bdd02f2030417780a30c961da4338819d032e2fbc25e815f17e6061c808431f81a2043a0dac1b5063e32bc649907501ae2d7c33e805f019604b45dd80d1026632d403a8369181205dc02a8cb1174a0f5426083af03be009c7f88fe9184602bc0c38cad196e10fc7c443af80aa09cc087865d0ed233da18fc1b505aa017c0e2860b0b6a16a4303843506020a8435c819b1fe6077c0f2822b063e0074013850b20ca032403a8fe902720da40578175030e0e6c64f819b094a01ec1d784a700aa301c6518c9b1952030c5f083aa894f07145f58bd117e62f9406183ab00b22f8221ac1b500be10d40ef80271fd2066c18f801d014e04cc096802b1fe63fc430485b30b4610b402f80750b62181c611839f0a060d0218fc1b505aa035c5b48b57063e15545bd4435836a0b540e28273086a04b4253905d18ee2f9c5e1823900aa034408786630e9619440e28be700aa0b5463b807920ba2edc66c8bb50145129e3038581086a19f40da805f019604cc30484d300f60aa409685a30b6610b403a836904e607142ff85b10c0e308c5c1839f095a19042fb8557094e40bc28185ef015e154c6228bfd0d2231022fbc5ff038a10d40da8133095a0ab416a823917fe2f6c6408c7b18fa1b5c25e8439125a150457744a78bfe182426981c50b66308c2568b8300f6168c21685b10c0e155c81785030bde02bc2be850b0aa601541a083070bee1d643278717014618c460b8c13183610e425d84a68c6317fc2568c231706030c6308ce919ca10fc25e84a7875a129a2fbc0550db219841a9810f01a22f022a9cbeb17a2030c2a945ef8bfe18040ae857780520d022abc1c50c1618240b98b89202202bc2a98055206a42622a9c5ff0c12134c2568beb17a22fbc5f98be5097a016421b8f88886b09cc0da82d5038a035c5b48b4d16922d5c03d817900aa08e418f8b7b07c2155415486b9041a15dc3a4874f0eb21b2433086931f190c7e06b8b4d02f201ec16a805f0bfe18046118b6d0a1615f40f080af004e057213cc0d716b906d60da8caf01ae2d7c30586090bfe180413c90a10416009c0ad8173025a324a13cc07b181241d40bb8c5b038a2f642da85a9054e066c3188c730aa6155c6588ba507aa028c32787590cc2324c0bb80d716be2cf42fb812d02662eec65a80d1021e044413a8279086a3e020dac1c50b6a16a41538b550336182c30485ff0c020c7c0e285b50b520a9c0da86c50c1617bc180876a8cfb00f433e476b98f2066a33ec60b0c1217fc3008cf08bdf2d54099812d0b5217bc63a80cb198d17be305860902e640440ba819b038a182c30485ff0c022e240b9815b019e17bc62f8c0f17ce2f0c5cd827702c222122f7cbd900f6187c3b580a30c9e1d64330810f04ee313c2aa8c6c836b07142da85a9054e2d540cd860b0c1217fc30081b5063f4284105802702b605cc841812d18f106d60e285b50b520a9c5aa80cb00b62f640cd860b0b62181c2d986310cfa01e460081b50bde0c0412b84a50456419401d813900ea0e745cf839b063e19046418f9f07a6033c5ea8c91021e198c3a5865101460eb45db4c9184ee31622f7cb550b4616a40998c910bde0ac2648cb55026604b40e28bd905da324462f905d181e2edc5f38cd91786337413b80d1098241ec0874c9196aa032c6488cc780764102648c67d0336182c303822b192207ec1d6906a992317fc1d6897e980307142da85a9054e066c3058c01060231e61d88c9e98032d542d48133180231d67df82b097b3015402b8bd8980300fc7c585a30b62181c84080af19060e641288501037919f60e28c77189e300482d8bdb18f201ec02b827707aa030c051864f0eb2198433e810f00ae033c0088fe903b602bc0e34b558336071406b85ff16aa2da45a48277075a2882637c02b068131760d181c0837f068c0df4c3b814e02a425b4b9f8bfe11bc2564b89973e304c05c8b88973f030c05b8b9e97070f7466546d798460b546008c7919aa320463a80c306ea016418583530dae1da437683fb098204cc63d4b6d81ae2d5c5c18b6d16ca2de411c83d500b2))) (q (q (ReplayFast.packedGroup 6 0x1bec20d4c818ebe106c2c785e898f71394271802c98f3101c2464c7585861862639c465099531b6081842c98c303cc0b34c5f8d3a085a62dc44f183d313e36c865c989b19ac337875f189718142c585e8988b211c2f24c4184a2161261bc25d056d30be03d8079180d307e42385e8981330243354c1b80ee305e0c9816498271904607c70f18131d7c2f44c0789b2156a601c40108fd300602b86dd208a400c5ffd049001a07521f0c07b07c21c1a5fec01b03752fe6186839706bd19ce0cb867301052fce023808a97df01240e04beb86a6307c035473580aa10fc39a8fa302292f9e01b8055016e2f9418f902b0c7d2f960b0808297c308cc17782d697bb17240e04bd9806a02f40f7838900d52f5624b817297a300d41b883531787307c0344bc18306038c0aa4bbb890e3dd25dbc46f09a12ed6041867303312ebe0be8277021d080611b81a104012e96023808c8aff15fc30c40e181c20f641f18f4481c33d6c1eb8f4881bf00a406f80e105aa2e7e29085270b792e6e30a85809727126430c431786320c5c2de4b8fa00e07525c4c31306752e0e21a821496f70f643834b7980ba062405842fd85fa18625bac38d00d22dc631e869307f52db6815901696d308ec8244b658032022a5afc04301152d76064908a96b306347c84b5786120d4206dc0db023d2d56026833a8ce740143394b5183aa00541a94b4d85360a542de4b4987de0b525a2c65901f12d061868b3d87de0d7a532c65d148f1b241e7496384da1a9c36682f08fe313040cc40179f42005a3bdc30d06bd1de6186833a8eef171c30c47758c2a16223b9c2310a221dc67d481d48edf10fc08a476b8e0e405a3b4c30d05a91d8601181ba8eb30114045436187e20c341b047578c421a923aac30906a51d4e01d808a8ea30fc405846e98dd2167a3a7c0830c8618dc0334647861a0cfa100c0830c8e08023a6c6050da60bca189c313062216f2112c045044a02323a5c27b0e8f1ac435247418cc61bfc26142a588020c8c20c429d853a16bc152464d80be193233fc0570cfd1cf602b902c8e77012c7c7461d80b218721d5c3d9075507e624e81f88e7308cc5a8473587be40fa398c07721290c7e0bb831e8e5705dc617472987ae32ea391c04903751c861c68fa480d7014c035406780a6019a034c05300d101b6029806c8ab717e42ad45598bf2156223ec5fb08f911e62fd847889ef170427b44f98b8213e20e9c05703a5080603c820086a701641a9408380ee020a1a8c05906a10d5e02c835686ab01641aa41d780ae075a0edc05703b5075602b81d483b3015c0ec411580aa0452088c0550221044e02a8112821f0154087426f8b8a09ba138c5c504e1107e2e1841e883b170c20e441b8b86106a136c5c504d9179e2df85e688ff17ec23f447b8bf611ea15bc5fd056d0ad62fe82b48bd716fc2f544198b86106227dc5c109f513ce2e084f289eb170427a47198ec21d52382c7610e091ad63b086b48e2f1d8439446618ee21982389c7590e711c263ac87088cb71d6432d47078ed22e4a30dc7690c351b563b487468da71b5436946c18daa1b02357c6d50d5d1a7636a869c8d131b54344466f8daa19ba37fc7230e411bd639187128dd31c8c38346e78e461bfa371c7230dd11b8639186e28cdb1c8c33646d98ea21d0236bc7510e691b263a886e68d8f1d4437046c58ea21caa310c77b0c411b0e3bd873c8d731dec39846998d921d3a349c6c90de91a4638c874c8cfb1c6439d46778e9619da302c7790c09198e3bb86048cc31dbc302465d8eea1812328c7730c09167e3ab859e8c431d4c2cf40178c42005a30dc61b002d193e02b8ffe8c97171483646418bf6424a318c5db1fcd140e2e4850283bf017c0ef41e380be078a0f0c05f03c1079602f81e4885b172c216448d8bfe12321b0c06106c1047e02e811e8a03172428045098b921422282c5c90a09141e2e485068867172c219442f8b9610ba215c5cb085510c62e5843080eb016c03a45f18b8e17c22f9c5c70be50afe30082be86c701841b1436580c20d920cdc3a9033518962ed8fbe8c3f0c547ca4607807e3e2a2fbc0d716e917be06b8b708b6b035c5b445a381ae2d922abc0d71691154e06b8b5e899b035c5bc44a7841a06ea252c217086b1aac1d8c7510d310ebe05e903c86cf3e0c7b642d580c20d9a0fed0330d8506d638c86c68337028c2da85a9038a2e3a051c0a3193e06d405185b50b520714150819b0c160bfc1d88c92814706d406b84a705aa07f4051907516be32bc6048c8500aa05dc096807b01822eec0688133196a0ebc0c38cb70bde168a1d7d075181206d46428caf02ee015416a81fd0aa64042051c60b036a0c0c0e280d70c12028c5b48c89181e2f9c09680c105de04cc66e83af030e337c2668439097a29921d7ccdd038a2f9c5e180d100aa303c82e901102be065c33a87590cc2044421c906f19bd028e0da84a705aa07f43058303014604b409983af00aa05f425281870bde10d45d78c171836034421c85f6886b1824266817d0aae030417784348bdf0f7c61b443580aa01ec2ff8601086a056c0af90148aaf32346478439097a2bc221ac05500be009c06781df04e610d408744a5836a182c18182d503fa028c1d7817d00aa18242ff8601202205740b980cf018e155c25285ef0bef044421ac6630e96) (ReplayFast.packedGroup 6 0x1841fc8e059e0a35f61b88efc9a6b109c23a4d2b81f2104c23a4b65814a2d92692d02b021d2fae2e48cde903f1174228881e97a3064423a4963815a00941da4849a1e61d7241ec56709f520be3fb8d509037018402d8d5106ea3562406c06100b634441ba8d0a8fff00540038bea8fbf018402e805b1a360dd468a41958f2620bc3ef90f8832306440ca87b90fa90656402847303291fee07681348ff315ac28047f786ee0e0c77c47ef8bba0aac2f847d580c2016c3e48f57071e35c23e4c37706ea36023c8c56f0c3106563dc81948f1b0ffc20c4195832a0644030805f00b635f47628f5306ee1fbc030805b0f190656030805b032a1e4c3c884510f1b0e943c641959fa6018402d83a50f920644030805b004a00643ea819506e60e341bf833d1ac51f56030805b0e421f540e787ff0bb61e523edc30917a11f26030805b074a06443e4806100be1fec2608e3700be01743fc843b1c091f26030805f00b60dcc1c68d3c83231ee40c8478ba13a09b20c8c7c9055e06443ed805f1d8a017471088210fae1f2405582ad0fde1e2c13b82e91e5d1fbe0f68f648fb7064441087db0fdd06563ea862503291fbe02e80611c36017c70787d71c46144c0f686250f311f7e3ef882f039e1e4a3edc7c9055e017c030882108763afc0c887d70f9202ac15687db0f1609dc1748f248fb7017c0308ebf03da3d5a3ebc06100ba016c6be8d19087635c213ac27512c51f260c887b900ba018402f8f191e123854758843b1f7e176c2ee881b0fb6073c3c847b9815a02ac25a411583b6403408a478f8f1e3b2475f850f1d951e3e3c78f570a223d623c7c5130a2e3d9a0c8c44908e611ac3fb82af0bda0ab4098878f03221f943e488210bb2018402f87950a66135440987cf107a21242e183ff04b61fba0c8c50b0322073c3ef87d70f721f6a3fbc0ab015a12d43fb85f10bb62084406834d1081203623988048fef018478447ef8abe17e47c047e38c32126419d47bf80c2017c1be81ed1d751df60f58d2a8e3f017c02d871f1c8a349a38fc05f00b634740f681ef1c651c7671c8d2503da398a35ac4930c310d2e13b8be685a739ac0f68d34832b073c3ff419180be016c0c887ff105e203440d87e307fe1764261871d0e3e1be4382841908860dbc1b88d428323018402f805d0fee1fe440b877d0fb61fbc3df85430bae096c71d8e111d82379c2618195032203441a5871f205a1ad4169827a8fef43e43fd87f70f731ee426150f980c2017c2a1834d1d811ee61ff871d0e3e1a9c3828fdd0faa1ee487bc25b04d943d62b785088f9320bc3f187c904b6130c38e90f38d4e09b23cac06100be43c23c7c06100be1e4c3c8878d0f1e0ffc261871d0e3e1be43828fb31fba0c9c3cc879521e31384299507f8c2241fa628c6390db60ddc628835097c305e45f0461d8c3a0752877c01f004a00ac204842e9c8b39140f48e3aa1db02a42be50eb861e0eea243c48702b943a60d681dea1cf0c742de50e589123eb2871c23703b543860638074a1bf0fb418e83b4a1bb197436c85588e231b643884f8f85823e3a385c70b02c9436e30082c10c3143562b290d489e7136427950d98b1e164484250d7892e133a86ac3250a8a13ca20ac599082a13e2869c4e10a01434629d84d70aca13cc867c3cb219b1b8c3964cd58a0614040268cd4a19715a4040865d0d920f42864c32d066a00b22bbc01b0aed431e2328cb0a18b011c04850c38b8a4262860c0ed04dd42fe3288fbd04d942f623585f2971f2e3c0354ecf9d9e372c1078ee2a1773ab485cc3bd1d4d42de1948e80a16b135c2e08f80a1670bac18050b18bb617c2857d031098942ae23885f28b3f167c854c6e70831429e2f490a5a0ca1d72851c26f0d5e1d9c2f450a189ea427636286aaa137096c1374ced99da181284ccf990c95425e3ae90958d4e192a849c4d909e932062df84590cc619443738c80a1230eb423c508b8802106a842c41b210709bc840c6af0e0141fe5ee822aa0fb197436284f2a0df1abc837507b9906194283accb5083141be3b385e6a0db06ac0f0506b984e4024087506792420c9448850658d4e09c20d8c1b1036616f282ec1a303c1416e0f78eb2a0b308f40c09048a0a712f42608d78a09f032410e808ca097061415e8154a08f0fc41b2504184360694104503f9b9600dc6f646cf8d9a1b3c353875f1ee140f626c84f8a06f0f041de8d92a06b16fc423840a97872f0c1a850318dfe198a816c055206140661079017834207fa80ac04d0059404627390078bbe16f27ffc3e50a1e0d4a7f9c18301c6047a7dac1851f530af41714fa5857a08227cacfbd0d9d3e3e16d8261057d3e3623885f49f17135c27a4f8987fe112c20d472589ae1c927adc4950c313d2624a842a9e8b17742f84cf981ba0552678c4070855118e2318cb099db19bc0b34ce98e2e1cfa672c56b0b11337e2b5861899bb171c1a1c2cb0ada186219cc339003e0d0a66cc04d06853356187833a99973efc2d58502998f1c0465dc25b196f1abc1364cb58dce198a658c491080e10b2657c55f185d32b62038430995311642f44ca3866210ca64fc65d0db2156a64dc5b70a061404026831106751b0e361869499231af47de9070991f113c642841a991b19b43314c8b8e3a130a644c3311f69321e12c826e990b1b9c3b285e89907)) (q (ReplayFast.packedGroup 6 0x65429a80610cb639240448e43036a07fc1118e2a83ff029400c808c836b01840198da7016a06d40ff8643010608342208e2a83ff01846d380b500be38dc0198626836b01846d3805d1c0e034402f8e37006602ac052802102be0554159868b1c9e05f411e8277175e19940da8e2b05ae0bb412b820d043607fc71e468b804202ac0aa82b3014a018417d904b1c7a42b40ffc05f00c238dc0d08237016a07fc34786278c6e019c0f68e5c811314d4030805d0cb6381c068805f1c6e06540558021075e08c4319868b20562ebc727868d02be02246d3904b02aa38f41599018811314d40ca865b00c21a340af805f1c6e0ebc31d86a3046207a405e80a50032189c044468d80c2017470380d100be38dc1d786350cb200cc1b480f908261ee41918e588cb71d841fc8195071e0e0c3468535017600cc1b48061004a00643c980d102ee066433a865b01f2104c19d8f388f27018402e8e1c8ec31a340ca853500ba018470c80d1017600cc1b4802500323d441c487bf1e6a019c19d863508262d12251c17701a202ec01980510c6618d431c902b0e0e196433b872b01f2066420984b909462f42346c1950a6a02ec052806100ba00640af81610ec238646e78177011208343468bab1d1d1a3601080ab02aa0acc02e80611c32017c75d8ee70d1a0ebc0f48ce10c663c84345904b202e3b423b0c53502be06541c7816100c22d946e8468d80c20084118823d046e3b948258ecc82df02ac0528021003205bc8068088888300643b04395814a0bf412b419580b6018402e8d150a6a0654690817701a2044481986751ada030c1fc819902be0584680805b00c2029400c8089041a11041ca8d448883016c030805d1a2a05dc06881110cbe1a3402f8d3d0156008411b81a103fe0acc0aa439580c2016c69880a50032087c044419580b601846b681950e4235ba0cac19508ca0da40128019067620320cac05b00c2354402e8d15103e35bc6908369004a00646b68d09097e0e542f6846b055a203419f879503290e5602d80611ada017468a881f1a42342425f844110660e54190880c872b0e542a587929a13018402d80ad015612d46b843958bca39141ca481f8872114422a819110652036030805b101a358c6b683811ae520366f88d6b06d635ea29ac80d0a6a018402d881f1a6a354240fc80d103e018402d8d090262342a6f8c3751d95342629a880d1a12207a689c0ab00423fa2684cd1300b60dbc6844d1380b604c46884d0982623422406cdf1071220346fc8d1300c237f26fcc53500c238826f8c80d0a6a207c0308ef9026237c26fbc56b21a520361be83710a6a207c0308e21026237da29ac81f06d2009400c85350676109c6fd805b06d2009400c833b084e203229ac0610a6a37e4030805b1eb2342a29ac5351a2704c440f47d78d5e09c229ac05b0fae14d46a9837d1e2d14d629a87d7220e016c24e83771a3e12fc267805b00ba381468947d780c23c1402d80610fae3542883c369103e44160128019084a0cea87ec5d10bd143e60c984c8903f14d424e806109a216d440f4fe38bce3f8c1375053817a07a41188707205a18cc00280668b6b018402d90ff1f5616d41b98d7a903f3d9c40f4e05887e205a40fc49d00c2017402d8d211ade414c68a8439102d16d6030805b1f5635fa29ac369103e16d487e90f906ee0dc41bd85351c0a3cea29ac5350b6a134a881c1a10cfd440684e84faa1ff0dec1be83771ec143e640f85350b6a43f41b4806121fe0e1c1c690f91e6943fe03083691e9a0e0c87c8f368cf708dc33d50fd8b6a14d440f836900c2016c87e8d6f1ada0dfc87c8d62a1fb016c1b490fd1aee0dac87c8d66a1fb016c1b4837306da359487cce0509a5403616181549c73415c0ea4e1b804a00642e585c9067d3816012801908520cea2dac81f0a6a381470d8e39026211941b5805b1a9e0da43dc419b833616d271cc81f1c0a016c71c4e1b9c0a43f440f4e05903e386c1c1832100c204c47024e1b8a6a207c1b48061026211943dc8e1a8faf01841bb838f1e151ee60128019067514d640f900d0a6a1ee40c8805b0fae04c469acd5906de353a3ebc3691a691ee60c8836900c204c469a8e208a6b403429a837d0f7114d629a80ad0156205c25a87d6a01b43fc40f90f9201a01840988e20a1ff207c87c90fd80c2016c0988d50a1f3018402d90fd21f235ba87ed00d00c243e479b83831e99403629a81911066403440f50fb8b2209ba87cc535032243e4419500da01a43e622a8816a01b0da401280190676109c030805b1ade3d9e7b3838d071e3d527b3cf4d07223d4240fc06100b6207c6858df91eb30e3c6fe481f903e37ee1bb8dfa9a1b119419d481f80b620364068d0c8a6b016c25c83f90a6a207c6864f538db641147d090490016044240fc4b9103d3b2e1b78d649d8b13642af84f49cd71384281481f8a6a207a722c6e10ec9207e1fc819100b6391440f8d769c8b016c1fc8e398262354a707c23d19c11ee61bd87b91ec914d629a8e0f07f2018471c8e45072204c47a64e458322207c03081311ea938e61bd837d0a6a383c1fc81311ec114d61fc85351bf70df47004535815a02ac03084b51bf514c629a85ab0a6138ce0bb8d829c1f0fe46f4805d00b604f41b4819108ea109c7074e219c360e241b88f0a9c373be41be8f009c1f) (ReplayFast.packedGroup 6 0x36e06d813c9a2f30dc0d7c1af0c9534360798f889a170c9c7d94d09889217ca681c0f3191f17446474d018e021abc84d4ced8372141a64fcfbd04dd317e2df85c3139531462fc8c9e989f0aa414e4c4d82720e7409a4c2f81e6107c607d08104e127264e389c917ff17045b24be58326058a5e8c3ff01112eee22b844b13692a4e22b845908962a4a412c8250976130460c4b658bf2157c5b24bb588362ebe2ce826e96cb136464f4b458b8603cc67649f3908e17aa4d2c5d1183d20e64f6855f13e520ce0c98164906317f42fc89a4905b116422589d6904b305425f8cee903f0ac4652481d8bf227d240dc453183d205e0c98274901f16fc626480d816e2ed2259c0bf0965202e306907e900302fc62847df864a43423e0c0c5049d1efe02b90588f7702ec0cc473582fe1cd206fc3f101bd1dce0f587728cbf157c32f47b986fa37c23d9c03717c90eae06183aa8e73030439c473180621cc20ffc18703fd0d260c383488f5b157c81e47a5831a0ba218fc055063d1e5e2ff860102b600a40ac80af077606140514487830e121a3cac03b21c11d4e0c38bba8d2f022c02387be811f023c34b807700f615b42b581bd1b5d1bae1db83b5080e0c3c21846978d2e023c03b80790ada15ac0de8da88d2f1d4c34b856d0f660e54102802b076a0fb41f485f90aba01ec03c853110861ee426d855a8dcb145c30e408f8d2e023c3728613099e03243d9856d0aba01ec03b80790ad61bac76a8ed31c7e12fc3d7879510591bae3d98395040a06943cb46e58ada0234022807b00f21f7c739408f8ea61a5c309808f01520edc1da802b003e0c3c18d856d0f5a02440b584310ea602442b581c30dc9023e309856d174a023c046801d003e01143df83b9040a1b96309855d00f215ac3728e771cea133c71384bf105a0ca440546e580f601dc1e786e50dd6052c826869d0ffe1e923d9c6130aba01ec03b80790f6615ac41c82170d2a1a6c7e086e3079e0c841948325101e20043dd883108d210ac20387c08fff01e461b47bf803e010c65683b88f77184c3dd47ad8152081401583b48d2f1d4c309855d00f601dc03c849d0f5a1ecc2b58839042e1a5c34a869b1f7a3f04371847d079e20941908329101e101c3df47ad8ea612742e2855d00f601dc03c85f90ada1f2c3ff8dbd101a0114048860518be1eb2406c07b00f239ca3ffc7cb0ada01ec03b83950ffe08140d28797019236ba3cbc07b00ee36bc2b5855d018e1e5a3ffc56d0f9615ac3ef81bd00ee01ec6d747df811a1f5600e82048f2f01ec03b80791cd21f543cb87950f111f5669981e91cf51f2e1f58489076d1f1e1f78bf88f5b184c2ae807b00ee15b42b587b1185e1d0c37186f5079e11f419083290f5a1ea420387c5820610c23d9c56d0f650596302866f02c91f0e2fd882a8f8301ec40e8f6d10491e9603b8079042e1e923dfc4310f7b03b413847bb88c2132a3dcc5c5189d0f3632e86c907991e5610b86c3185d1e4e130829e8ec317446078f6c8ea7184c2ae807b00ee15ac3e587c7185e1d0c37186f5079e0c943dd87530f8a1d843e18f6d0f811d86309855d0f9615ac3e38c2f0e861b8c03d8077079e0c943dd83290f7a0c8439f875f080e10ac22484670f9a43f43e0475380f60c8419487bd08c210ac1fe840708fe1f0a3a7c53d0ace3e2a342c7270d091c86013801b03811b468138003001e2f0a0ebc7ff03ad1a3e2dc85328d1b402403440db81b604fa30ec7ff0c391a2e0d090e28ce70124084465f865240f232dc495085919662ea85d1166d195e1bb81948c6b177c270852c8b6b16d47d546278b6a35ec3908d7e8b6b43fc7b3434380620d0a243c0eb090d14d602d80c71f2112ce1c684c107f5129e0638752894716f418983af89d200b21cac1ab04090d0e05a874e83ff0fac0e8c4890965072e2b682568393125c1a1416f846603147b7408984b63e02028c05d00b60144044816f1a2e01443ef416f80ba0ddc1be8e1e81f318cc033408388021062028c5b503920da401280191a1a14d404481ff0b6a020c0e4896300a202b405583f9102e10fc25a87d480a30da40128019067a03441b4805f00b60144012801902de01dc01b8d751a7e348c1ee830b02ee058405b833b0826119423580f90396195c815861b03a20c7a13ad031099105be13a805b1a060da48828e1b014a0064046816f0f210d262448156868f06ec28342758156417c051422584e63ed20e5c0d10e0e195c69541c98106203207bc161016e19ca06bc2fb05d1020e044837d06ee14d42da81ff00be196c34580831d8609d402880f706d20dc41bb862706fa035c05282251dd2088c1ca40f782ee02ec06883af03d208c431986372056408c395834d06922ffa041c37706fa09d46eb837d06ee017c761816100ee02ec019836900a2006401180f700ce072432f9005094e020a0e4c177017600cc068831f0e56072c0e483470692406a13ac37d06ee3a5a07bc16100ee05dc05d803301a2014431986350c72128c81586590cee08c411e831f01ee09d40cb468b86ee0df472f465b8b6a0da4882808906e20ddc1be8f3e8c4f386c66045b58b6a0222220c2f709921bfc36842d78bde186213cc2790c3107fe0ff805b1036354a0ffc08906fa0ddc78b41b582fe10fc0884195832a0e0c1c48f50832b3cd41c78f388113)))) (q (q (q (ReplayFast.packedGroup 6 0x157465a42ab84c23e3c16d85dd05560e5414f504b8ad615b44c747d58bf2323a245c5df0c023e3c24587d503622d94016503d85ea15ac2fc8c8f13dd40c605482570b0d409e12d85d70c41406e2af8563129540662a389289a0334047c4501787fe3816702909a951f113c22d8a8e9093170c83a440b9092102a806c3950f253eae1a38a649edf0f3c86684f89a5702047d54cbb88da3efa579c5cf15e50bd60a58cbb114232ec56d82f51a5632ec17a83a91ede17148064f6f938e17047b7500d8bf21584302869d12ea2b4c0408e8f1fa308647e1c5710486161a65dc14b1976232417a8d2b029632ec2fc8c8f1185391620b87ac991f15846474cbb85ea34ac17a8cbb1c8a262c07983a9132a02045988fab8b860ca44e483cf04de1b242cb865c9dcf0c6c87347d78fae1812722c3a9103a34ac4364cbb85ea34ac65d4d039cd614c431a908e9977340c17a8cbb0bf215840408b4494cb29941da4cbb875232ec4c74d45889e11645744d0385ea340c695cee7068f00ac00f834694cb02a45324d038752170c7b789ee9977170c7b74cb58bf2323e2e18fc2990332ec302498b8aca15a44c54a6584ae34aa45fc0811ef2085a436c5c3129a27ac2b48329010229921a3c31d061e0d1a0b2c94d0ad202040b2448388b2390a17ac2c30c020bd424187768e9b064c3a642f590da2b6c0a5886d114221b445f89ed139a298c64385c50bf20bd412c8561217d0bd62e285f90ac2181417a8aca94d711646a2486d829621b453588c9191e123c4fa80f319022ce2647cb2713ca03cc70d8d4494d721b40a58a6b0bf2170c45d848f196a17242b088750cba1b14647865f1181323e83c8e4494d729ac643c48f099d320683c8d4494d721b44f48b2b01e617e42e185610c0a1abc137859d191e2bc24ccc44f13a121b60a58fab029627b425c886d133127b612885889333232c2fc845910ea15844d285d1115921b62fc88bf10da170c4cc89ed135e158407986630dce3e2453549ed8bf232024ccc5f90b8626644fb80f30ac218143578c8705e9266622c8e4308b2064c2fc85c30ac2181433082750eba0fe420582f504ce098413487cf1a06266217ac66f0da6064c16182bf059e305c17a807d048608a2436c14b13da2ca42e185f90ac221b47e18b1c90db15842fc8fd110da3b447224fd18ac217e42e18fd12013181407987d69fa317e42e189e30abe3f0a4f6c14b13da3eae59c88c908b2390c4fa49ed8b86052c2fc8fab0ac227b47e188c093db15842fc85c313da3f0c53b49ed8ac217e42e189ed0c0a03cc3378be493db17e42e189ed10723f0e32e83290d8a1eb27d5c5f9117e052c22c8fab0ac2391443a4fab8bf23eac640c9b101e632027d5c1930586120c63a85a7057e0b3c2fc85c30ac218142c486d304860bd27b7ce8f1ecf15c42c04e458b8618a2640c561190122fe72288be9dcf0ed4772c3ed0b0139162c4821b0a06437c2c04e4381e6351686c90a69a0743242808509063a06e40164cb5891e31d23efc3f90fbd320e15482fe95e714e42f349c98d5a1abc37386050b2a107245fc1f7075222fc5698bff15b526962e28c1e917f27242e281f702960b0c30083a9117e1ddc24789a5089218945798bff1602112c5944af395e6320c57a844b1635320e2b08d4495e72c642258af2934b07dc4d28bff1192171407983290aca107c37e86e70d8a198c2c984f8934b2cc40fb88c30bf217140798561190522fe4e485c503ee052c1d488bf17fe269459c84491dce123c26549a597fe232407989a5167132a665a841e934b43642f4875d0d4e2ebc77248bf9392052c1d48ca9091e41e445f85f90b8a340c07988c1114e15844d24d038bf217147b38af70ac20ffc83d4ca9917e17140fb8ca91dce391458e48bf965e2bd468188be995307dc65480f31c863d9e2fc85c51ecd32a645a856119513d9e86c8561183d3d66194878c96cb1804130901093930ea40fb89c90b8627d45b289ee9df30c54774c3e907693b9e22c844f15da2d945744e439c862ce2772c6f90b8a106c20c80f31dc20ca445f4ee18bf23b562b086609da70e7c02083a49da3113c4524ecd8b9231d2765c5f909b2157c75dcf9b09e9212612d88489d1f17e426c855f21b939ee3ae870d1ed92b8e2298ae29cef1024215842d061e03fc0164e758b9631d63008c749ce702bc1744e69861e11ac2154e598b7e17044f64e4f88ba11545764e4980a22012401c0511005206e2e8881a9c4f02bc7134c8b8e1a322a71fc0251c7d301e2af8c069c8b112c57b4e438b8a2d945994e418a8e250a71fc0ad077538f6373872c9c570c741878500836706cc0d285029c4f082c01583ba9c43113c22d8a909c37113c576475784b61d5c84d4e198306038c0ab4bb58eba1a9c37c8bb49c0b420420d4c0998122f92641cc510ca216646414dfb859e3f42654c5f90b8a2d943308c5111821d742c68ca89bf31d742f54df18cc219443ae8fbd21f6179a6e8c19302d1303e607841a9b9f32d420e4dbd85c20a826d7c5db0a5936a6352826c9b4f3b7c72084bf1dc135d6239839e9a8b136c6284a8388a61174541462781e635122dac5b50c4d35be2008c031f8610626a2c19321363e5417b4d358a8e3dfa51dc2f71476179a681c3ff1a051c6e7e0871a9a67007c0e04d318b421862695c3ed0b09) (ReplayFast.packedGroup 6 0x15b42b583cf10e2253472c881d22290f3e0a588c90b96124486d856b0ada157420383a90b8a265459880810dd603b42188321079e3dbc36485930cb91bae2e2898702cd0ece24583b313e91a5e2b68c74894715ac4d743b389160bd44ae880f0ada2ce41618491080e05440a9814b0b96180459483b30892114c658842b00960c3c1da80ad01523e7c34b8203045608a42518f97048622a45348af515f6173429c8a3a876723245948a7f0922101c0c9895f01da32c43758431076611a419e8aab220a0fe4716495f97ca30244b0866a901f122c59c82f50916052c4ae898b1652203c2248453196203b44548ee517ca059c040895e9dcb17144c3c66b0cde3ef4302859704dd203e17a848b0296257459488c9131629fc4078987132939a6229845d152129762b3886c891729741db848b0c263b92245ca5d05ea122c1dc831b1cd1297617a84070922122c77c8e69076a0fb48738fab08d629727d5c467196217d409683a49e6b0ab43c94e759eda2c0a4abc5df09d216f2245c48b07720c3c18d8029076e0bd44ab87c589321f1269ac395057d25962df89649a5717e464fc5bf183d31162e785d115f9128e300802704ce128c15f85df05d1305e2df8c44963b16fc3288fbd085610c422480ed21f62692579c49518e528ee0c98a3a948f0ee41db802912af02bc0ab437987160e141bc8f3490733edc2f4448b8bf20bd42e583a9080e12440a5883921b615742b6856b0916255c72c8873222a253a4abc48b05ea101c24888390b96436c2b5855d029617e41d485c512ae230426c865117fe2bcc0fb825b1f1e220a4abc5c509160bd420384911072172c86d856d0aba17e41d48a4709b22c743288bff03ee3e3c4ab825b15e52c7617a8839091612442e590db0aba291c2e283a9182d2bce7de871704de444c27c4a478b8a101c24885cb21b615ac2b6855d0bf20ea44c6808115e611a4215865d0642291a579c3a914ba2a942328b1d07f20f32245c83905ea122c24885cb21b615ac0a588c30b7e42b453bc54710c1122e41c82f50b7e101c24885cb21b615ac4b1856d0aba054c2fc83a914ee2bcc24584d90b7e0ea460b89590ba634d446f4af38b96436c2b6855d0b7e17e4328875f182e2bcc4c84c178bf234aa53bd115131d29762488407085632c44a3c30f00960cf241cc2f50922251c41c49af98ea15ac7d549878102305a4b2c9a50ca225862c88c9e92bb15ac7d5856b221d251e2b58fab0ad639d241cc95d0abe0bd40a59111080e12444a388390b8a17e44b086510e2e1eb41908325085611a444b496185ea101c248895d09b2157c8888947075225944b080811ede0c84192842b08d229724b2c2f5080e12440a58c7312ba13642af9111128e20e41d48965130e02047b78321064a10ac2348a9e92cb101c248910c92bb0bd40a591110922251c41c85c50bf226342b18a77118231cc4198b1c907317e472c8839129e21cc4d78c7313ce20ce04088329297259422a897692931154574494785ea052c4a3894b0b7e15842fc86510e2e1d7c7de89491185252e888894707520bd42fc840709221584639894b12ba13642df86510e2e406c2df86510e2e11a486a8a5e92bb16fc4ae91158cc6020433686e32229252e2b085bf05ea17e432886631f7a1d7c38b866d0dc6252c4a4c949222f1244203901ba23210aa4a5c40709220ea44a591171301252e203849117ca03b4216894988923dc24a3c947029621d24a3d11105ea101c248901b0b7e17e41d48c730ca2198c38b866d0dc625244a38c1717ca252c076843122330c843d64947a22e251a4a4c949222f020488ac3cf02ce444e19080ed0861252e040894aa22315b417a910f892239d2886c5610bf21714331866d17ca03b42168449102e0fe4885c469155944260768cb0a20f177c25151058922101c87fc04d009210c21a3c56b068d21b62e28c8085eb21b417a8adaa1cf15ac2c050a98b8e180413085dd0b793106154879285eb42a443682f5076e0ee41f6802b188208147c789cd142e096c2e290e18ac217e485f4c418ada3102854c2f5076e02a41f6858120eb072c2c350598cc61bd47b68ab89f37100c55b4f81a1521cb273dc3ff15c92c3e2b68580961739ec2f244f39f3613ca436c86d0c26133c43682f5076e0ee42b5830f063a0fb42ae8fad07522c2c6d78b0f162a2cc47c085fb08020ca41cf844910912c3e17a886d0ad61f542e19059163d2c2e17a886d0ad615b487082f510da15ac83a4a9796162c1c58787df152d3e065988b29166a1f7c55544ef89de3e02314c5c3162a27d44ca8b39165217ec2b384590c51438e3579078a1c3262c58a8b3116722ca42fd840108b2434286ec56521a30ca442450ad9d96230a83fc5cf134941ee2008848a0f3164413650758ac217e42e183a920ea1db47e08c02a0eb1f54586505f889e2bc282ccb0d08023e1c7e8c49f15f13a3e0408168991f3ef4138486d85ea3b941db42f590da2b6c0a5886d05ea22825a2c5c5217d0bd65a2886d05ea17e42e2856b0aba0ea45698c8f1a57020432e8e8f07623f42647c56d12e92d164e6886d85ea0ea40a58b45119215ac2b6855d166221b44ca80f31a5521b640e886c968b17e46478b44a09711cc2fa503da106107a5a2c2f50ad6052c461903d20960bd42ae80810bf22d12825c2f52096)) (q (ReplayFast.packedGroup 6 0x1e2c3d64ecb8e2e3ef4138826d01da166c8898430996b32d415585fb132617043b68fc10c822c0a65ac2ab02962c5a55dc453157532062af898a8c5332d42df82ab0296275476584590c52157c302865d0d5e1b1487d897f19022782765c5bf15b640647654e45930a27d265ac2ab0d9232d45994a91872a2a4265ac2ab16720aac4c98cb51c89264e2b3855f132539161558adc990317042b382711c8a261247bc54711ed2c163d6841704e12b0e2fc8c8093031c0c3ad49618bb22bc2438d08108390aae3648fb322462c6c4c085f90ac621c41558a2310da278a438cfb30d92448c58d89810ac617e4538887113c6171449b824712c218aa438d1231f661b244c08b1b0ac6288c5618b0510e2278a561d1231f661b2451191251586126488f5125a2463ecc36489811636158c2fc85c30ca23ef487b89e2a2473ecc8918b289a6b098469a8792a247052c7d991218abe17e42e08b0915e2100c79a511f880e444288ec25b0bb21c62370c6e10e5944662258f58a22b0abc1804f7d848e3df27d9c14b0d923ecc5868b3115f227bc201849f0b8a3e1a7d9c6c90296445486a85c113aa1974362876d1f82181435791191f65446e1238214a2330eb43ea8f6d1572276487b87ad143a0c942ee8fe715293f7e2ed8fdea22b1b2486a814b0b82275458a89e10c0a197435786c521ee197c3d68a2115820c942ee8fe71531444e19084f8a223040c235842c89e717e427950938d3a1cba342d0f7213a424a0fac68503e9146e0e7851aa21f1c442ac475180c21d42886c3f90e8143ee1d683291add2a161948a84a1ab15844c55007a00e1902620c31705a9304e2e08eca95f714044edc04d03751b2616289db0926180457d86c89577174460949db93b62aec4fa49db93b62aec4f049dba1aa310455d89c50b8610044ed50d5957631044e68abb0b8610044f28f86a15b0fac1db50a59f8211ea803c70f0df6020a71fc47309452aee36482c50c022aec2498afa97a343242804abb8d9231042b58abb0bb618946fb8e6b08e6013464d8e3f03752aee364900713aa2aec2e28c411fc2158433186f51f6e2c445608a2115ce136c2eb8bd09f6f19047db8ab8a0f3140c2808feb809a3fac19d5007957627542e28e2d0cc61bd458a8fb38c822c0255dc14b160e171462089230cc61bd45948abb1f6e2c2255dcabb1eee100c5574b13815212d2364cb130d9130262fc8b389627124c60449c387d60ed238dc3231f651b2662086c918be253458989df1882270c38d90ad139d39d619087f8962731043648c5f129a273438d86630dea401a4edc94d0e36198c37a89da8d931b2458b85c5162631cc33186f516722cac1d68e748d931b244be90a521aa25f422c85c513aa19447de907913aa269286acc41158142965838c41157617148568ade8d931b248528e2d080217ec2e286630dea19047bb8b00a15b174462d50a7a1ee28aa852c5fb0b8a248c33186f51f6e2ca283dc56b1cd521c62e28870a0b33ef487b46c98d92310480685fb0b8a2b6c1d690588d93310456543cb88020eb422b832307f210641e586c90df9406e2b58508a01b15a42b08970929b15842b4894ca00f300c1d689f49f9b25ac29f89909f6f10047bb4f2b803a00ac19d4b078bf617e45834c4b8b92138480349d58bf227524c2cc4b0d5e09b42cb8591183d25f62b0897c924715842b489849223248c29f8541122139861918aa092472a1c2a58922952713940dd4a8587fe2122541ca8515262a0c7954ac99ec2398425f8f64951f09a415f4a85950a2a3c7db4a85955e2b2422a8a849f6f2a7c2268aee9e572adc2288a8a9e53174c2e78a32936b114c4da49dd87f2322a38dc5fb0bf2277223ec4c30e3611f24f2c9e1093e27624edc9db1eee279272ac5bf13e539467288f2b09823952728c4bd09763942729ce531e5212fc797426984ce09a40164fab8b8a3f32589c5fb0bf22c4a7b7c3ad1915312e3b38c4a9e6b1db47e08f769cef0c3c1da4e3f8b92180413384e50b7938b62b08569132936be2fd876d1f82190266fc45308ba2a52645c49f19163db2639c5610ad2264a620c49918130b142e4860119bd10ce24c810308d210ca4bec56912f92c7612c826c95f715ac3bb4a978b5a10847df4a9185b63102523c5330a5e28ee1f8835e92c30b3c4b049eb9f2e06ea4b0c5dd04c20b144b049d58bf62c524d7c5d3134926b62fd907a930f1b3417b416983263b940b4496589c214124b0c2bf072a3cd24afcf8f05b640324aec3f92195203e18783b88fbf17444d243b3901e25921d4cf7f0eba166c879431b8b221e2a0b2c2f515e605941db83ed161e0c6c245816507720d1c4c589e5075227ac2e089dd0bf60eca18dc165076e0fb4587831a86cf42942f5431b8b8a05941dc830f063a0edc1f68fad09160ea41a3898b06362ca459c8daf1aea2a5c2fd836715ea2bec3ef8a9090e317ec640431b891605941dc834705ea291c4c583b9061e0c6c00f802b1c7e126473b8431089203b458e880f8b16429a1d9c76d1f823db44ea416585ea124463982f507660594375c46b09470abc2fa416585ea172c24883b30d2e052c24584a30dd626b443889e513d620740c985c102c91bae4c58b291192171453f83cf130e2f921e7c0ed08d632c21d9c2f50922101c0a5848b0b960ea41d990db0aba) (ReplayFast.packedGroup 6 0x51434e8e2d22fe27cc5408997128a27dc52b9147048e2e0c32549f38b7e25ac47889bf130b152c4f9496b8b7e261234ec601058a444a0a2c1010d3a2a4c6fb8fcd055605144b58f7d132d25ae8bf8e2d12d616fc8ad89850eba3dca549c69d20c215ac8c082ab22fe38b48c18e2d183e101c21885010a12041c549496b8b7e25ac4f95181855645fc080869d1c5a46048c1c9f72186295a8c0ce2d183e3f340a2517f8bfa17e452a4c1f8b7e275460f85cf130a27c2891c9f714ae42662e285690bfa426288dca4f0c9627a20a2d123030e051457d84b49f9b39dc1f690308d3b3f3460482ab0202317c63986050d3a2a044cb8945228e446a8bec56b0a0545168768586a01f403c051496b91be152c4b54fcd9f9a339283fc2d113453f3608090610fc63fac8108b9b02e603b48a28fcd20fe45ee2a5853f1281451671685bf0bd61d741b391448d531aa430c4347868e0ed27f5c56b1bee3fac7355061a0c233928bcc04d0a0145d62a58934a0c3040424c856b20c216048108feb1bed41862b58e6b0202439c810d0ed04ad2bee054825682031f8c2b585c90592040424b911302e62bec83082d882030b243f1856b0b92040424c8619204215ac24c8afb8b920b2430c85b121b6344c57d850682030b243f1856b0b9245d408090db0c322bec810c25120412bee164817322e21c8a0d3c5b9034e2bea080d1750fc645e408082c90ad6094411481b7041543ee0c2815c820345d42b590fb020206ec01584e50676140287dc49322f245d45fe815d014e30a40c190fa97fb009c5fe5179855615ac4f6517585921f8c2b585c922ea436c30c85b10a0e344e689817322e20374830804b014645de187802c87972b741e58b2aa2eb45d4873856b1cd6124c2848fb10afa02bc0ae51758ad61f8c16483df055545ce0058706a2a3034408843df84a208b2070c3df01c10f2e59c8aad07962c5a894c9ed03750a9635386f9054a192c8a8912913990a965228a4d054a29028b8c02b004e17fc0ae900f015e45be80080a2a2d345a4158516d92fe04dc02e802c98bf171462f516b853e45a609582a6a28f451c4cb4a3794ae0b4451b47e3a2d201148b587e31bee15ac04680c9229139865848acb1cc2020a8b5c7e30ad6459428451698fc6406a73dc6291cf62afa8b3c6010562098423a8313052204da48cc91907f224e28adc9d5041a38b433047e38ad61f8c8ad516584461622870caad137e2aac52085bf04ba43828b1c5df22c33a8c2de515f937e102c507515d8ac22b6a8adcba5019216228acc03300d1455e2b48218a0ff2aac55489bf0bf2158c83f8aaca2ab2aa42a0891aa2a7240c48382d1121d45464e6808313c13df68a38a8113ee251458b85c51ef9448e2039122a29f0834103514d810624d28a5cea3053d45268768584a28f2ce40fd8a56a28b207433051439eae1f247b14d5186ea0e3c6a8514188ea04fa7e6cfcd132d44fe23284d2a27b16fc7948c1e9d47098c751513b831604f2745ce8b132d2626158897f823204da4bdc98912fe127c4bd4ea384ca00b23f1c7e30446339268dcd1b087e35ca6a5cd4b1d4607bc6a051399266251455d89349a9707ac0f68d4a828b12b40a284b507e6161a829c05720a544de2a08942a26b0fe426451338676138c28151318ac229523f1c0470fc52b7e20c808307fe2b7a1e5c56107951f8e165856b0b92140c2d884e30fc544be41a8829093e2082896c81308962082895cd591dc607a47594bbb9776270422889b29e2b372478883c11e293dc67b88945155a150c59b4f7192223dc404189350a822c427b8c7010dce1abc3b28f711ee727a44df8f7311e144a619189bea24f291432589cc868735541a18dc88da301643685125892e1dda88fc49902e5352688f8ea103da3522789cf131b960f0478b5123892612324fcc25d04b627e2784c34d1e112c8e49c81cf164544862e78afca23f07ac0f78d3a98b716fc62d5113892e186287dc475026d050e0a180b09f9f0fbc1d24e8b9f9e25aa710caab08aa2c02544ce211512115455a4a85950a0aac741c49709a5391605382e898db16b46364a85855611945424c819ce23a2c2aa8e8292570ffc4954a85950a43ec6408e44a1f7444c87d8a850296157c2e0898513c1444e2af8a850b8226144e650d1893a435a722c5c11c8942962fc8ada996f32dc380501988e21892572c38f169d2a1686a901918122b740a58a850c52302487d8ae4a0330aac7cdc49708e2134a65dc5dd19753dde852876c9e6b176c65d4ae5a1a22b62542ca8515c91b26373878c8c5310047cd42ab8c521b241558b1e8e231c447bb42ab8d9218a459886290d923cd415585f90c521b2440d8af89e6b158c4c7481b8b7e206a6d7c45313a50aae364862905562cca65ac45915b52c167dd830491ab100c46a497d8b8242fa314c62912fa2ca24c5c5f91e690c6e18d84f492fb052c3149120875f139c1d747df8abe17e42e086511f7a1c5c58247ad8a8e24ea314c629196a1f7c2298b008c53157c3ef84490f5a170431484990bf6040c21683fd1e691f7e6d7897d0f5a32d436485fb203225e44c587dea03317042b389849f671a4c33c4daf92fa32d42af85c1130925f64fa87ad0abe17046d789d892db114c22c896c8f5b052c4be87ad196a275457384530fbd1eb60a589e08f17))) (q (q (ReplayFast.packedGroup 6 0x130e0718348888b05fc3b744059b4a33f40f68da280a3147c028827e8767124c3bb4191a1023e22086c0bd00d5006600c87ce815b0cc42b790d2814b02ec18f80330d19014621e8620803300640528821089201444028469106a43f43ae86f910263e2407987850ba202b43f4814b076620d2056d09721f90296426801908e6392200cc01900ba016c09b4019814a1f3c00c80ad10420434076883500be017408187851f7e21342e890a321fa096412d87670fca1b4c15482a71bf61fca086c83500c20174229884d032210e421b84bd1c0d02b602e805b0279006641087cf01da20d40108019225a204c0848f890e021b9c3578765104241c43f490fd109a06440a5912e814b16b408680a51cb220d48968404814b1014224805d00b604dc0568835021a06448978405097a11242d080ab014a008400c8023021233c4248805102aa201419881c10d2e095c38f879c821b20d4202810d10991016202844503222132222c821088a101442644458bba176c3f28051100a11cc22244839e363c1c2898eae888b210402f805d1d7a3832202c445225e1f3c41a84c3092217342f4875d0d4e101424188128987130c2224405880a1e12261c5ad093a258a222c835015a20843f987cf0b9a17a43b286ff098a1e143ae86a7080a2aec4144405829641820cbc0d1080a1112056c197015a20d47be85cd076717a43ae870d1042190441441979efa043441a40ad906a3df4056810d88a62082056c10d015a02ac25a8f72821b0ecc3e788351efa178c17685cd1042204c1ff86bd189e178472487e50a160da42f488390eba1d6c3b286f90e061bfc7c4878d088a110c26180f3061204341eb80c3032e40941a946bd87fe16fc2e682cf21c2177c16d88410fd217f412e90650d7a1d7c38287190bca143422150e181560bac0a58e430f09313e02f805d189d42b686a8c9ea15703cc84d40d981b2034420d506584ba0ad21d9c821106a3df422987cf21fa1d7435383b320c3192c3f443b39efa20d422990fd0eba1be40288805225e1f3c2d0814b0f0a41847c483b31026157424890daa0c303b4079906110251fee3fd8f88a0c311a46584f738b5a3dca807c25f04f53df67be884c9f9b0dc479f4f7d9c7e3922706ce0d0f393dce248896392c6123275ec06100be10fc21c88410f3a073c75e4f7186621fe241cc45910713d4e2fe825d0c413c4621f872a9dff177c0b685b9054d3b362b58e8b8662434a730c52b03c11f0611a87c081c312740704e598932444229ac18d0a691ece05b87b2828715bc0a14cf1892233c26fcc5c51cb1372630091709aab177415690aa81131714044462380aa188a654c0551ea52f0e0bb915090030e0c01a80688e5720041bb8fa10e56004c0028bc2930f1f5c108c21120ca261a636c5c31951307e0799070960b3eec58286150b09245e025833a8cb7119432d44c583261312401c57d0b011f8e14585bc8d532c04594849f1629196608c82a28797031c046434389c60cbc28042f5a266142216bc5b90b560a8213cc5290b7906ce1648bd482db177c29941458bbe10248b04025804a051416587e30206447a0a1c4e5036e140a080c1b3041500960b684e10ad633546fb81451cd606e419d830d004a326c7d881b7059604043f185c902860bd410582290c0e09e480782d6828705b42b58df7028a39ac0dc833b061a326c0db82cb0fc6172424b81431222181c23a85b521c10b5e15885df220e0a0c2994143804a2d942c48253211e14c42bd8142854b144c48b416d828a0b2c3f1856b054a08a411681a5183e15ac0b685c90d3a052c1e542a5828a0b2c3f1856b0b920a941a1865905ea1aa43038145059615ac16b46598ad6172463a8658854b05b44018145059615ac2e48fb1054a06e40db860720ba45dc0cd861902da0514165856b0b920a9482e8607100606dc7d881b922ee066c889849307950a960a282cb0fc615ac2e4834318ea0a9251bca3715010d0e24b849302da0f2a16bc5c908ea2a0c16b416d828a0b2c3f1856b0b9205b41a18c6d0d53444c5ea86a90bfe03ec87d80af076e028a636c7e3028a0b2c0b68343054a06dc2b585c908ea2a0c60f82290c0e0b5a60fd04112210d0e0b6814505eb15ac766416d828a0b2c10687e30ad6057c24b816d05ea11d45418dc9054a06dc48886071aaa0d0c398854b1e350a962b5822b054a140a549c4e522f90bd60b6849709261f8c54982f508ea2a0c6e48f11078a3bfa17ad0ad05e92e0e0a3802c952705140b68497041a1f8c2b5815f1526138c18684751506372478385030b123c6c3038d5515c30df43984a93892e2a0c0a2833b037205b424b84751d0d244610582288cb315ac1158507054b1394105416d854a15ac0b684e30a0105b60a2810105620a9424b856b0a1206e40db84750b12181c0b6916c854b125c24983210cb22a0c1528f711bf119661908101092e124c0a2856b0b922a4c19d81b9150611d432c85e90eba244437c8e608cb3196489049118eba1be489c8e9b1222150420c808307fe2b82549c497003e05b48b3807504a645224f9c20b045505164f98df715260cbc2b58e6b009a13840a290610376068c2248c6d148d2a4e7f589f3828a418422484d313e508560fd821493e70aac0a28e8b2246337c49d8aa1164a446c2a585cf20dd051608085c90ad6) (ReplayFast.packedGroup 6 0x172439080cf0b8e094419f8175022e04d4158827317622f4c5fd8033021e02ec7d08639225601a2329ce610b010cfe45385c90e420cfc0958c2a867f033c2e487210aee229c0108c6916c200a400d85cb0ada30f45d88bd300660cfc1b48b7500d230d4319902b036a310c1f5834118720ef4618433f87a617242e385cb067e30c41c188010c7a1a4c329847496eb0fc42c04b61817e02ec60848a7914e17243908c3e903f171c40f48a78aee09444534989817e2dd2453c0630892172439085c7131230aa412c82517a610ec61a48258e6e2ec22bbc25316c209442e487210042171c2b685810aee15ec0588117104a333c1588c2a904b006c03a8581022e229c01385a10b4e14ac0ef90251ee6329c150812d22da050466688c119c62fb45e38cef104a10fc78348c19182403c21d843717e1329e01381df00422d641438ca51182403c5ef8c99087e329a807c5c70b962abc496900f15dd409608b85a10b4e04cc0c282a0914f05d42858369019e33ac4538bf504e6043c33386df199e14ac66983d706aa0d4c21d830919e60e746624ccf8b4e061475e4ccd97c633345df8ccf0e6d15de2b68581005215dc661c3f105a915de5b085c90e4215dc5b3c133185515de129801b16c201d42e485cb0aee0e7a5b0cb6b1986094c5b08b6696e7171c1588b5a96c303ec014801b0b92172c1a0808b16c20f2459f4b678b920944129801b005200842e58b7306822d841de8b6707d640925b9cb4316962dcc1d586f12066033c00d917116b6038c03a8bdf027206d41cd8c98a2e3172439085c7056209cc08c831f17a545b601081871f25459e836905d045544ae8958cc306d217242e58339198144ae128820d2256018c1c3838919e6229c139916d025604c48b38bcb183a2f9c5d38223188d45b68958389195544ae661912b16d5229e2e388a6901700ac00f880aa2cf2d1c1c48bf4a257330c1b4825300ea01046608cc319d60e1467181331941330e661838106fe0e0c6798b77026632aa323c0470c8d330e1b485c90b960ce4662838f07162d846618133192932fe2e485cb067132f65ca8cbd1df20f0465f4e25a05a32a46a4c01306a134b67448e6703da34b269cc185057d34766a4912a82b3061c24081588efb38940f68d1c83df34e40f7877ca2c3285c52282d114c5456e5258a1d05a229b28a8c569042d44e62e290caa2670ddc1b58d6aa25f032c896c04100e93d361c08f4ca24711c4256512199aa0ce27a7cd7906fa3d3a4c5c5611315316e2e88c5aa23f125c5fb5113891e134a20dc3ff089e106a888c0f31f552ffe1d68bfe88c31184269510f875a15848878478a20f08e431150fb8bb63f5a879c5af0b7214b21e8c08107a1399623783a4832b0df40ca41ef83da07bc732453389c2176c299908f1cd51a3e2d7868e9a53072c2c0477d8efa34a2135c02b005209aa875c56d0eed1a162af86848637151c18d50e1858643841018a8ea1c3054c0164ced8ade0cdc67650cd8456424e064808a9efb2ddc7be8ceaa113159c10c909309f13e761bb8c349efb0ddc669459ba1e6166c27b41e783ce093a59dc5c70b962a0a57bc5d320de43da453c2b119551cde45387370892183c2e3882d09a62742453c7371efa2bdc8448ce7114d2bde0768737082e3df430785c90c22171c0b9807d21c2116457b8565219a3e742608b3aa1c33df487084491ee543362b283d1219a13ea870c5c90b8e2ba45778ce78aca0c6a558c59b04d91cde7be87370b92171c2e58ab719ce2ac239bc5cb138118be317873699cf0c6c2af8ab4918311244128c11097a130467348b58b92171c45a88c0a14702fc40050898b8e4222453c5c9114e274a279c55f09e542264eb85c70b962adc07988aa8c8f17242e58646a0c30fcc2965025830e02c245ac5c90b96227422c88b4914f03cc4534f7d8892183c2e38f7d204a24c422c84d3125940962e38b03201f112430785c908b2151c2698ae89efb171c2e58f7d156d3ee607988589efb17242e58ab10a8e24727b9c60f09a53c1e2e588a513a203cc5574ccf887610e46674ebd8bbe0a9a73eca9d1c9e2c9a15bc25d03f60ada28dc5d70a3507c684481f0811317e426c80889cdf172c1658b929ca715bc2814e519d46441a706c1cf201d34e669c8e6f03d239f268ac05300aa016468a40238056008c00e82c5151d2fbe0d18bee9c0f172c2ff84910c3137f62e8849f1f710f2e247849702ad00ee01d83ca9bf745bc18780a29b4b012c2154da38806424267ec499086131ae77685131d49076611e81d88dcb0f943724c4f816a01aa4f5c32509ed258e2e18660909b00fc4f5484183de01b2104c1e503c20a3c0d641b18362082241cce0106ee37f241ac3eb21d520a6701843f1bf9208623b815688bf10ec22f4813806201a215ac495227d097e12f82b483870134016832f0385201627e81c28fe700fc0e081bb0fe315bc28047e981861fc23f2c721023d1f3e7288e528f3b06ac0ef478587d20c5416a476f98020d4c3a3c00f002a19fa1d4c30f138509ee56d84651651005e13f827b00aa005a18dc3a90b1a0c6a1d4c3a90bcd18b631690fc838701340e1471f8e8e43da38cc04d148e1af60ee81ba84f709ec13f817d02210ece2ff83b285b30b1c16c468d80ba038c01646218aca2cba28fc05318d5131625e817b0f75)) (q (ReplayFast.packedGroup 6 0xdcc378904506a60d54183830b086e1f9233dcd9b0c8b04cc6c74487818a08fc0f483770dc91206060817b0db906c60d88d8b0cf61a0c34c85750aaa43946cb41b187de063402d8b7f16fa02c415e84871b0a05dc6c18ffd17823fcc240829b0c8a06c236ec51103d61b5403c800d1b161dcc15e914e8dab08c402b867f1ff6067c0d0820d1f4a362a19fc511067e1536001800d171d093603d83d5207106fe6708d8282df41b46c5401587ae01641ba86d5002a1f040f58d8f1b12361c6198d851b2205e40df8fff060e003c185816f1b2e12fc39b41bf8daa00543e08d871b1e36140f58d89186636440bc80c5046a093410683d700b2411482480791015005600a81eb1b1e36246c38c331b0a0bbc6c840158a1e0dd411a83d7002a1b741a94015846a143c1eb80150e9215e200ac3091b2600540048235018a1b54125820d0a1e0dd431b90570e2601ac0ea854d19f636242758041037e361a405c3951b151b56287823507ae1a7c36a85788fcb365c39bc9c31b391bbe0938d8e8c9f324483246458596021c0b94643898212ec71745a794fa294c1688a328b4328c453c82d114a115de61e8c3107922e2a29ac2c31a7108760b08730840340dc6fa4123822e37fc1e28d98822f0f2401bc3bd1b2d00062bb8001169600042e38251006e0ac46024037806e016c00085a10b4e048c0998127175a30545e785350e6e10ec21c82a7181a30640c6811682470004602411787de31a201bc001025a3012000c577022e171c2e5825304a2000413982b116e600dc01e812100ea04240978bdf06d2057c40f81771942030c26087e90cf21a4c5de83fb19320f5477c8c9c806f09442e3800104e60ac45dc820d02462e443d986450cee05842bb8b730b92328401b8bdf0252207c61587e902ea1f9201bc7b30c8a19dc0b080370b8e0ac42e58177101a1fa425c881f08ea0e74460412384a2171c00082730562088c61540018aee083410e8643168e00045a18be7040100062d085a7043a09442bb864316e6048c09882a10002045c308856d0dde459c0ee864f00922f72327c00104a215dc3218b730ada18448b381dd00be193a377c5cb02d6202a321c0010c862d9c091464f845616042bd820b05c231a2321c03f03e90876091857702520872091c60f09a6190c0918001194a2cec03881f51855048e091813c8c8700042bb85c90b8e0944158828d0c8604dc5f78b4e8c8704b42e3825100020ac4146820d0a6a2e841118c3e8a6b04b412885c705620a342b6860f0b8e172c2698a8300e207d44128c230b0107d62e48c5c800315dc2d085a70b8e09442b6820d00022d4c0fa8c6318aa0ac40968127054e2ecc5eb873717ce10e45c68c670a6a16020fac13318a900062bb800103ea048c10ec12b16b5048e02e82510aee2dcc08d8c6907a6171c2e5820d16de3dcc541836916d6030c26083fb16b61bbc091900516861ecc100cb3f04462d3a0fac0010242049c5dc800104a204840948f73024e15dc652860f0c22090c1068c2b205e086c0b98b9118e202dc0b087b3006e080445a864320ae193c345853d03ea3b12000c20d043a2d8c00088a702662f7c5f3812f02662ee2453c133172100065b18bb1043a045c128820d178a00045ce88a7172e2f8c5f38bbe914f030c5de86f10dde40cc80288a7178f05dc21d81128003172c096803d0212057c5c88bdf193232840bb84c1000220325e2c5a10b4e207c5d0812d05452d8e5d8821d0aee16842d38251041a2dcc5a38b63167e0a8c0bb80b717ce2d0c0988b6f0876044c333869316d62ef61eb84c106e60fea5d8c5a70b4209442e3821d17620ac415380610ada16041f8818518d12e865d08bed17ce2f1a5cecb9d178a2f9c5f44bb18aee16842d3825304a208341518b7317222f7c5f38bb9007a01d41cc8ca111830f2464a421d8446087461585a70b42171c12882b1054e15b41298577044601845a78bd30f2a0e6c0968c3f1762160439b843916b2310a10ec5a7044608742bb860f0b42171c1288b0f18560ac41538bbd169e30d43ca81330a6a2fdc4608c3e977b2ddc63f8bf519d6334c0968079046e05dc06183d717962ea60688622974701e48834b95803a022a5c2c17702252e061f683b496c30f6425d89889017010c08446dd99a21b722bbc2510aee02ec05a8bfb205e2e122bbcb610aee0da44058223186230f43238f9c90170da465f8cc106ee32f22bbcb610b92172c1288577187a3304817821b009a202c1a0457796c2045c2e5820d0aee2e045d18c0b172a1cc40af81610ce62ef25d1c21b101617242e58b99809a0d025c0c5cb17f630c45c5873102be05845d88b75809604222bbcb610b92172c1118c31008e15dc18783408aef2d841118c31008e2fec08b85cb187215dc0348033176205ac084457787aa18cc31e901d0d260eac2598c43187e1f1c2bb8c351972311c285851303c230825b0c251006a2d845ba8223187a0e0c034863d17020ef461c4b81844630f434983ab0f96310a5bac25116c200d45ba8b9d17160e0c10d880b00d218f434983ab1746270c1de8b9896eb045c1068b7507060dc46648ef9078a335a5bacb75079230f25bac5cb0e62057c0b0867307922f125b0cbfb182240bc1e48b84914f2ea43d98b808aef17242e5801d18dd0cfe11f81ed2071045e06e857700c6) (q (ReplayFast.packedGroup 6 0x5dc08786231f42000c31c8bec97df2d8c7308da09747009c5d14be99b3e1cd43404bad9b2e142c3c24b6b9b12294e39a8d9e914f0a246c7473783da01b239ac01103d607b46c68b5319f515d65ea8d98854b00a415242398aea009c0ef8575047236841208bac8d230ddc5298cfa84d31cd46c142398aea009c134820b1b1608e4341cb5b1b2109a601085750052006c0138b7f16fa09a407581e104f3148c13c45759b1208dc6c58027041608dc6c5823d057a36422aac17b16d5076e288823f03da075434186990e6d06ae0138011114e0f6c5ea850b005601545a181db1b1206ac6c58079047641dc34885750aaa3ba46cb41db9686076c03c8d8b034a361a0edc23f00aa0f6c5ea819f0022412482b81db04ee363c06b8d90968705dc6c2400b82fa18dc02a8bd51686362c319901d0216002c0098707047a08cc6c48d8d17d233ec836850b0a561ca46ca4be98356194c3ce416f82fa01545ea800917de18cc31b901d2056043c005801317d236846118d9507ae1ca45a1850b02dd2fbe5ea8bed80d20e3c6cf400982fa01545ea8003001200140878d870cce40cc82e86df0a161ca46ca852b1b422fa61ed8241209104360f4810c97c736545f1850f1b3d2f8e6ca830907ae0da4293c353208a1bc41d5448597aa12145de8d94890b0da424283ab1b39121618a8369098211245bf8b7d074e1f941ed8da121be3eb42428d871986149c7cb87f297bf0fc45eec01116a52f1605d8068974332a41a8467f967a0c54186867e971f004411a818396a63632008c18319f600441b48d99014e363c0998d9b225a0dfc6c94183802236645d08d95015e0e341c18be31b3502ae1cd861e802336640088ba11b2a0f545c7401197be36645ea8bc517ba33ec0c18d850156362402b8175047a00446c1818b16d63672008c0ab1b12015c6cc8bd5030605d411e904920ae09dc0ed80110c45060e6cc8bd5174236540558d89015e01ec04c8d97062a060c0c281871b0636446ce8b9108720d7c1cd8d9a97bb36146cc8bd5015636246cf81ed17ba3674036863d0d260eaa5eac0c31b092f162858ba11b2a2f1467d8bd50732364c5d08d950f0a048a5eacba11b2a02bc1b24bc597aa2f125ebd0371b2d2f560558d89047a2f7a5e2c0ab1b12367c0f68bd697432e840c18d8296af0dac5ab4ba1974210fc5e24bc78de20fea5d0cd991b0a0f5c061872b19f619ec6c28d9901862e840558d89178e06145ea4be397f2364a5efc1851b212f5e0558d8902ea060c0c28bd6867f07b411f833e97bb02ac6c48175031606346c18e0f1b212f5e0df8d9097ab09dc6c84bd3818236125e7c3d91b312eb63b98d9081572eb46c186ef01552eb65df80ab1792029c0ee82731b0a363c6c3803f1852070409984e11b361fcc1cc8bac979341746c34bad9b2a2eb46cc40ab9b3e361c6c7908f051a02aa089cfa3022502ae6c180ab1b092ee61eb8d98976710fc1aa40ab99f602ac6d08d87177236545d98bc5830e367233fcd931b2e0ef46cc40ab99f602ec0c38d9d07ce19fc0ba80ab00a62dfc5be8d871b1e068c8478bb320ba09cc14782831b2a14942de80eb167e364c613906b22e618ca5dfd08f1b0d2ee6295905c976702ec21f83e30e56366233fc23b048208d46c58d911b1a19fc6c34ba384e6077a33fd08f05c2410207cc67f0e0e001c07c4b8f9df2365a39bc23f07a615e2322c64519f50a962958cc28313062408f41d784e6018c02c83d7017e2e8c3198637203a408c39b82a51b06075c6c4828720da36445c78d8a83af0df40f6851303ad0a960318ba30c66407439b837d068a0a340958d89074a07b41524ba386ee02fc420806d1b1a07b46c38d890346423c1468ba31b051cde1eb8cfb0a160ddc3948cb906aa0c1c6cb8bb31b0610fc39b4bb399f60ddc05f850b0e520024034863d0d2604ac6cd8bbd1b092ec61f58d9c974702fc02f83d704e60a1c147828303c2364428587db1b26361c0be8b7f16fa2cfc02681bb019e086c5d18d8a971f05f45a146539b0636145c780cb04e6017c0f0850b0bbe2e7403a83690ca604e4626839b1b2636646ca830907ae0d4c36d8fa10226043c21f80cf1b3a00b40c384e720c22d4a329c0cb04e60aa409981cb1b3636146cc8bad0ca636525d6c0c3178e2e865de86930ccd2e7601f8d86972f017c14b85bd0626039c2048410972305f402a8277022a412482890570022076a08ac00b001a04525c7c17702f2360c14c8d90971b0bec3d24b7382f636125b5c3d917912d9e4208d9e96c70f6c6cc4b5b9b1e30cc6c34b5380b6032c05844c3898612245ea82c51ff92d3e0bc82330e0d2d0e03c8239209107665a181d9169704ac6c74b439b32049c02e83d707aa0f6c6ca8d971b420c543c2861f1686177c29580712295076667d813f051a36240ec8b4783da367a0ecccfb04e602541e98d9b16fe2df409f8291050a0a246c88d9907ae0e346ca806d188218cc285902303b12d0e1e983d707b20f6c6ca8d9d1b420c541af807316b12cfe189901496771bb41d54a5386e619ea460c1291b3522d62898d9e914f047c6c1482587b6368240fc1a31b0d20361af80a900e9202e05f806a8fcb03141fd47c1851a363a3b9c2871b1d1d2603c91028e273ed46c546e583d6367a243c51707ca03142438cfb1b1e04cc6cd8d85177a) (ReplayFast.packedGroup 6 0x4566cc80a91b0a004425c84bf096a3672087c0d71b2a367c6cc837507ae032c6c680b3015204342858d850e6a08c408781be821b035c6ca8d9f1b0a2f246c48513021a02a405980cb0e6a36346cc81bf04620f5c1ba810f83a638cc3b7410d81ae36546cf8bc91b12144c01b8da11b0a016c008810d1b1a07f46cc80b11b2e0f5c1ba83f30616149c6ce410d9b12035c6cf805b002207ac05881151b31035e06b80371b42043c1f8807306c9035e6cf80371b422f7c6c68d9900b60034285852b1b1208c40f5810d0d42415c0ea819f1b0e00fc06b410d821a362c01b8da117be36346cf852b1b1207ac1188bd3049608346c3803f213d043601b8da117be36346cf852b1b1207ac118850b021e2f4c6c286ef1b0605dc0868748821f00dc6d083f100b6043a01bcd9f00b6003401b85110a1e36240d88d9481af035c0164037806e36620c1c235209100de33d80371086060c6ca8d9f06ea2f541f280591b0a2ef43788693208a0d4c1aa830b086e10ec6cb8d9d1b0607441f58b8f0ca900de0c18d951b3e00546c680cb06ea2f541f285711b0a00442988ff7047200dc6c9839d1b362ef4378904506a60d5418584371762365a01bc1831b2a15c429882391b3e004400a8d8d01963fdc6c28be31b3a0fac01b42399b3e00546c680cb173a01d20c1c18301520fa46cc8d97047215c40c18d991f8636141f78d9d097e0fa41248f670ada15ac4c18b1916421364091908884933f54267423986b644b481b41839b3e016c006818317ba36340f58d890363361c01f81a3005a0c3418c87f2830700440c18d891f8636340658ff683072e3c6c281b11b3a05ec0c18d9117ba36345e982390e71060e1f38d9f1b0a0044240818283632e3c6c28249013e05e40d88d908493367c5c78d8517ba36345e982390e7236445b186dc8473015c02d800d0d421a7c82b83e103aa365c0cf8d87062a00fc01641bf84620f5c1ba85130fca1bc4822905716a1003e1eb817706e610ec0df800f1c4906fe1b981be83fb0fb45a941d19b0a00440bd8d9d07d6130c0e841d39b0a130446041bf82ee10ec5d0416f87ae0dac3aa41159b2a36241188bd507a6121c6d083f31b3a1a445b988b50edd03a61f782d501af0c3418a8bd6819f07946cc80959b1e01ae139828d050e360c0b78d9080ab07a45e9863700d900866c1817d037d0036014800d1b2a00841e983e307ba03a46ce40219b0a00846d0824f0aea01540718d830472033c0bb902c804304546ce857500aa00346ca80e31b0608e40678011004236346cc8d8502ee1cac67d8b5307d6365c03d902c804300346ca80211b12145c2ba805501c6360c11c86e51686025202ac57501c6360c5a181fd01c6360c0108d8903a6363c13982791b2200346ca843b1b36015411c8011209218dc152824900d6035c6c6406b83d201aa124c0211b12038c6c180550472009c3a48d8b057a3e947da8d872082083417682491b190a960e7834d00da191213cc0e31b0600846c4827703a7038c6c18239019e07f431140e983a6365a010cd990aea03ac07480e31b0608e4067802716fe2df40108cfb1b0a05dc1528da104f2093c0f182730c450a960068d9501c6009c0ef8d9f0ca600546c6402181c6360c2ba8239019e009c0fe864d02fa3644013802083fb04546ce802900f6270c6cb41d389120eea08ac575001a365406780e31b0604540bf843f0472208c8284115822a2e8c6c4411583fa36340068d95054a368428b80e31b0605fc21f82390022074c03c8093022a362c5c882731b22363c17d8fa883a715d40e942a581c6360c0bf800d1b2a10fc11c80cf0aea40b4127c029004e01e403d8d8b049e365a0fec0e31b0605fc0068d95087e08e40678bd31b0a40b401380791b16082c0068d9501c6360c06782b3057a364413b844503fa2f82127c3ed0416054c1dd41d381c6360c11c817f001a365421f80cf20590256600874706ad01ae0998cfa80c7004406b40218ee6077a006c0e31b062d0c0e98d89004233ec5a380e31b0601ac13b8d9104720254285806304e6363c0068d8d05f636645ea87490e25003611c8bd300c60254285802119f607a43a48d8b01c6360c03582771b2209cc00682ed1f6900365e986d5049e003471c86a083a72e8c035402183a60254010801106b601cc05841d38052006c406411781520d7a031c06319f60f4c010801101620436039867f1b320f646ce406380c60f4c035827301c6360c6cc83d91b3a04346c48277022e36446c78b8d0199045e010810f802202c204ac02905aa038c6c18239019e0f4c1f783e91b3a365c6cc817f00f62f548168d9917aa038c6c1805507a60fbc6ce817f04720fa46cb807b0e0e18cc014843906c6366c1cb839b1b26200467d406b80d60fbc6ce80e31b060f4c0bf8d9917aa033c11c83e91b2e01ec311406b80520d7c1b4810f1f4218e408b8cfb00d6362404a8d8d17a62d9a086c3db054a368204ac02717de2fb2035c11719f6043c7d086390cca400c1b48239021a01ac6c6809517d9045e08786670d260e641cd8d851b32364c6cd8117090a36345f68bdf104901ae1b48239168e074c035410d83d204340e9c00703a5043e0718d831686038c6c180cf021d2fc629585868e7b07b42a6873c97db038c6c18239019e008400880b116a602cc6cc8cfb1b0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fe24a81ab00fe06b42348aa0835b12440d5807f089211a454c87611529063e48d8547154d01fe2df849113aa10942248561031e0fe403f81ad161a19443af8fe51bee2c420c7c561031d06b62b081ac831f12542df8985127501fe24889d5084a184c22481b10a9601fc2a284d50a0224fa03fc3f90362152c29f85610b7e0f342b0807700fe09d432e8c51031e1b6423e8559094208ec2bc86990f3619520d8c5610b7e262c2c78c16835712444ea88c90356230c26c8495092222cc45d8613115a100c24f8f67221d06ae24a81b11196124445983ad1176184c0df88991d1622b44628403093e136c0d5910e837f06c446585bf0ac211244c288608363124445983ad092a22ec22484671132277445641ad8a8a0c9426c90cf13d5035e06b82708357114c2e884031eda127c387875f0e0a1794287844283430c741dc41838b8a18aa0bec17d0efa060c25f82d2830739b40f68d3682fb38c474e84bf1d2d05be239811f8bba17ca087c11b04c236f2086c56d13d903e619484f681d3164c7bf40d7a13a13da067c56d0b1102862d685bb0541027e2b488be813b084c21a826c812b0cc421785b70ff101ae2a3892c80cf113c7ac405f8f5a2c7a02ac18d096900de16286010b962e4a01ac5b90b560a7a017c0c10305005616483028023030c5bd400d834641740de89db1bed002e0239176801302ec7884007800e09cc0178bbf1b11001e0178d890d0600546cc802f1b1200440068d83006e33ec00380a1013a02cc12080091b42019c319800b1a4900be6c380070462363411b8d8b0043086c7d74011802a02a45b5803719f6366404a8bbe800f00dc00380cd0029001e0108007013e00346c18015016602a401b8cfb1b320f640088d9d1b12363c5c68d9114a6383a010c007013e00346c18015016602a401b8cfb04e600845f48d8880433664008cbb91b2a0f641ed8d9d1b4214ac07440078042001c5ad8d88800f015400a80b30022363401782ed03ce015400a80b3006e33ec03380350006001a017c055004200346c1802f1686001a01ac00d1686360a003c0111b1a01540068d83002a02cc054803719f6014c38390492052414c3199057000e01b40ea8369069a142c1b28d94805f00346c18015016600dc67d8079012e362c112868080230154010800d1b060054059803719f636140bb86811b1e09cc17d801100f21c4a008c00d1b0600546c281771b3202cc054803719f6014c38390290c6600d40368011005e364a02ac0150152294a017c3771b362fe46ca4021801a360c00a80b3006e33ec6c8817d005e00846c4402f977e00bc6c48d99006e025467d402f801a360c6c8817d002a02cc01b8cfb00432d1c7074011871a01b2006c00d0022047c01088a71b2100860178d95001a004408f81d904e601546c488b5002a02cc01b8cfb047a36140bc8d9906ee008202ac00d00221f0408f402f969636646cd800d0022047c0ec8273002a02cc054803719f62dfc5be838d1b0a04fc035828905220a146c48d91188208f40bc850b00431cf46cf401580be365400a802107de2dcc6ce402180be36540088061016100566cc802100be365401780151b1208c401b8cfb03d22f4c02a8d93006a0e0c28f854d00f62eb202ac02100be3654030802f002a3624118803719f62f4c0298011061a0154824807b1b2e0fa4058406386d2187a02ac05f1b2a01541af805500be36541f48d9700f60d8c285806280ab00dc67d802f002a36241b4805480c7008401780151b1208c401b8cfb03d22f4c02980f8804336645e78d9d005e00546c4823117a600dc67d81e900c600846c8805f1b2a01841ed8b591b41018e006801103b2047a02fcd99005e00546c48231006e33ec0f48bd306ee0f5c45a861c802b366402f801101622f246cf802f048600545f88d94802b142c01b8cfb071e00bc5e980151b420fb46cb8cb90dbe18f4420402f9b1a00bc6cf405d8f3a423c115402f806e33ec017850b019e00bc00885110a2636843a88d94805f00dc67d802f00be36240f68799005e018c2ef806100be1a3c02e82a31b2a00dc67d81d71b31018e6c7802f00c600dc67d805f1b1207b402e85751b2208f4010402f806e33ec006801116fe2df401781ed1b12361c6c78ff7211e068c14783d3050615d459f8d9301ae1f6c6ca40d79b260fa4091402f81ae3684008802f021a3622017c10f01ae36840088ff7005e36548798d99006e33ec1be800d16fe2df46c3908f0346177c59f8d9302de00d436f863d101500be00683ef06ba36646ce81a1005e3e7c0ee81aa834300dc67d8d99071e202c31e869307563612087c03719f6043c067c0cf1b1104560d681e0821f035c6d08011021b02c411f803719f60f4c2ba810d1b2a0fbc1f48d991b3a365c1c7824d03b606040d08d911b160af48208d86821b0df430e40d7806e33ec0088d9901622f541c783f107da36546cb8cb90dbe18f40868d8720ba035c6c4410d9b3200dc67d83ed1b2e0fc46ca8cb90dbe18f41f98d9d071e2f5406b8d890a5201a401b8cfb001a2dfc5be8005006a364c6c3908f03462cfc139829704d1035e01b873719f500de008805b006e368408680d70af602c206bc10f1b12367c0658d8d1b32035c6ca837507ae0434285805b001a04543f286f1208a0d4c0b7830b1b26365c020881f22ed) (ReplayFast.packedGroup 6 0x259e2b2896c8e1715a44b3447f8e1611fa547c1fb180d2a165428a8f07820ef46e14a8f9df60f246e24a859b8e3c3c1e28efc901b17147c1474f893244fa344c5d104d10a5e3a782470e5e1a24406401980320a5a53bc0191f21103600c840c881f006420744a180321282082c019020919ee00c867a8e570064395461d80321872339c0190ce518be00c862e844b006411243af80320eba11fc019047d002e00c800a94a7006487049ed8032458a4eec01918f5070e00c81c293b7006454749c980322c124d6c0191705264e00c8ea2931b00648644985803231a24c1c01916b125de00c8fba92df00647c940b1803202c2016c0190059102600c840892db158455148298392163a277c8291bb913b627784ed09e214fa4abc4d704b6409c6d449258ace157c4b449118bf22aaa048c091218a010c21848c1889e2a5245fca8b06522a92264cfdb099122ee2fd8f84916b3b2413b8e22914f03cc68048999a3e355c25f8d5291170ffc29f488783920232442c49119590c6e1eb835080c315bc737405b8aca0c6a00cce4900c2016c7328018908317ec328465789ae035a316c44f0c5a195a277c4ef109120be0bd8198904b11947a444cb892a132a40fc5611ca9195e227878c88c31254230459f8b3e35ec7e68f508b3f195c2cf8d7284df149c13785970b3a373a406c53d1ed1202e2d585ad08ce3222402c56b08d6332a400c46901291fce27281a30a051f8e4b68977089e25ba004cf1d1e160f8c7858e4d1e2e385c0048d58807b00f403a47db8c2605ca0f3c1e70646271a3cdce5f1bae2f9c7004791891e125420846dd9c46398c6ed8be71c0517ce73184c11ec5147e155815c822f0c341cc8116828b00fc0d1851f00ea02a482e81450ef61e421b7c36f1e9913fe7a08f5506d63d820fac28f01e6420a0a2c05b007e068c0fa851f03be41742f985230c0e418c0e08791028a177c27f81bb0f2a2e2413086dc828b0cbc0a246dd8dba244214bc297081a2e5a2f9c03f20ba068c3cd81de822705fc21f81130be51f0616182be8a3f068c28f81e08c47174431147ad8f5a10fc21c8f228f5b3c9421d8f2e8f332c045948b3915762c52207c105085d10362ff85bd081e1034016451f8a3e068c3c8c03f038213843f9451f834607840d1803f0f2213fc0dd9165007e068c02d908f07321e6c3c8852303ea1e64304851f0f2d1e6e0d1863503811e6619690c901d6458a3c8c03f18b91df615685dd2179011602281c08ee717f452b476f8b8a4022126c1ed071e09323b4ca07144a0d3450c464d8c9a222a27bc4d709ed1d8624f8a948eab425c2f2475185820afa3a4c1650a991d1e0bd817f1c111d063a08e5f09762b223a0c4bd15911cf602083408e6f276422789cc8e6b0fcc2c2472b9d461f8a389c52704dd19ee2b7867b02864322388cc8d17c91bbe0c383eb1fd200a480046e58b5e16e429746e1932626342b18b2e8dbf100c13a46dd8c2a41ec36ac2210b111b2e30b8bf686ab14ec1aa44f78a7a13da350c56521691a7e840908a89e71704279425f85a21b2c12f46998b7e37c2348c8bb08b22282347ca7711851a0e15881388d030b0c16382e68cf719ec280467f8052007c084467b98f606e4284467382862f42326c64d112119567d88b748ca741fc4d3425f85a2097a326c2d1110909e62dc82788c8b064c857462f8b7209945e8418993ea221c0798a4281cb03940c446238ba62872082c0fd020a00b230ec1191ca101fe24c807e8be70f8c5d9400f8186003a2d2c0c31779167e1ba9132842b158c10a40bd817a210228fc6010a3d163e2758a8483d307a482d431988d20c62240c5a5090105be156816e8af30f5c5ab41a9835220122bac0b5102515660188c4e87bf15b41ef454d892231e229fc5c30b3d14a62b689f28a4f170c4e4451f8c16344a28dc5c52239085e2b3821687bf0b1c1ef44f584c6255a261c56b1a0512860248fd88913011c187833c890f15ac2bd835b1a0512164178f04890316ac2dc85b1035911f671e878c888b24942a38ace83a7198c4d686f503a611e2220c46919450fa60c9844087cf1b847b543e588d63efa1f0c56d1cdd0f362a485d9069a135c0e7851c8777175c706439b84aa33921aec073010e03321abc3a70ed20e921aac4d713d50c76164907286330414199842e862f0cac215430389ae146a169c5c90f210ace2e58f5a854b150c0e78ec085230fcc401428f81e6107a10cc0811ef20862146c2c507650a165fe867284d709ac18b4279822a0a8a13ac3ad0e22156207cc4d701f109a62df8c64849f171432e86050d8a1abc55884f48497114c87e4249955a2a842298a94847f3eec00a423b829612da11cc3d70e5508de0bb8198844b16e4132826321921fe2107c15502b6061c24641fd841e39c20f3c9b903b70ca44d941d9a0ce0764191891483b30ca483341d785520b0416d830083ab0b4452f41d3877a0f0c3a041d1898a41545e241bf9c1a18bc28d41b18aca158459841ab81ba055a03fc07f035611ac58141ab80fe06ac235910a835b0c5c1b141ab835601fc2488495089206b423583f91ede2c5a0d6c46b165506ae03f846b167101fe03f8491162a12545948425089211a45558b0107f237f42a2853f166237dc59a407f80fe12444ea8491089215841d6846915322b9c2e89175182d)) (q (ReplayFast.packedGroup 6 0x15ac869833509c2177c285822506d21724139839d072e43c40ee898d081a0464256811301d6312a274c32109ce273431689d889cf25ac2b08adb1c862322223c56113e9110e53188911c8626c2089c5570b46044c2fb4421832644d2207c56b0ff22d5428143af884216f200cc01905110e8e25a83470a990d764e18164863f1d64114431d868614042db84e5081d0a862dc82a0863314242818301866e27720d3c5b9034d0bfe0f0829e827715ac09d42a18b560a820d3c1a70a050bce24f8b248547181c67242a182760a8a144d17b22a904ee3f981e08033178c02780250ad637dc83d804d09c2177c00c8343148e07743cb82988033013427085df0b923cac19d8c9b08ea2a0c18690f1028a17bc625873b00320a0c09d42878c0220a2126d0c500760e9a125cee10eb906c6247861882db2fdc0b68bb707e63f52085c01b01190286057857c809f013c033c067127e150459640678a72151c4a0404f809e0aa405082df02da15ec2c0861300ce2fdc5a34067809e028415482df02da15ec2c0855d05b6019c0358b5916f5028602782a901420c043658b468143177c02782a9021a02841608d348143019c027806b16b20284154810b12ee046c2ef82a104b20c748bf85bf08222d5c1ff84ed063d043e7dc891e8143013c154857b17360c02033c04f0552043c05782df02360c04033829d01420b5c305852b168e11a41ae410f809e0aa42ef810f02db25dc3ba8304821f15ec2c08613021e2d1a09fce691539043e234835b169614b2085c77505fd019e5cd89c905be0c0202fc0a71625013e5a3805f009e0634143818d0499013e5a3806700be013c2bd846902160e9403981850161042e5a3806700be013c2908185168e019c02f804f0af611a42e585df01620b9c039860104c20e9c2de842301b304dc144813e809f06c42348ff10bbe0b9c2c380d9009e0e945a9874902d9036623485871fe2172c2ef8b210a5e2d4c2db84e909ce0e9c18c861d020a04da02fcb4700ce11a402f810b0af603640c583af08c23bfc1d184ad03ba148c20485ff06b9042e2c3810f0499017e5a3806708d20bcc2bd805f02360ebc769839f1dfe0cac6fd81dd0a460a6202fcb4700ce0bcc2bd8bb708d2172c0588073074a0e9c1ac8c23075e0ccc6fd861d16b22d5c02f84530496260408543a388d201c419983a2875f0d646118ebd0b760c644c942f3968e019c0d883af1fe211a42ef8587009e14b41d28b4b16a612440d082f2809f07741ac835b0a4a04144c2900b16a60a640de8333009d0ebe2ef852f0dca16dc153831902320eba20dc985019d0d762e5839f1da60cac4f642998b9610244f642878af60362126c58701b2072e05481ca80cf019c5a3824d0af6061c06c424d80ce093405480af0b0e072e0e5896e849b2d1c03380d90363161c087c0a71a51036625a84b708de444a033cb47176e043c0d8835d02ca0bcc5a38b5903622edc2f4875d0df203640338299050e2dac0398b5708221fec02f410f80ce2d1c08780af05e60594173410f968e447c06c8067050e177c846810f04990d768bf8b590bd21d7437c8b570822017c40d878d09e20c7e4f78e43118505b62bd835b05e606842964067968e2edc0b680d9168e177c13080670c022d640d885e90eba1be40b282f302a202c4039831f0a46308c1d0832106ba0ff420c8445168634aa1aec48d0c1e16f218fcb9b16e6161a033cb4716b206c45db85e90eba1c3437c8b570822017c32080671619093612682aa85e715ec1ad83f4849b02c44c2835c83632edc03540d9968e2edc06c816da2fe01ac093cb590362327a06ccb4716422edc03585df16b209cc1308127059e2dac0598073049a1c845ab8b5b21fa1d743ad87670df21c0c36982f105e6090c5b380cd082203640b683a1008e054c1d740d98c020da42858345173e0ff4221844702fe1e3420d80d920d60c7c332866720061a4c1d58d3f0d160af46a347218a5e16dc7ea8b2e849b2d1c5908b6b00e601ac5ac824d07420c842f4875d16ae1be43c684119252151c569424d8f262d1c1ac89d516422dac03982e104c218040358b59049a01ac5ac8b67173e104439081ef0bd21d745ab893b125224fc37c91188f2727545a38b2105c201ac5ac8587049b261485641278bbe05941308601168e2c845db806b16b2142c3c982a722d6049c08d85e9074a0e9c5be875d0eb60d6437c8703016202cc1268b9f07fa042c1908341009a1064557817d123909366598cef18c6336c5b78ce3030208f41264b7d8a5e2e6c2c384e9057e2614102406b80d62d5c2298aca96f745fc64f406b9a8a113c22c806a96e70afc4c2839496d70b840584b678c1a1622073c60906b22e7c073879096c7308c75e4b5b921e151c53c4b598ba22d5e57c85471265259e4b38660969713a45a54b51830e12d25a5c5b709ce04142164045844e01141144b47831e152c2a2893e968715842224b3f9b4a10b2250c4a108612cbe246816521192c862bd835b0a61252622e854512912c1662d89d89577063405846598ad20862085c5df07fa16dc2dd816d054e0d14085844684cb099432c46cf8d9e0bc2497c453125d29062fc8b3094730ffc079908493ff230454641d5948227fc52081d51471290652082d1141d2ac670c82a6954b170483e4aa3893e42ba4b6c3e10555) (ReplayFast.packedGroup 6 0x248214fc7d510b642ac4754289813e0a4c81a409f831e095c14785f90b7e181436086510e2e3ef4006844906320a2404f8547133e09b4138859d01da32c44c58a1e813f17e442a88e111fa136415b809f04da13e413888f303ee096419080ed05820afc2178cf1053d0c662fc800d0632151c4cf876f10fd0c6647087df11f90a3e2fc85bf0ca21bec38b81bd001a0a3c1448469049a0c7418c8854863b00342a3896b133d0c660408db0851f0034147865f10fd0a3e006828f0a8e390c4cf428f91c223f4194828e852717e47208a408513003447b8a1084af003451785471201063e0c78288849716fc12585e884930c7c113418f863a0a4c12b818f001a15bc0a184e1068633b420483190bc6283c12483fc831f0a4c0c7425784ae0a4c207800d0b7e0ebc48886050d5e43dc4df43af8bc600942df83ae881f15a42b08968875f2444506895310ee158c1d1c2190486339212bc2930746095c48885bf1f320ebc2a390f713710ebe488891511a229744714257801a0a4c504854704ad0e8e492870a85270a4c2b6854b063a2d1c0a18343074600342f182b1020a3fcc09c84490735088e1118586874704341494195832a1ee46b183811ad90bfe6a88d5306fa3c12149c293056a0c72149c29305fe117449184550bc637dc1908025001a252c5028e7d114a27442fc83ae85ff0034149831d0c460e8c4ea82ff052627546fb85e3064200942a5800d0b7e23ec467895d10a90bfe17f8c9e874737dc2038491074615ec207848d07de130a207cef909850e8e73b8407092212340c383a285270c74149840f0e9e2522207c54505260e2c1c2854b0b7e236449e885b0bf2432a149c5450a960a4c46c893d11d617e42b189ae8527151414943af8b7e432c1c589ae800f02040798006863b0ebc2078a8d0a960c72207c00d068d0ebe1d7845b11810ebe00683af0a96457a1fec40b137d0ebe006839b9206102c4784347939a102c50b4335909231b41ff80f3133904de31185e90eba1be43c68a1d026e102c1ff89d8863b115448e42ff8816253214fc1851ee90a662b18c5a8527003447e854b1411095e00688f50a8a23f2112c5c909fa0eba0cdc2cb05a505b627090f1061a291a00cc32f003103362fc8b34809f17e44a1401989c20cdc14c400d801a013c00c80cd023b15ac2c0811b07e62eda006c04f0ad60064066800d0cf6160411290d30bbe41ec2438525083604745db846f031a2d8c1d240fb90c21504462400d809e15ac00c80cd0b021624112800d04ae2bec06590ed0ad6434c2ef907b066a0cb45fe81bb068e1fcc0cd90f118960e5c3c884d2801b013c00c80cd001a046c05782a902d9039e24782fe801b0e6c2b585810b1208942e490d30bbe41ec24380b1065a0b7c8b7800d21e23af414f80e705f9033600c804f0ad6033424a8343052603ec0a184090633041432d42ff8956133a149c01b066e0a4c18c40fb809e033407d828885270d0c2e485010b6e16c42d584a081f715ac1a185df1bee41ec2708718819b178c027802500320334144804f0ad6326c6fb84e11f62103c66a8ce5009e37dc186863520f6177c87885c916ca094c11080fb0526260c8088609099d03ee05182d3091e056a066c04f1fd60a2200cc0fb0032013c06683310865033607d80cd009e006417f867b0292311409d89d50bc6327c2b0879885ff04ec62282ab022503ee00c804f0ad603ec0eec33108d20c7207dc0cd01f604ee0ee813b08a60ff20eec459089e2bac2a0892c81f7013c00c80cd188a17a43ae86f901f60c840ee867b05fe14b427342ff988a17a43ae86a70aae449a07dc0fb019a013c00c82ff0a5e31142f487670da641740548759015e08942b585c90a0216dc2d885ab09c6168c33d8119054e0b3c17382c3057a08a412182f10885168e57d884d0b0e330c1d0452f85fe02bc054804f003203ec06682250ad614242818a9306420cd45f985ab13ba078408c82a7059e0b9c622852f0bd21a043ae8767045a1be436982430a5a0bc453145578bd21d7437c86a7026e1e342ce826d13b1139e27389cc8a73158455e452f8bd21d7437c804f0a062774296900d214a327a296c0830f1a054c4e78e43114514ae622811287fb2b142a0891e82772acc2a0891c823715ac4014113a2fe38b464f40fb809e006406682a901f60cd42b5811322fa04ec0eb810d17fa055415482df02360a7217fc04f0ad603344014137990a1062089c2a10232277207dc10d073608942b585c90a02406c2db85b10b561394150884d05fe2de42c083f10741033600c804f1d9a13842b590d30bbe41ec2928113019a03ec33982ab22fe04dc29087370a46430c2278a4a8337066c6724137809e00642b590d30bbe41ec29282250bde04dc62540fb81f625fa09bc3fd0032013c2b590d306423b34155917f1c5a327c42485d11571033602780191d9a15ac86985df066a138411285c9019a04dc0a1840d13aa13b627685228a4b0e640a290f08a472b2c2298ab889db116422784ed13a22bb4274c5610edd04de02780190ad6434c76684e8819b013c00c81131d9a41ec2b590d3066a121c2ef85bf218a06ec14287f321e20e6409b811b0162033412181dd0fc6148439b86910102086400385f9202514864918459201913b6768889a83bb38b427389cd103a2c12089c019009e))) (q (q (ReplayFast.packedGroup 6 0x9de7798e1504ee3ac2159ca990ec22a8214fc0bb033906560ca859e85330bfc14c4293890a0a4c6be8d528533356478b83771e150a5635c86f685271fdc1b58d4e851f17fc24982d2820f0a3c0838a348523064c747428f8ac2001c2df85f90ca21d7c31185e68513218c0798970820f041c4fa800715ed0a162cc841c84eb158c72a4257a23e009211fc67b004908e6569844f15f108c64ee917c806f00dc4e084531389068e08181a3020908662f3875d037f16fc77041a384ce080c29a81aa820f001c2b085d30bf209a207fc10701fe27720c7c4db0ae60d3c28c41758ad2256a0a6c5c51dc10506300896c827717147a940c58b160312093c4531bf9044e05d823881cb0a5407241098b8a261a07dc5fd1eed03a62eb81be81bf158413a40c58c0603a2060c0c1169d00460bd8010813f171481340718bfa430a033c56d056501764ff845508b62ae201bc4591331001e003818f00ba15b40ee803700cd0116198901a806f001c086805d0ada063c745850b0b9600342f182b100e20b2c24c80fb006e027c1728c93008900de02e80070ada00dc03840458afe0112038c007021a178c00682b100ba15b40c78e8b0a1601c404f82e51de2044c09d857b008a08848178e071b820edc08440459de215b410687751db2049c02280c51d4a067c11880de82773bc408683690b0e0a1477b8253205e423c1ad83db01623704752817501720cfc6a683c907820e6477c8f1e82270034003810d00e20b9402e856d031e3a2c04f85e3043104261e08eee80e30174003856d031e3a2c006828f0212423c590813704ce01c40e04109800e0a3c12982c30c0201742e5856d031e03ec2bd857f130a0424045822b040611a409d84290226041209dc469081210bc195814d005904260c7805d00e30ccc2348071074d037e0f5877080d711a42168469062e041202ec05d000e063c00685e3021a0ac406f806b0b9219ec0a1801b005205241dc8109015e0ba44d680a303920a3c0d1902f0282169c2a0813b0735068e00680af05d2406c09d8321001a3ca42f4875d0df239fc2d391610a8245320a0cef11dde0f046e041098212037e003805d031e01ac33d8487051e05044c2406b80ba037c2248e8300d5049e3ce81df0346089a07dcb0f000d0116105804481bf0a4c09340cd8a46116482f405d800e017405380a9083501760c780df000e15b4006805d019a04ec057896f08921342066c18f000e0a2433d801b0116003406f856d021a178c15880cd0b020fb42378f14819b0034003818f01be0a3c12182890cf6006c045805d052200340038f29021a17a43b386d3058645fc89e80fb019a095c11f4291801a001c0c78f29021a178c2f487670da60ac4121867b0052006c05782e90522086c4ed80fb019a095c22142918cf600a400d8143203614a4529868d03563132147c0cf000d0a260068007031e037c033805d8ada15ec5908b9b03be2e5402e424b8ac22c6a11fc5611216150453d4137930a086c29a40df81be0426003856d1005037e0c7800701be033c5db81871309037e06f818f000e19ec00681091bee0c848bf84ed026e0d1a084c14d0161037e003856d031e00342f1823f0562092c067858108de3dcc5db8985031612c4341813d0cfe01c439e810901be0e7a125c293001a188c03585e90eba1a3c2088b571c86258c31684f113dd08fe086800682e717f42fc8904819b00345198541120502262009090800f063c003808917ee184c5db82910b010226044818f047e05cc22480cc847f001c03341739ee20cc404a84e50e46406a044c089019b001c716800d1e5244f412591370199022609d8007831e001c88f818f0112001c76681730556003417285e3037a027c10cc2b11cfd05ce0c78089000e0aac006823f059212642198103174a05ca089c359073d0226003818f223e003400382ab22fe044c39b852301120862089c00d000e0aac3118112850b423c298423f814e02a4175823e84af0bc417b82d10326293a10cc4591455027e00685a10a8e2d6c04f82d11205027e483854714a1022687b86af0b7e102c2908604800f063c0448ecd1bee41ec19090c5050a0034003895912a216fc04f900d158625c204fc86704b642ac07981f5089e149c2b08978800f15ac12b8007129a207443a85bf0b12090c10c40078b7e43dc20586af1f7a0a242278007013e22a2144d00d214a181212bc00d04ae266c434899d129a2074227833484af16fc12b8879110221ec2fc829884af001c8068a130bf20e8a04fc5f90ac61942044d0d5013e02242a3898e8113095c2e9885111b2233446d808904b617e412591111f56112407688d31962235446b4257801a25542a388ce813f178c006809f056206f40c785bf04ae1124126828f0512151c4f790f70d5e30b43024289801a027c2f182b1031e095c224824d037a0a7c144885a853f003404f85e30562063c12b8449049a0a3c0de829f0512214a14fcc2d14b90a3e0de800d051e151c144887e851f2154144c0811b55095e0de82570ba630b464f4257831e0a3c12b409f831e0a2404f85bf053e151c14986511f7a43dc15b84611b5e278a15bc9c7089e274a14fc18f053e118415b829314ba24bc49b42b791d2114c473429f853e24f44fa885d088a096c07983290e250a7e2df85f90ca23ef414f88e514ba) (ReplayFast.packedGroup 6 0x291a0f8d0f7048e07c210ac247042910d62ef85c90c0200641308b88842b085421a864a8cbf11ac312465b8372294a175c1b9036e00b216bc2eb1a4d08262d585b904120b5a205c691081519566a68ea503da3bd2321c56b0b02437c1f68e770ff118d632989b08c5f016403d83dd209118b6026804713e5188e15582068c43114c585461d85ca028a30ac5c50fad182e29e84d70a390f8e815901d087e0f8c6a481b48bef0e3c1ba8d5a8bdf3adc6af81ed1e610e1e1c381568bd341bc138453787e614da07fc33101fe14022e7c79b1c3d10262db8ced081110462fd84108b4715ac0ee459f8bbe37dc83d816d009a1af21b6c36d228516662e185c5136516562408fef0a010c0618080fe8b270eb46e9458d875a3a4a2b9c9450a7a2cda2b1c0f3124d155e4b980f310c9155627b8e3d1a151546424859915490dbe2e0836e87cf3b9c1dc4355864a0f9c1aa44f987fe175429f436f86de164c2ca8f8109f1151e4f3882d139515163218e948a83170439245358406008a297cc1313e9106e65a841a8a5b16a4698452b805634ca28bcf270a2e3ae2293c25b147114962fd8934860715c418140c5800e159406245238d32162c2cb8fe2860714f418143498ea60d220c7c5d5031d141e4058fe689ff17143ab44e78bf63dda265c6150fb50e8e0618554872717144ab431f893a1d02131c2630c5d082610482a6818b03141d1826885f32a447c742f1a13a20f216fc32909f50a8622e8fca851f3ecc1d5421985920dda08cc2cb051d01762ff840713d900d683d805d04320b7c33d8a9322fa00d408382310b5616e40f0811904cb42341534231828e19ea10cc2f900b906fe2fd85f915c62c1a09fc5611c9e04fa02ec21900ba01140038c450bce1d740df8e2084330174022856b006a001c62285e50eca1bfc11882190642141c18f84e30542099413442a185422752132c561078e29fc46490f91651086662285e50eca1bfc13287630d8e086459a8aab1ed62ca2118c05d008a001c11882f122fe39547f78321097231142f287630d8e1d743538413088e15845808b35155629541c9834d20e20efc076827b0996431c41a8f468463017411882f18ad6141c2db88248463017424a85c90d2e38b40038c4504622754134423180ba0cdc0a9823085430414442426595e229b454a8421115908b62b08ab480bb0174066826480bb311416f856f000e172413285e70eba1d6c35d822d05e20174150851f0a72139c2238ab915b6154427f42f1858606c48ae82a0845b09942278c45000e179c3ae86a705be15bc116805d05420bc42238c1f11590bc62b08a4880bb17240d886cb00b908b6132844f20360b7c2b782c3045a090c54981e10b9206c40838261188a00d400385e705421d9c369852505e20b3c2918ab08a4b1584534426584ca406a278c5610311099600384f1188a001c8ae82648a3f158452144f1988a0c842f2875d0df21e3427844ff880604ea278c8ad1c862762116c5250459139e5228c3713990b7e01a829c8543275413485cf118a27c42738ad6853b15ac22c8ce484cb305c2fc881d214a13fc464411d881e09a201ad07b006903fe2db80ff19f900d608e810705520a7488f82c90b9215ac8be810d152600d41bb81e10b560b7c132851e823b041c08e829d054225941988e6b0aba149c16d917f019a13c2150c1070a4e339417d82db0ad62f0415042798b6e16c413c4527a0f6041c1548035a2fa2a4c0f08034823b047414ec29d0a320ad402e829c8a33337c28c8aa08a27248c22e840e853b0a7417cc5e300490a7683d8ce504a2041c17c856b05520a7429544ed8ad213b214ec2c105b63e3c70383951c320a7217ccce504a2406c28982f90caa33942f18255225a450217cc5131e5633940838255225a078429382f9006a45f2293ce2d0b9215ac0d8917d09aa160469685711266250c36f89348a4b45245f945238b5645f2290c73509690a8615085028a33115457845138552041a27fc0f321b22ed42f244f1800e395208ed07b023913b62b0886289cf03cc34c44b181e621c485544a18d4e43da22dc45b08ba26d2242cbc10269116e4e88455136d11668108580888b106480641758ac205d2221c0af076910ce2b08620883b1004495425f8326097a20dce1b158d105657f8b2708962b62152c34d054910460c98aa2881722e444f844b11550ff6057815487b73f3c1ab43af956e2b541a68a8a86b30d6445f43a38b1a0d3a1cdc8391a210e361918aa6835734e40d54387840a34e21c2c2bf1a720ba21bcd0470b010d261a4820e81b744ec06d43778bfe1ad21b7c65d18da2124362841485a3293c53a82d114550d1e1a38b2486db3d3c1c787c91ae10d861b6837906c23cfc1b98f3886db13fc1b78f3b06ea3cda1b0c37f06da3d421adcd611e5a0ddc7934227a19a089a1acc32506462b420d8c5ff03610d3e2e08eba868f2c4424f8afc867f2cac58b849f16050cd61b085b4866702048ab42eb9cbe0ddc72e420186660bac1c8838507163592091c123040237ca199c2eb06660e1c1bf8d7a866735ac1c68f3e85d70bac1998381070635fa199cd7707123d8218fc56b09ca141a17fc2ff1a750c7624a8fa686330c6428885131e190c66754850f1d690c5e1e48dca85ff3aa41bb8eac85d73d0479d838f1acd0ade17d82050ea1)) (q (ReplayFast.packedGroup 6 0x10ec0bb8012809700f475480051d5e169471a403d9d5a00f46d983c1009500f6001804316bd00160028ead007a3a9c213803d1d4e010c0018bf3122e01cc6d9400588de0012021cc5918aa00140368db30006010c443406d800a057c25c81171d4e01b469d8e351d5a02fc060c0b50aea0c1c31c8eb10cee20ba05fc49709a6435c3e382fe80db38d47568005022e3a9c036812f1d5e057c25c84d1017a3aa41b983d70ab205dc11b843b002619c205ec399168101b605b8e3480973be47554037806e151a018c671048a0672009d01d20560d440098110800b3ab40028eb1017a3a9c01880db060e36ca018cead000a3ac405e8ea7060e0322002c04b1d5e3ab4018806d02be001470581211a7638d41b4828f09890016036815f1d5a012c757803106d205fc21c80c11a7602fc81581111c6a00140e840c180da057c75680bd1d4e00c41b483991d52030471a406d80da38d205fc369017e0f6425d8cf680db3ab402580bd1d4e00c40368e0b06d204f41cc8ea907c62cea036cead00963abc25d803106d2048469d8011875605ec06186f10de6004431b86770aea01b414f8db3048a399c5d58ea0817b3ab401ec03d0179036e0018b5e819305ac6d9404b9d5a00c409781251c6a34ec705804b1d520e5c75380db01923ac206dd0a30c7219dc06184bf046e057c05e40c983fe1ae2063c3ef1575012e71a81251c1605dc0978d3b1d5a030c089843f1d62031c02580c8805f000c01782331d6a260c752406b9a7618dc03540c99a76014c018836903fe061c75580c90c6e15d40368db31a3a34b40b58baa81930f5c001862f01620fcc75a8673046a0f0474f8ea1209e36ca063c12f068a0e8401840c1818612fc1f18671046d02f600180c080d715d40368db31a3a2d74696403180d6000c0188b5f0a9e3a9a035c0311d4e00f6756816b0d7500c6001804b007a3aa405e8eaf00623ac421b806a806302f40188eaf150600f47548ead06e62a54347811f01b502f60978d3b006238d40928e0b08ea00f475483391d5a044c21f8eb10ad6439c1f990b1100501ae54a837b017900f6018804b0ef100c6063806b027a00c4001803c80d7031c018806b1d520394081861f019103965a08cf1095d03262a68e1880d7031c7578ead06e600c471a84c1154100c60818369018e3abc7568413000600c4754839f074a0f5c5f981211b6638d470580b90982117c3848bc68063040c0638031074e33c42538fad150900c608180c71d5a000c211842917e60e646d980310f0a1b2a018cd3b006201ac7578c5518b213d406d8b611d61031e2138ea71d5a000c08180c196be1aea05ec0751a7501ce1e0830f1d5501560bc81771d4a039470540039d5a02f475483d7062a36cc0f48eaf018e34ec71a80c91d4201cc35a80a9043e2f1400180c11d4a30ec88980548183014c0608618843f3ab405e8ea907ae07a475780c71a7638d431e8693096502f61178ea7018e34ec18a8db301923a8403986b5061a2d242858eb31a3a02f431d867d043d08be0f480c7062a36cc7568321045e0ef475583a70c3d0c5618a8072818f3ab40638db30d220ea2351c6930b491a3e21d85598242382a2a7c1171b650ea61e48ea683d301cc0f48db3062b3ab41e08eab07920ea4753430787820ea475541e98d6a031c0648d3b1d421b4c756807303d23aa40638e3501923a841eb86b5016602a431d863d0d461a4c1fd84b91a3a1ce402a8ea4845f031c19080c90d6a0e8468e891a83d301cc35a8ead0f8e3a9c75981e91b66031c0648d3b1a3a3a845ec863b077a19f475587850a16087e003854e83d301cc3e38ea7022f0f24756407380e63ab475884bf1c6901ce75680731b661b2c75680a9079239dc753407380e63aa475881171d623aac03d8e3501923a8402c8ead0d6a07a41178e9e83d3399c0e3c21f1f5d045e75683d90d6a02cc1fd8e35018e34ec75686b501661bc4822801101923a840638d3b1d5a02a411a8eb5076a0c1c0e3872880e73ac403981171d560c540f48db3019215620f4ceb100e6045c755831503d234ec06585599d4208d45c08eb483d33ab41ec86b501662dc435a8574822f3ab41ec86b50d7a1bc431b81171d420324065868f1b65045e35a8ead0dbe36cc1de8ea703d2045c69d41e983d2156236fc6b5018e34ec369c0bd1d651af635a8ead078236cc06487e51d4101ce7568eb107b201cc6d980c701923a8435e8d3b1c6a3ab435a80b30023014c37886ed0c6e004400180688d7b1ad43f28eac80e738d403b8ead1d621af400880730d970f04755407380a634ec039861e8d7b1ad475680b30c660f241e08ea71d56187c1cc88131a751ad675680a906d21ad4757837f06e63a9c3bd8ea88d6b1ad405486bd17f23a9a363c16116da2f0a35ecead070634ec06386bb879236ca35cc3bd1d551ad675682ff1d520dac7538691818e1a446d946998252382a348cead01520f0473b8eaa8d1f15d469d468b8fe6077a30cc6ed096513fe5e68bcb0c310e8e20080f309fd09be2e1826e81ff03fc01242858dce0a12117c22f07451a0e05d876a824726a452c81231119103e2078846866b0cd41004681910603cc50a412381e6048a339c07916d10b5e16b867306fa0dd469146739cb60e3c690466788ee12b22abc557129d09a630290e304d1199627085db211e) (q (ReplayFast.packedGroup 6 0xcec186832119aa112459b89f700c630bc56e4049805e16ac02440738ad616ac83c402f822e15ac09e8465005e14040ab8f2b022204f408b856b005e047c0518465193611c403987970b9216f414082b0814704f423281170ad600bc2808fb1023e33540518471004a326c2e485bd056209840ad411f805e012609e8471022e00942b5850108ca055c19d830d19aa047c2c4829921263c4c0038aac805f04f423281170ad616c4272802f05ea012424b819b0375012627084e50ad6078408b813d0b6200bc08f80491c3204d4088846505ea17242dc8b89090206842388449056206ec8b582cf019e090c849819502462ab436789be822311942b5912905e9012609e8131024a16c42e485b908ca045c0178b8909c212040d0804904f2041a024c13d026203b4232811708e2112473d8049181e2afc56c83af075a3c0a024c13d08e22cdc08b89bd027a119423889f513be272c4eb83ad06460d34799402f823e04f423885b909ca006c017856b0a1206e402484e103c201cc70c815b026a0e1c15c82c122d101ce08b8024805f04f42388117004a0134023801b09ca16e403983df040a00bc0ad4073827a138c08b8465122e047c0398e19026901ce08b813d08ca006c270856b193611c408885c90256133c15885b1041206141e5406390be231c458889700e6150c0314157a2f2140a09ec11109a1047e08b81110ad6172408f8503203616c42dc85ab00822bcc5c4411f8546045e0888bb68227098455841118ad6061c61d896e82071a044d040db92ee0b3206acd1d1289034e1728a9522b602e2064c64b088d031e2248fbf150503065408b2b0326232a05fc2c90452080c00240bd815e02a44b740bb815e072a05cc35b0bee3c841be8d5c8157073c001408b809a0cf42338b9880e722ac1a6889680db16dc27e843080d7106c20a4069a1a639ac299804d0ef1018e1d68f4a80b3001c3444055930a3392029cf8b00871cbc357826d0b2e093a01ec24f0a5d00ce18f85f3159100be3a882dd02ad004659b8a37001731ac77a4003800638d2002c2bd0415000e0028de3000600440bd8ead0182030c25f8db3007a3a9c5f9815f033219d4819800b1d5200cc039400b9d5a03046d9803d1d4e000c5f98047011a0b2c017800b1d5631641868043067a126416940339d5a3aa402982ff06e600ca029c00b1d560c2c31b90451d5a030c0028de30636014c8ac8d3a805f3ab40058eab217201547548369018236cc0088ead097e05ec0028de300060e6469d8069005d01561b480c11b660044756817b00163aac001830b007a3a9c02a8eaf086e0c6c36d867700d21fa202ac369018236cc0088ead097e030c0bd8003073a01ac33a80690331014e0368010806704a4757402f80662f1482a87ba8023002c755801107aa3ab2008ceb1005e3ad41f98010805f00bc0608db2805f00bc758805300aa3ab2029c0631d4a09040bc800b1d5601ec0028de300b234ec029803301763fe45e24059807a3a9c0318ea5048200bc7578eb1017a3aa402c8ead02f2002c755807b0006030c260876b00d3057c5f94063805e3abc75680031d62260c75a805500c63aa40058eab06163acc7ff90450de21692031c003018d0156757836906fe0dcc7538b411d5100be7588063015600bc06082ff0f2a36ca017c0051bc63ac405c8d3b006602ec03486330c6e022c0318ea9018236cc02380551c1605dc0c3802e80ab3ac404580c11b66011c0558a9500c63aa40058eab07ba0c2c0028de3017234ec01980bb00d218cc80e83530baa18dc02c844900f6000c62a8c5318ae31640c5802f00aa05e475280e31fe6260c14d8eb506261454016819f0c36034c06a86e9032d00be0058eab07ba016403d80030e0e00bc0588ea107e63ad4339904f1d3d02e604580ab000644b2055c08b06d2002c75580631d520c2c1ee80051bc6000c1ce8ead1a763acc061803300d218cc80e83530632061c53b408b9d4e00f6005803c80c7002c75587c72175002e0028de31c6a002c05c8db280171f2c00540118006061c058400b9c6a3ab4061800b1d4e3ac40bd84bf00c606640af84a71a760e0c008406380163a9c03186750c6e428c69d808b01563aa2045c00b1d4e19d431b90a31a764114758806d0af100ee25381c90075002e0028de3001603246d9400b861e018c02380bf001611a41a0400b80062e940a1800b008e000c0458149101d02fe023800301162e941878c5906760184244406380c61f2c75840639d5a3abc25d80bf1c6a05ec06181990cf21a4c03183aa817f036c6d980bf02be129a072c2c321d5036e0028de3019302e471a40c1800a378c05cc161017102fe75780051bc634ec0198b611d59018e1b980631d5102e675683a91d5a1b2c05c8063017e3abc7568e350982030469d83990c3d02e605f8eaf1d5a3aa41e08eab061e38d41e08eab017213042d286f30cee06640bd89c31d6102fe75683a9017e000c1ce912c817f3ab405c8d3b07923a9c05f85750c7a0f043498eab01923aa41eb83fb0972036c0ff8eb081b70eac71a40c9872e187a05fcead05fe018c36540739c1603440da406d886e10fc34c8eae80973394303917c80870f0419d80471b6500f635c8eac800b3ab401e8ea9000a3abc021800307ae0dcc02586f10dda18dc5af8db30aea34ec0908e0b1c6a) (ReplayFast.packedGroup 6 0x15b412880bf010e435c4c18584849700a402442458f6a21140248217048300a441d421780ee01e465786c3042d06be3e682d9035e1f9c0248015048601ec03b80790f6a084c04e86950b3a3f040a5882721a211e20d7c1af0ffd08663ff87cc8093086441b8049109d08de64887fe809320ac251846b08e6112403d8237101201246b74237893e100c15784a308e611ac11b870f0e0a112485888431fba201a11bc07b18063db4404421980ee213c2e384a3046e27a4239846b10321ff4565808f04321e046308fc70e3508de11b85c70482023c10c878684830b040478e070fa22054251844900ee03cc630866b0df6107c7c48473009108de11b87eb094601dc3e887870ffe1afc336846b18c2205211cc561109508de2e382c9011e0dda11ac4930bfe3372119c6010c3908be7ae8dd907823d82113c6130416089a10fc90d10be064c49c40a5814a2fd2102c5350555080e2018392840312f42a241e985e243da0e8c3631fde43ba0e5c5b51fde08020dfc2c9222906d657e8a3315ae2aa41ff844d1c0906861da820e833323140798ad6819b267c079887e80b3033402c800700522c046098af880b3066422481a10ba2001c02c859713aa20748848fe283431584066856500522cc20ccc1a1089e42940cc856500b106660d0844f214a0664567856100b106865808199000e1cdc11c8ab90abe13cc20b8522833300a4066c0cd027f001c09f80ed0a3206844fa819901da001c29185650b462bd20d0c5f9027e03b400381990ac2020c4ec419988a617442f489e8827f04fc0cc89e9089232c40df8007033a020a09fc19913d2112465881bf000e020c04a813e833311742298a951002114c2248cb1037e001c0d08199010506864fa8c1313a506762b2824a833315842b28af4832f2754003897b04ea1aa20c7c25b0e96426a0c6c4d721ee14f4850418b81e6035e13880d7050a1ab20c4c7270b3505fe7f0846b0ad600bc239891b0b2a05fc2b585010b5617c4099819482ff0c842248903125223c4663878c82f717ec1d141798d3e426a0b5c5d10c4104ee29d8354824b172c18e405d8b960172091c56907a103a62b080838b7e09a2005c10d0ade020c0058df720f614cc18686648107293c4f48fd70bb60b445928a2b0c961a9435883bb1275002e592856f021a27a41bc8123010605e4565800b0baa175c50c400b949e04942b7837913f2002c0a181e302f60b940b5813b01d224b42a1851682d71354280909506421acc325816b07761ab422486c9125903a609d892d0a8603a209dc3ff02761a94325417b949e04943ee87e111f628643b48543089a3d5c7608f55212a0734095813302621ccc3a38d1b09de397451380f3031e1a0a0bcc9e913f2293c041810d00160ac42358fbf05ca173432586a50d6228ac0b5c27d07761eb44964123949e020c4f48123024b281c4898a9b077642543594123821a002c091808300be02e4099912d06c1048e0c682e2810704342b7808321ea1fe40dc84e3059e0b4409e82c313b5028e66190e6810704344f4800b05620c842b780a3100a332c5658449185e020c38086af214d028e16882c306420b3c2b781b9027a1f044ed82590b5e0cb41978acb018e30bc65b808385a2020c3c68b09051a2292005c14303c615bc0018107024617d42f885af0b5645f428081250146002c168815b8f8204f610d858881470b94739857d0145002e0058b24824b0e5c2ca4123964628a208fc56f0b1103fe2b580fe808f0bd4023852881cf0c942b28549220243da06dc625005f15ac6fb8533072e0c343328e6a805300bc2478bf7005e15ac09180e7091e036c2e4811f0052007c1a1820f05ea1a5c7f6411f805e123c2b5812301ce1234254880320f637dc02682b50675039e2b58e2b023d036e2e4856b005e06c408c82c901b6039c2cf829c81cf039c06d802f0b9215ac0d882c9023217fc2c08ce504c6312c81040e78ad600bc2478bf70245036e017856b091e133c25480e709a6172434e81b105920b9406d858910062d4c6fb868b0f8e43c42ed82b1146e19544a24123880e326a06dc0db0bc6095a08fc02f091e270c26740db805e123c2e4856b036200d406d811f0246436c5fe8349099d048e017848f0b9215ac0d880db0a02047c27185b71bee299424684a91005047e2b5850109ca16ac2dc8df70b920b1c34b81e1020e2f0413240db806a13f402680db0b9215ac017848f17ee3ec47958c9b19aa083c34b81ba81b700bc2038825005e00d4203811f0bf2001c2df85c90ad606c424785ff09fa036c34b82bb0b7a17342f390c70eba1d7c07686a704e2253432840db805e048c25484ab0b9215ac0d885890442036a091cc87005d047e083802f023e00d48828407000e15ac2ff83431326312c62285e70eba1a9c86387bd13e9047e017848f17ee2a2400385c9005e123c2f5875d0d4e047c4fa83670c96062208fc0070d2e27d41b3896b0ad20a2208bcb6b020d0446079826e814704dc2c14063887e1b1a024c323152900be08b813d005e16a4232856b0b56140479581570642140c2e685c9097206ec0e480490892001c4ea8063103e27d44578c2f1579018e22480070bd61d7437c8083193e158413d40498b9200bc2d4856b0b56140c09e8465022e1404795815703760724024811108e20ac42d78c9b1896))))) (q (q (q (ReplayFast.packedGroup 6 0x36d40f68cfe82ef05dc3ae808f1fc22b720bbd0a515b6158433085c51399024e1618601012643aa04bc2b1012d05c651284b1116d05be0bf88f882d7244443b889510d6073c028c5d504b643dc35586a50dae1ac40284145941622544dd8a871536189c52d40df89b6037a09dc17f11cd049e614912d0a0902b60bf891c80bb181c8978508803302b42cf805d011e1d7435384e1006a17242ef81b7081200643048b1d0b79006601a81b7024e0174047875d0d4e10243cb8018824f178c0568024803313842e485df003216f42dd8259218210c2056c4e1028a1fc4190805d006a06dc09d80ad011e1d74353826d04b216742cb85c90bbe1be400685bf0cc2016420c822d005210345658539024e0efc0b54145828a0174047875d0d4e09b42c8859d0b2e1be402c8df7064211144d24145811e1d74353805d04e203b4745861308810176270816f1ee213840b780350bbe0034014856b1bee27a422d834302ae05b402e814513ca12b42668f651e3a0a0c112416f811e1d7c2df816f0aba2074328416f811e1d7437c89d90e6e27343c6832121a504ee0dc80348187030c09d408f801a023a041c0830b16165c821404980922ea209dc0490ed5005e0248016824301243df41018092186a04bc097166d03de530845714e503a61b2904706f202a483a40e7864a076a059ca5f14fa0a94536406f8ace093a02dc56b020100c610289ac804300844f085c51f7a275458a85610ca10086010806f144100860188b17004205bc54c403193c2001c4ea80e91629008649a8031162e152c0108b0d19ce2782010c93500622c5c2a5805b0bd61d74353802100df43dc4f0402180622c5c01a893500622c5c2a5805b0bd61d7435389e10c96293451087650dfe0da40108a6f004a00a44598421161100c603780b308d62b047ef802f00622c32059c62500df2c440378b0d016628846aa8b0902762b9a059c93500de2c3458889e109421ccc1e68ae681330b14892406f962224d41b4856b1fc207945108ae70b2a0a9202dc05b162e1154573405b926a112402d8a2100de2c34573862516220f3439984a113c101be573845100522c2202dcd5516121144573403193c224d401889e100b62c5a018c93500622a64193806f14423f7c588855515cd01be0738934806300c44598ae707fe447c0b78fd708e62c2451085db08962c4429e8cf5072500c657380f300620264584403195ce0ffc65d8a21065212c2009c1fd1cf1003e00787950c3e3c4a007cf0b02e23c5c1eb8e4d01963b8c059879500de03dc78d84c106e6246c0c881211c2e10ec0078177002600c20c8ce4d1b9637b40c887b30d46192207bc17100de3c5c72680cb1dc602cc3ca8dcb025204bc70b8ded02ee018c78e819101ee2f9c17682ef04e61e9477a4191841a3b3c84f8e8880c705dc25f806282e33c5c8968f010f2a0c5a07bc795025e372c81f80f71bd9059e2b188ee81573fb45fe81a0813b03cc04c409b963224dc0e78a22813306441384097943602ac4984087805210ca03dc5c30c0901e64398081129d01de19f878f166d0126043884b0092001c03b873f0ebe023a03bc097108620fc02481070bbe001c03d807700f2172483d809b0c02098404c83e71dae071c6ea409b8092001c03d8079203e190c76b40998bfe15ac27081571bee41ec2e48049020e177c003807b00f20984189840d06ba069476b409780f601e426d85610ab5021e0248007010e212a049c0290935008616d8f8f05820084641408f80b217aa043cec519d232ba024c08f00921edc0b887d3010e1e9c03b807921ee1aac1d89150811f021c04787a1038a021c04780930f5e306c33586fb109e025c3d1877d0f5234343d54097810e023c0e280930f5e306c82c866a8127023c043884f0126026c04b809900521ec46aa84710f46189412d8789108643dc29e81cf0bae135c35586a50d8a421c36b86b11f1613dc0f9851d04fe180c1b886d1087a0e4a047c79f048e05c40e2807700f2084c34d866d18361f44630808f0fc20ad43ec408f84b601dc03c82470139021e047808700f601dc415878702ce205460187150cde07e20b3c167056a20da0b3c0870f0e0124047807b00ee20ac3fa819308fe100c411408f8fa2059c3f582c300921fd40e2808f106e306c105866b102a1bec0798f891045023e0b387eb0586213c0438797011e06ba105c08f1c0d0716043878682cf021c0b3878682e33f844274167909e059c0b8883708c603b40e2417180ee20540b886bf0cda07e663087d082cf059c60d8669209a05c20b3c84f010e012403b877f0f6e1ffc35f866d18c2059c1e787ec835f123c3bb4087810e213a092c149047d021e7cd808705561fac03c8d170fa1021e03d812500ee021c11a81f90416374a092c12500ee021c03c81f91b7e08d41054125835e08d4092420b904620dc24f882a83f308d425641af8c0206ba0e2c2370fa106be165856d07c20ecc3e1807b105620542e18c031f8208e43b641718ffe1f42043c171010e3372092ce272075021e6e486010416071403d807917b631dc0fc86ef18f901260248087017f11c42514087809209040478845009232bc3a287430d82085c3da8219010e1f9c40886010249021e043878300ee19b463087cc810f21143e68245035e0124125883b195e1d1436087ff0fce) (ReplayFast.packedGroup 6 0x44c2028c08f01d21d72026c0f7000a27dc0388a56809345fc047875d0d4e1984223864b09e209c2008c14303be014408680050562041c02080290ade17241728a371de60cfc09280111bee0124175804d090e053c02a404d89c204341588ef500522ab402681271a9a19541c8838f1272243410f84c8809b0ac477a800304a6013476c404986860cb433f8475178204e2008c2e5146e324c00885e104d60122028c10d000a0ac4083814320f6394c0f184e30093000c59b82e5146e004477a8cc3009101360f589448093144477b4041830e00a42b780bd096900de08680290ade00dc83d8803015e02ec29040378ade1b52002c005006e050c0148b5107de0fcc26181e0806f00a40028037008214c41f98b5080830014014805f0ade200c057896e806f00a41f78b50800b0b0c08680290ade010428187f1000a00dc024816d0b5e176c2ef804d061a28ec2c3821b070901361588003020e14c42bd8137009a25140f58edf1dba369c1ba8a9e809b003c06a40498082001401b87f1064215bc28182c3021a00a4106859500d6041c03b80970686027c09e804b0b120afc81782590b5e3fcc2f88fbf018e04c4028804d0046024c09a8151130a0f4c0248de71c76018c7644049839e073450786dd0e8e029c03281911bde395c05b8048814f382470e8ddd080a0d340b0887a80cb1b740328d111a0e2f9c69340658e8e019409080492066377c2778b84809b40bc014804d029602e41a388b50db90146817802900a22504026815f029602e41a3871d014e03646dc8ae11a8103660f68d051a320d2c68740a79d7e07b46b84051a05e00a4083809f004604d42a189110b322a5450781cf00a238dc6f28d3d043a36da028c50f0a1a014427c89cc813f0ac423a8a8309062cda03bc10d00d639cc08d406b800a01043f8856f0c0200a42e4826100ee01ac1a18311062642a45a6828b004a11d433f813880d715bc0ab8503058618042e482eb013e03ac07180dd0e5601ac12990ed044608a204fc56f027a140a03bc2610ade01040ad8502806f050c0f0814303be15bc0ab87f1028610d2002c005090e00dc0a88054806f08c402080291ee20382002c23100821fc41968f7102860434014809f000a39cc16a82e902a2024c03b400580823dc433d81530126010404f856f0082140c7b88029021a05dc4ea80370936170c13082cf0fe2055c0b282c30c02050c2e4800501b2090c09b90930afe029c1fa8007072e08ba06cd1450491027e3f8832d012f15bc0ab85030586276c10d811e808315bc2dc80d90f8204f42d584e301b2027c30085c909c216dc0208115012e19ec0a9811301ba038c0868029008a024c19f82b113ee09dc3408dea808316e427080d9013e051408685ab09c618042e485b70f82045404b80411fc217c47df81330ade04f423585890486045e0be80ad82fe05bc09d8117015a189c42b40b5816a27c204bc1070226196c01a4041821a0d8c0a180290ade025c0dc850900820cdc23a85b51559025e59b83630d1a294c153833f0562025c7848aac828b138c2708363013e16e406c87c10b5616dc3008143005215bc2e48115028a1a341538107028e3efc09e846b05e9051e59b8a9f12722bbc1528a28828b00a42b781b90a1200d419b81451f7e2cdc54f8a831272150c74d4145805215bc0dc8509066e2b2c00d8b75064227a423a8fe1028a2bf41ff8170828b112401489e9028a03cc0fa825b141e05bc2a18de0828b224c42c88a5054a21f204fc4e109c616ac26a85b70c02050c014856f0b92052c4d6814713aa06e433d83010a120454012832100823f847df8449028a27a45928acb15be2c2437b8401013e28aa0a2c17d02fe24ca08bc17f1211036608681451ce602a416184e30ade3f8408b80d902a60af4175822b17e6142208bc231004903662e48697005203642d1849a81b317240a2810d1ce63f8434b802901b201fc23a40d9821a00a42e486971ce6138c2b781170b06017406c81a30935045e270810d005239cc7f084e30b720b0c2b7858900ba036419a81a303560acc541813d1d31029e4ea8a8101ee18aa03bc57d014e0b8408b81e300ed0516270856f100504d622480ad027630bc0bf885681ef158459c40e98b7e45fc76a89f480d730a409a40378052102c01b84e900d503862e4849b0d2d030e87b8f950d0d020e0068082809b00a41218145009a298c4d58a6701ee280c293888e809b00a402680b5177627a2026c029048601343038029048605142b58595032a0c8416b80c306da12fc56589e9185e22da061c0bb0235013602680b5833206d2026c9e907d221ba011c1a1064215ac02e80b90052008c8a98141058a0a341c2852504b216bc7df8449015a05bc20e85d70a7e136c4a1402383420134817856b00ba02e40f2802902be02d40ea82c5051a0e1401185af03763efc1068a0f2246073c1598db90e62350205ac56b00ba150c266819b0a86068427e902f0ad6017405c80e903ca00a40af849909264484256829906da16d414e80e1030204ac098820d1a2a0b5c1cd8063047a073c2e784bf0185018e6a18dbb1d82384476180b500c506862b5805d017203a428085b10b72066c30b82bf032a075205cc0e9034202e448d41a181d2079401481a1092612b42f780b9056506862a9819b8ad6066c22c41919b9a)) (q (ReplayFast.packedGroup 6 0x42043c25d04b6033201ec9e90c9e293a017c02f007a043402080e0805f0434167803d00b2001408b802f010e052c0584087800e317c3ea808681630084002802f022e00f408f811908f620340644087810e2b2a047c005000e01640fb8bfe810f298c3a6808e80e715ec2c3403d819e061412980b10ada0b0c03980210052001c01e8029000e16042bd8124807b17ec043803c8083016402680070abe37e42fc8651027e010408989e90276101c2488eca808301346fc80590bf2001c2af813905da1974362813f09b204f4008804108a2443209fc49d0e92047a09ec059009a37e4003855f0bf219743628469027a445c02c404194da044c05b804113d504f608f80d90277008402c85f90cc61bd46d1413980b20134003855f0282032409bc07101b5027e0c9809e800f001c599404d800e0132043c007010d01e600380788207001c0814135800e059a098c0070aad030600380c08257001c59b4127800e2462092c0070ae504860038358823f001c19f411d800e1dca08dc0070dc104660038628822f001c6044115800e31ca089c00715dd042600389d6820f001c42f40f7800e272a075c007128903a6003899681c7001c51440e1800e2a0206dc00714ad03660038b0281ab001c59540d3800e2b72066c00713f5032600389f6818f001c44440c5800e232a05ec00711b902ee00388728173001c47740b7800e22aa059c0071105023e003889e80b3001c59c40358a760042017c00708650066003802906522cca005c4070041001e003802f00b2002c083808f0eba1a9c00c80b2801701640178035000e0014005894d124629ac07984ec8017041c0038005005e023c01a900d0b460044289800b12461d9437f81970541016601a800700b200141554059800e178c0178107011e1d74353805901fe032428f4059805e041c047875d0d4e0164059c1750c96253202cc007006a178c083808f0eba1c3435381250042446c20986411f6e2c02017c02f020d00d601480068017001c01a800b0032101c0a487c5065e0baa005c0070bc603fc0038029000e00d40058107220a427c7c7874916a20fcc8184007818a27bc0038059018a2be42e885e50eba053459840ad9662263c5288a79042a27ba055c8850041029e2468020814b159416f40a388da128a050c44d0021027e04c810902d102761fc8010813308446e88c8f0cd5025e0a58020812710040e9408390c212c41ff893280fb0c94008401f88da004400f8b3d032900ee79a8afc8003000401d4077800206b2039c001036101ae000828680d300040e44065800231d2031c00105f9018600090da80bb0004874405b84aa452202ac293002101462b3897c80930c9c008404780021a5a020c1930c8a0e2c263400180022d9a006c0cd1421000600085cb001a172419c81bd008201f42bb4041801a00440238ceb174e1e547be8b770c8e0102023c00d00222e2c61e879515c9003602483690c1e1844306810704e600346558047026604c40958b77183a029427f40498c1e2fdc02480510b8e172c58189f715ba027459540518b8e232a024c5c90b8e00040de860f17ee0aac31191471849011e02c800719e501061c18cc48023004402082ad00823d140084041802200245538aab0abe26fc507825b12222d1201bc60101320aaa008caad002216fc4888037081e023a01bcaad000e244450785d3023900465568037154e16fc4888011011e1d7435386610ac200144fa864b147d00de5568107011e1d7427585bf1222259a017c08f0eba16fc33086030bf2020c4fa400f8266003a011c3930c060632009c0131b55002e248840717fa0ff4055400980161bac0048e3f055e01cc2f8400b9fc215ac06d8ce508b2002600280090b62008c017800b0ade14240a182cb00c2011a005c0090b5600bc020856f19ca0174011814309c207847df800b021a11ac67282431fc2045a017c0090b563f5a011c00909c2138c27e8023014635d2011c0090046339427e805b21ce138408680a105ce3f840d04023801216c42d5802319ca08845f58fbf005211ac24d4023801216ac2d881430ade13840f08fbf09aa16dc005810d0b9204640118beb1c0e00142c48243005e13f402490e70ae22f04028814f130a1adc1f882091aea02b402e819501a61664507816b04be02ca017c1430ade14243168226804700242db8617006e123400484e121ce0fb42be40098ade140c36a8fe1005e008c002810d0ade1fc4190800b028601547eb832d05ca176c0f090e7198601045e08009073a1f3c326915b22c2112c6178634801333941218fd7074a17b40568003113207b400440559f6201a487380a102a900be2b7802f0a5a0f92017c7f10a0e012c2b78e07000a050c0868029084a10a43128fbf03a2078425685dd05ca16d448d81d5056617ba011c00500521fc402a8fe10ade0ecc0868321001612b417280230f9e456c8b0844b200e0082011cfe108e600bc025810d05ca15bc281805b0b12008c2d380b880ab2a5c72c405189c6050c2b782eb005a18b4284400b800a00a47f0800a809300148bf91310092001400c804d0052293c0868ce5048628f42e2866103061b3417b81931fc21932024c005134d006600285bf020e023c3af80190ca2020c41840198bc6013401480050022001c2df8049003204fc62280510eaa) (ReplayFast.packedGroup 6 0x6741278b19004e2ba2012c005001218940148025000a18944a089330806037c4a14029965a2be4013c40301be2cc2012c5c10a7a2bf401785650806139a00dc5f50009006609680b0802700147df85db0161001e0048005800e013400240078026038400280290032001c09e800b0036024400980250192045407480d901aa030406285c5029a02740408b87102d009600c813d001600147b8804509ca138c03690ff005a01ea00dc01901fe0012003c115000e03a42fd8005003200a40b3808d0036042408980b70b8a027c0c9864501da131c22480950139006e20180050052059c06485c50179001e00280db0052036406481670806171407d40058032004c00d80e9000a0104062804b01aa036400385c10aca04743b68fc10c82198c33680c1004e058c076846902d5006e020801300960304062820d0102006c020804b01aa03140038565004a1704419404b804e118400c40418176036c003856500e20322012c01301c1006e00c85fb027a002c0488b868027006415a8019021a016c0128041037a004c00d860100b204fc025806b0cce002c5a880610b5e16e402e853680d71634044406185822d442bd8b2100e60e5415f82fb1901012e0ff848a8037004c0128df900fe04740648087217d004e012810d0096016c03f801b0bbe004c12182f900b204746fc86591ef607ec063401380b6009400c810d037a012c020801b0bbe11a4154824d0026257c103404b804a001c02c808d00fe006c06480db0c9609740fd86ab0f1601ac36c83c5151d01060128027800e03ac0aa807d01e1009602d856b0032043483d8ecd0b3e00946fb90c509c2012c1a180e302ae01fc00d80eb0d162ff40dd816d0b02009c2d6857b1cee018c0b38667011e01846a580790486010203fc10d0229018e09e820e80b7043404280190ad6016c07680e301d215a430a80c880c3164c02c405b80c6021400c856b01c601fc053832100520cc401280b9066e069c8be84e500b6078403a85891a5a0adc0304063810a00642b580e300fe029c198802517fa070c0d4804b004e018604280190ad6038c03f80a7066200940318588804f0b0403080270279018e26680190ad60d0c014808f027a018c24240a7803215ac1a180290156023e02c814702ce199c1d68f5e80ff00a4095801901fe023c053901b0ff216dc036807f085d029e00c83210662056c05c408f803203fc2b58343005204140ee84e502b639d405c40898016029a042c10d0256001c08d8117024a0332016c143005901ee09e800b01b9006e08680e88033032403d801b0032034c0678c5f0bfa198c37380d90f1a112c06a401b810a022400d80da810b006406780d30222031203dc0d3019200a400c80cf011e1abc04285fd00f5023e32580290032033c042c0db022202ec062401981920064044801b019e04da00dc2c50109006606780d300320354064801b0c2a165c06c80c5089628e200cc01901a502163008beb017501ae252864a80cf002c09e846902d610ac19580dc8083171432c886d016500be1798afc800b00bc02380e100820012023c13b008d001606a80e100d60314002800700b2157c08b85c101ed00be017806704c2023c3e04067800a001c02c811700d60324033801b0abe170430286af175e262a033c0c9000a001c02c84d90abe1704161860100ce02140208a6c81ef1c4400dc01b01a503c600384f300b1038e2fd811d027a018206ec0dd041e110c67c40b9824e02e2013c02704ce069469c8820814302844454089819e05042fd849918be1db47e080e301e2022402c40f18932034a071c49702ce050205ecf8700b102ee046800700b21f543a780d28147061c0a5408d80d60aaa042c5f908060eb432888bb0a36127c071406b8c0201a404b8059000a001c09c85c101a610040b38f8680430374410401b819203cc0624001856a006c05180d3056a000400d80a30042075c081810d026201ac05d90f71f7a15a42e18bf7108204ea035c06b0035008600d802100d7028c07980c880430ad4000801b0146043409880bb2132031a00fc1010c7d006e15a8001017e007c25c8029021a001c09881bd0ace055400d833902423a3427d8e810e5a1cbc15486e30d5e040c87b80bb01ee01e407881231b5a05944c487951a5d007e09a81068037112401480bf021a06f400082b50262001c19c81211d02006c15481028037159c0f484fb01ee11f4084401587d60522000c2c901da06cc86b8001060a005400d808513063f1200dc0ed0366043486b808d0152006c0c3823a80370b2407681b3021a435c0008305002a02341548ff48003061c08681b304aa00040858fe880033a0c224818712ee008412a8029021a06cc0008ba5011a006c0a2806b003e001a053c13d014d02e605e80b92272041a0b7c009127d05ae005813d085905a60b4803502b623f20b4c8ff02aa28b20b3c0d5093e0362008c36b002105961fb801082c30dcc008415f870600420aec38f0021056e2a1801082ab15240084153870200420a8c3890021053e1a68010829b1144008414b88ee12da0a4c477076d051e23b83b8828b11dc0ae4021895200820a1c153004105062498020827b1244010413b891e008208fc5ff004104662eb8fc881ff002407f40cf8ac20162041c9291206020c47840cd800e135c1a740b18396))) (q (q (ReplayFast.packedGroup 6 0x41a400e800b02d610ac07683210032020403f80610002195a00ec5fb000600fc2d1801320d20064046808100fe100c2ea856500c2000402e85408033018c3e7400380a2009403685ad00ca000c216401380260ad4047401380260ad45784013856a27a415a8a4f0bfa41a44fc801300a20064201805b1456168c01f8961163e1a845924019856a05ac07687cf0079000e00c8002803704b400140118266000a007c0490719000e01b8002801b00cc57c400982820212002c56706dd000e026801b009e00a40018007000a14ac00d800701160102002c00303ca34b2001c01b00a20014006804f000e0ce4004800f13d22b2c00e80a9019601f40f283650022000c047809b012e0ca404f802c803b006c0288005009e001c19c800f159630a403a801d03c6000c85b809a801f0274004400d803601440038005009a02b40068029001e007c02cc0231141007e00d8449003e096c0358d0100b202aa035cafd02b601ac57c401f93d227c44ec89ef039e175c0a78f89052a182a007c169014d0036056804d03ca00a4001801b0166007c00681690092003c7808cd91a5902ce0e780b4815b013c00d40ab9446405c57440a7803e268c0358a3080233bac0088eec8147028c02340a1804a10b204fceeb1db60bbc72340618ca60182019c49f00b500060008032805b00040164099800202b204ac001046500167c680048117022c0024091800239ca047c00105a10236000915a810f3e6c002408599ba0012041ccbb0009020600085a080ff00042d3407d8002391203dce59000901de7eb800480e711b4002406d9f7e0012033c5dd000901962ed800480c7119c0024061800226c202bc00114f1015687d8004809f11cc002403f8c62001201dc03b000900e6011889c803f008c43c4009800a412c02780031d0a00240548c291aa600a40f68f16801300140048005009e000c02b8e85003611ac66c852b037a3bf41af820d1e0a01541848129025e1e5401f8e131bd2371c72581c101a200e43d9819f003d013e0028e8521624172009c667000a047c09e801301ca04f4005804f0026001c028816b00be10ac07e894700c5017e0338005027a047c0724013800a0024009802b80020014028816b005206f400d805f055a18940158afb06ad00ae0028625005607ba02fc12d0035004e002813d00160144215816b037a004c896812d1f1a38a4743805b00be0802009c01300a311ac002404f80c20012014c06d009e00a44308051055605ca028c00500522184039892900a201860058e5880a30014014886100e624a472c85ad000a01cc4948fe7000a01cc494846b126601b449d849f0cce013c46f88f1029a3c64156890304b601440b74029800a013c0398929126601b449d846b004a0184076816b085a199c24f85ad0b6616ec00486251fae06f403b802880c30004487806d127623c402788df032602647728290809f00140398929009e21841f085b31cb1013e00080051286002449f855f0ada013c0398929126623c42e2806d1276243c030874d00ca1df48a940798c82025a039c93300da24ec1ff844b000e013c86e893e80db013c003893f00da447c003893f00da01cc3a7892880e70014003893f00fa23c44a184d91aaa240c12d89330bb20282038c471000901b600282b512520ca42388fd30105018609e80250892104202dc00500122c7c02d81551275016e0028009163e01f4002805b15e227a40048b1f08d61df4312893b14562c940c48961029e073c399860a80b700144f48009163e2b2c02480a50e5a1cbc37386af21ee09b4515859d0bba0ab4684841880a7197c0024023800a00dc50b89cd004624a40048ad302aa1a1456d4023800200144e68037142e298c0118acb032611cc4948001000a298c061897509421b3439982f704860024312856d15a62b5c1818582804724a40028001006e285c55c8a63139a014c8b0800920322b4c56b818d00460a5c2ae840312ea04ec0324053800a285c38f811920322b5a025d019000900de7f08004806b15940294001800a0abc02d893300b6012c49480050002016c71f8037006a0024030403580e2016c01b80350e021abc855886080030014038805b009602fc01a84a308920004036407180b6240c3f7800480c3001401a84a308920182036d0171595016e0028009000a02fc71f804d006e00d4025805b0fde01b40ad816915fa22f456688a71631016e02d810d0379016e0028e3f00e2012c02d4071800a38fc03e406d821a06f4744406b8092035a000c001006e00d4025810e80c31e34686804910b5017612e825b13f90166024903c806f001402c87ef021a002485881e5037a00dc696804b03b2016e19c8e80806f001416481bf0fde043402c84a30f2a04bc0c284cb006e42ca02cce3f000900d60028e3f000a002401a804b139a0164025833913de00141578c97094611240aa85650aa100d6002805900960abc251844911ce2394475878d0dfa1b1485888ed006a03e202cc04b01ce079a015c0050012161c61181e3074a0e8400e802b08ce0d02026d0b10009012e3758004808b01140ae81531ad101166bc81511e7901061b180548067168429e9152805b17ec5368a711402080c53940299d223a640b08e94804f189400240258c2604f424a8581000a15c433380090c4a17ec012803313d2) (ReplayFast.packedGroup 4 0x2be200bc001003a2b4c01b80190052007c2e28009146217ec0bc825b01ea03bc00b80231fa2024a00bc1cf0bae10042fd84190a7e1bdc26e84df1f821ac4320801680470f1c1e18c8b15f100860008023003203cc014801f003a001c01b8a310bae073c0c7808100422c7c023817b09b62cc2010c0010046001c0798d0115f1007e014801d000e263c00e801f000e006401b80211462091c00390f70d56230c1d88332804300740038056803f00dc014801d0032001c4c78057146243dc0e781f10d4a056c7e086b1223e046457c8b1f00f2020200ec019005214f401a401b8012163a00cc0290032001c4f7401980020064275801d037a006c4a889f10ace135c29e8c49069d00762b6801d00e61604268808707e6028c0ac84d2803b000400d89e9006e013c0f289cd134627644f881cf089614f4763401b80ca01dc000801982aa27d407384f28013047c004401380020162005c00115fa06646804003808a3d0c7b1815f1b01000602982b500060004028801b01410006009800b00060004031802500da10ac59f842d00ce0cac1ab80af012200c4010400b801602243c2801300c60e92005c00b00270144058400b80c60f6a001c5ad00a201b2000c0370006004c25c80010cce002c2d1807b00be00aa000c00300c6009401f85a30026)) (q (ReplayFast.packedGroup 3 0x9c038800f0012004c00b802700020044333800d0005005e00b8013004e1124007801d0012100400d90dc803b004c0138449001e006c00c802902aa01bc6098994803717ec00d917e802f006400b8029003a05542af80431d89004e00a801f0032005401b8b2d146600a487b81550d561b14052400f801e004a000c0010671007e0008ad6803b000456d401780022b4a007c00f0032005c014400f800200e401b88c31462003c00a801904b612c40fa83ff0892009c57e4017809205540c58c13119100560038017006e008400f801d1186435c0048069002a025200bc021003a230c00e8b1f0002007456980170896) (q (ReplayFast.packedGroup 2 0x240018001000e005402a8b2c8007000400a8003006e013c0138a328007000402a8015000a170c00c80030015002600284490896009c00a8afc800b000400a8055003d000e00f800313220ca400240038972007c00485fb005e15940494001800e003c00b800100060aac04c80288007012c00940018026) (ReplayFast.packedGroup 1 0x8055002a001c0018001003e2cb45928019010600ec51983ff065212c488f88c48007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30361 : (runProg 6 (evenMask 217) (s30361,get4 s30361 0) p30361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h18 h28 h30 h38 h46 h63 h64 h76 h77 h80 h84 h87 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u13 := (R u77 Z599 77)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have good : Claims4 f s30361 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4499 u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1046,Z5436,Z1046,Z1046⟩,⟨(R u57 Z2089 57),(R Z6304 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7165 u104 104) u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4962 u117 117),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1368,(R (R Z5652 u63 63) u127 127),Z1368,Z1368⟩,⟨(R u77 Z2325 77),(R Z6488 u116 116),(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨Z3505,(R (R Z7523 u18 18) u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z5098 u84 84) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2607 u116 116),Z6724,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3715,(R (R Z7746 u28 28) u116 116),Z3715,Z3715⟩⟩,⟨⟨(R u7 Z725 7),Z5292,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1830,Z6034,Z1830,Z1830⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z6881 u116 116),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩,Z4095⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1113,(R (R Z5487 u63 63) u127 127),Z1113,Z1113⟩,⟨Z2164,(R Z6350 u18 18),Z2164,Z2164⟩,⟨Z3323,Z7287,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z5020 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1390,(R (R Z5692 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2403,(R (R Z6550 u28 28) u104 104),Z2403,Z2403⟩,⟨Z3547,(R Z7578 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z574 76),(R Z5151 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1712,(R Z5843 u117 117),Z1712,Z1712⟩,⟨Z2651,(R Z6786 u80 80),Z2651,Z2651⟩,⟨Z3762,(R Z7777 u104 104),Z3762,Z3762⟩⟩,⟨⟨(R u1 Z823 1),(R Z5325 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6086,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2949 121),Z6900,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4706 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1149 7),(R (R Z5531 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2208,(R Z6388 u18 18),Z2208,Z2208⟩,⟨Z3373,(R (R Z7434 u28 28) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z342 7),Z5045,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u126 Z1530 126),(R (R Z5767 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2472,(R Z6610 u104 104),Z2472,Z2472⟩,⟨Z3596,(R Z7616 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u77 Z626 77),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u77 Z626 77),(R u77 Z626 77)⟩,⟨(R Z1763 u102 102),Z5956,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2675,Z6815,Z2675,Z2675⟩,⟨Z3806,(R Z7813 u116 116),Z3806,Z3806⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5373 u90 90) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u38 Z1928 38),Z6144,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6992 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1274 121),Z5612,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2279,(R Z6432 u104 104),Z2279,Z2279⟩,⟨Z3425,(R (R Z7484 u80 80) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5073 u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1591,(R Z5791 u107 107),Z1591,Z1591⟩,⟨(R u121 Z2535 121),Z6672,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3656,(R Z7694 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z663,Z5245,Z663,Z663⟩,⟨Z1814,Z5998,Z1814,Z1814⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6854 u116 116),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3861,(R (R Z7844 u104 104) u116 116),Z3861,Z3861⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R (R Z5396 u63 63) u90 90) u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u7 Z1993 7),Z6200,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z7093 u18 18) u116 116),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,Z4343⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4555 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5448,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u121 Z2117 121),(R Z6316 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3198 126),(R (R Z7200 u80 80) u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z294 u69 69),Z4977,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1373,(R Z5668 u117 117),Z1373,Z1373⟩,⟨(R u77 Z2336 77),Z6512,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3515,(R (R (R Z7529 u18 18) u28 28) u116 116),Z3515,Z3515⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5118 u84 84) u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u1 Z1663 1),(R (R Z5822 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2612 u116 116),Z6740,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3727,(R Z7751 u28 28),Z3727,Z3727⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5297 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1834,(R Z6044 u80 80),Z1834,Z1834⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z6888,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4646 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1126,Z5492,Z1126,Z1126⟩,⟨Z2180,(R Z6360 u18 18),Z2180,Z2180⟩,⟨Z3331,(R (R (R Z7401 u18 18) u28 28) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5025 u107 107) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u76 Z1426 76),(R (R Z5701 u63 63) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2429,(R Z6560 u28 28),Z2429,Z2429⟩,⟨Z3566,(R Z7590 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u38 Z1729 38),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2657,(R Z6793 u18 18),Z2657,Z2657⟩,⟨Z3778,(R Z7787 u104 104),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z847 65),(R Z5340 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,Z6102,Z1871,Z1871⟩,⟨(R u121 Z2954 121),(R Z6947 u18 18),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4215⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1203,(R (R Z5555 u107 107) u117 117),Z1203,Z1203⟩,⟨Z2242,(R (R Z6395 u18 18) u116 116),Z2242,Z2242⟩,⟨Z3380,(R (R Z7446 u28 28) u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 Z1542 126),Z5772,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6634 u104 104),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3613,(R Z7630 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u77 Z632 77),(R Z5201 u90 90),(R u77 Z632 77),(R u77 Z632 77)⟩,⟨Z1770,Z5964,Z1770,Z1770⟩,⟨Z2682,(R Z6829 u28 28),Z2682,Z2682⟩,⟨Z3821,Z7820,Z3821,Z3821⟩⟩,⟨⟨Z919,(R (R Z5378 u90 90) u117 117),Z919,Z919⟩,⟨(R u38 Z1937 38),Z6160,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6997 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4937 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u121 Z1280 121),(R (R Z5621 u107 107) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2283 76),Z6440,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3451,(R Z7495 u18 18),Z3451,Z3451⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z5081 u84 84) u90 90),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5796 u107 107),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u121 Z2548 121),(R Z6680 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3677,(R (R Z7725 u104 104) u116 116),Z3677,Z3677⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5254 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1818,Z6008,Z1818,Z1818⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6860,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3866⟩,⟨⟨Z976,(R (R (R Z5402 u63 63) u90 90) u127 127),Z976,Z976⟩,⟨(R u71 Z2016 71),(R Z6214 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7132 u28 28) u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4418 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4583,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1092,Z5467,Z1092,Z1092⟩,⟨(R Z2131 u107 107),(R (R Z6330 u80 80) u104 104),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 Z3206 126),(R Z7225 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4990 u63 63) u127 127),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1377,(R (R Z5676 u107 107) u117 117),Z1377,Z1377⟩,⟨(R u126 Z2380 126),Z6532,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3524,(R Z7549 u18 18),Z3524,Z3524⟩⟩,⟨⟨(R Z515 u12 12),(R Z5128 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1694 65),(R (R Z5831 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2620,(R Z6746 u116 116),Z2620,Z2620⟩,⟨Z3738,(R Z7755 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z768,(R (R Z5306 u63 63) u127 127),Z768,Z768⟩,⟨Z1838,(R Z6062 u28 28),Z1838,Z1838⟩,⟨(R u57 Z2941 57),Z6892,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4659 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1135 7),(R (R Z5498 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2187,(R Z6370 u18 18),Z2187,Z2187⟩,⟨Z3341,(R (R (R Z7409 u18 18) u80 80) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),Z5034,(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5755 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6584 u104 104),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3572,(R Z7594 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5163 u84 84) u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1752,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1752,Z1752⟩,⟨(R Z2662 u116 116),(R Z6799 u18 18),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3784,(R Z7794 u116 116),Z3784,Z3784⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1888,(R Z6114 u18 18),Z1888,Z1888⟩,⟨(R u121 Z2958 121),(R Z6955 u18 18),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4231⟩⟩,⟨⟨⟨Z88,(R Z4904 u84 84),Z88,Z88⟩,⟨(R u120 Z1223 120),(R (R Z5576 u63 63) u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2247,Z6408,Z2247,Z2247⟩,⟨Z3386,(R (R Z7456 u80 80) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z389 1),(R Z5061 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1554,Z5777,Z1554,Z1554⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6644,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3618,(R Z7668 u104 104),Z3618,Z3618⟩⟩,⟨⟨(R u77 Z641 77),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1787,(R Z5976 u18 18),Z1787,Z1787⟩,⟨Z2726,(R Z6841 u28 28),Z2726,Z2726⟩,⟨Z3830,(R (R Z7825 u104 104) u116 116),Z3830,Z3830⟩⟩,⟨⟨Z928,(R (R Z5383 u90 90) u107 107),Z928,Z928⟩,⟨(R (R u38 Z1950 38) u46 46),(R Z6176 u80 80),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u57 Z3021 57),(R Z7020 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R (R Z4311 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4948 u90 90) u117 117),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R (R Z1314 u18 18) u28 28) u30 30),Z5632,(R (R (R Z1314 u18 18) u28 28) u30 30),(R (R (R Z1314 u18 18) u28 28) u30 30)⟩,⟨(R u76 Z2287 76),(R Z6454 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3469,(R (R Z7502 u18 18) u28 28),Z3469,Z3469⟩⟩,⟨⟨Z458,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z458,Z458⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5801 u63 63) u107 107) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2572,Z6692,Z2572,Z2572⟩,⟨Z3691,(R (R Z7736 u28 28) u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u77 Z687 77),(R Z5273 u117 117),(R u77 Z687 77),(R u77 Z687 77)⟩,⟨Z1822,Z6016,Z1822,Z1822⟩,⟨Z2825,Z6866,Z2825,Z2825⟩,Z3875⟩,⟨⟨(R (R Z992 u18 18) u28 28),(R (R (R Z5411 u63 63) u90 90) u127 127),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨(R u71 Z2022 71),Z6222,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7145,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4453 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4595 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1102 u18 18) u30 30),(R Z5474 u107 107),(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,⟨(R Z2157 u46 46),(R Z6338 u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7273 u104 104),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z5001 u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1384,(R (R Z5686 u63 63) u127 127),Z1384,Z1384⟩,⟨(R u126 Z2393 126),(R Z6542 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3531,(R Z7561 u18 18),Z3531,Z3531⟩⟩,⟨⟨(R u76 Z522 76),(R Z5136 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1701 65),Z5838,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2634,Z6761,Z2634,Z2634⟩,⟨Z3756,(R Z7763 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R Z780 u12 12),(R Z5315 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1848,Z6078,Z1848,Z1848⟩,⟨(R u57 Z2945 57),(R Z6896 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4679 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1143 7),Z5509,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2196,(R Z6378 u18 18),Z2196,Z2196⟩,⟨Z3355,(R Z7420 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z338 7),Z5040,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u77 Z1476 77),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2454,(R Z6596 u116 116),Z2454,Z2454⟩,⟨Z3589,(R Z7603 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5176 u84 84),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R Z1759 u102 102),(R (R (R Z5871 u63 63) u117 117) u127 127),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2668,(R (R Z6804 u18 18) u116 116),Z2668,Z2668⟩,⟨Z3795,(R Z7801 u116 116),Z3795,Z3795⟩⟩,⟨⟨Z909,(R Z5357 u90 90),Z909,Z909⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),(R Z6130 u28 28),(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R u121 Z2962 121),Z6968,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4914 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1235,Z5588,Z1235,Z1235⟩,⟨Z2254,(R Z6412 u28 28),Z2254,Z2254⟩,⟨Z3413,(R Z7461 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z402 1),(R Z5067 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1579 u63 63),(R Z5784 u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2512 57),(R Z6656 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,(R Z7688 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u77 (R Z649 u69 69) 77),(R (R Z5221 u63 63) u127 127),(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨Z1794,Z5988,Z1794,Z1794⟩,⟨Z2740,(R (R Z6846 u28 28) u116 116),Z2740,Z2740⟩,⟨Z3854,Z7831,Z3854,Z3854⟩⟩,⟨⟨Z942,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z942,Z942⟩,⟨(R u7 Z1986 7),Z6184,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),(R Z7032 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4331⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4956,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1361,(R (R Z5642 u63 63) u127 127),Z1361,Z1361⟩,⟨(R Z2316 u46 46),(R Z6476 u104 104),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3475,(R (R Z7512 u18 18) u28 28),Z3475,Z3475⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5093 u84 84) u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1634,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1634,Z1634⟩,⟨(R Z2585 u18 18),Z6708,(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3708,(R Z7741 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5281 u107 107) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1826,(R Z6024 u116 116),Z1826,Z1826⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z6875 u104 104),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,Z3879⟩,⟨⟨Z1027,Z5424,Z1027,Z1027⟩,⟨(R u38 Z2041 38),Z6232,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7153 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4478 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4506,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1054,Z5438,Z1054,Z1054⟩,⟨(R u57 Z2095 57),(R Z6308 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z3181 62),(R Z7170 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z268,Z4964,Z268,Z268⟩,⟨Z1369,(R Z5663 u107 107),Z1369,Z1369⟩,⟨(R u77 Z2330 77),Z6492,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3506,(R (R Z7525 u18 18) u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R (R Z5816 u63 63) u107 107) u127 127),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2608 u116 116),(R Z6726 u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3716,(R Z7748 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),Z5293,(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨Z1831,Z6036,Z1831,Z1831⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6884,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,Z5488,Z1114,Z1114⟩,⟨Z2171,(R Z6352 u18 18),Z2171,Z2171⟩,⟨Z3324,(R Z7290 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z317 7),(R Z5021 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1391,(R Z5694 u117 117),Z1391,Z1391⟩,⟨Z2406,(R (R Z6552 u28 28) u104 104),Z2406,Z2406⟩,⟨Z3550,Z7585,Z3550,Z3550⟩⟩,⟨⟨(R u76 Z575 76),(R Z5152 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u38 Z1723 38),Z5845,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2652,(R (R Z6788 u80 80) u104 104),Z2652,Z2652⟩,⟨Z3763,Z7778,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1868 u116 116),Z6090,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2950 121),Z6904,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4195⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4707 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1182,(R Z5547 u117 117),Z1182,Z1182⟩,⟨Z2210,(R Z6390 u18 18),Z2210,Z2210⟩,⟨Z3375,(R Z7437 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5046 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u126 Z1535 126),Z5768,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6614,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3609,(R (R Z7625 u104 104) u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u77 Z628 77),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u77 Z628 77),(R u77 Z628 77)⟩,⟨(R Z1764 u102 102),Z5958,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2676,(R Z6816 u116 116),Z2676,Z2676⟩,⟨Z3808,(R Z7815 u116 116),Z3808,Z3808⟩⟩,⟨⟨(R Z915 u90 90),(R Z5374 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 Z1930 38),Z6148,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6993 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4933 u117 117),Z141,Z141⟩,⟨(R u121 Z1276 121),(R (R Z5616 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2280,Z6434,Z2280,Z2280⟩,⟨Z3427,(R (R Z7486 u80 80) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z5076 u84 84) u90 90),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R Z1600 u87 87),(R (R Z5792 u107 107) u117 117),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u121 Z2541 121),(R Z6674 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3658,(R (R Z7695 u28 28) u116 116),Z3658,Z3658⟩⟩,⟨⟨(R (R (R Z675 u13 13) u30 30) u46 46),(R (R Z5246 u63 63) u127 127),(R (R (R Z675 u13 13) u30 30) u46 46),(R (R (R Z675 u13 13) u30 30) u46 46)⟩,⟨(R Z1815 u107 107),Z6002,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 Z2781 62),Z6856,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3862,(R (R Z7846 u104 104) u116 116),Z3862,Z3862⟩⟩,⟨⟨(R Z967 u84 84),(R Z5397 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1995 7),Z6206,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3071,(R Z7097 u28 28),Z3071,Z3071⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4563,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5449,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u121 Z2119 121),(R Z6318 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3199 126),(R Z7217 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R (R Z4978 u63 63) u127 127),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1374,Z5670,Z1374,Z1374⟩,⟨(R u77 Z2339 77),(R Z6516 u104 104),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3517,(R (R Z7530 u18 18) u28 28),Z3517,Z3517⟩⟩,⟨⟨Z493,(R (R Z5123 u84 84) u117 117),Z493,Z493⟩,⟨(R u1 Z1672 1),(R Z5824 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z6741,Z2613,Z2613⟩,⟨Z3733,(R (R Z7752 u28 28) u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u71 Z749 71),(R Z5299 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1835,(R Z6046 u18 18),Z1835,Z1835⟩,⟨(R u57 Z2938 57),Z6889,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4647 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1127,(R (R Z5493 u63 63) u127 127),Z1127,Z1127⟩,⟨Z2183,(R (R Z6362 u18 18) u28 28),Z2183,Z2183⟩,⟨Z3333,(R (R Z7404 u18 18) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z327 71),(R Z5027 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1427,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1427,Z1427⟩,⟨Z2431,(R (R Z6562 u28 28) u116 116),Z2431,Z2431⟩,⟨Z3568,(R Z7591 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5157 u84 84) u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1740,(R (R Z5852 u63 63) u127 127),Z1740,Z1740⟩,⟨Z2658,(R Z6795 u18 18),Z2658,Z2658⟩,⟨Z3780,(R Z7788 u104 104),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z849 65),(R Z5347 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u38 Z1877 38),Z6104,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u121 Z2955 121),(R (R Z6949 u18 18) u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4219 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1205 u56 56),(R (R (R Z5558 u63 63) u107 107) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2243,(R (R Z6396 u18 18) u116 116),Z2243,Z2243⟩,⟨Z3382,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5056 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 Z1546 126),(R (R Z5773 u63 63) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6636 u104 104),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3614,Z7631,Z3614,Z3614⟩⟩,⟨⟨(R u77 Z635 77),(R Z5202 u90 90),(R u77 Z635 77),(R u77 Z635 77)⟩,⟨Z1771,(R Z5970 u80 80),Z1771,Z1771⟩,⟨Z2686,Z6836,Z2686,Z2686⟩,⟨Z3823,(R Z7821 u116 116),Z3823,Z3823⟩⟩,⟨⟨Z922,(R Z5380 u90 90),Z922,Z922⟩,⟨(R (R u38 Z1945 38) u46 46),(R Z6162 u116 116),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6999 u28 28) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4299 u90 90) u117 117)⟩⟩,⟨⟨⟨Z164,(R Z4940 u90 90),Z164,Z164⟩,⟨(R Z1282 u90 90),(R Z5623 u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u76 Z2284 76),(R Z6444 u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3454,(R (R Z7496 u18 18) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z5082 u84 84) u90 90),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5797 u107 107),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2560,(R (R Z6682 u104 104) u116 116),Z2560,Z2560⟩,⟨Z3679,(R Z7733 u28 28),Z3679,Z3679⟩⟩,⟨⟨(R u77 Z683 77),(R (R Z5257 u63 63) u127 127),(R u77 Z683 77),(R u77 Z683 77)⟩,⟨Z1819,(R Z6010 u104 104),Z1819,Z1819⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6861 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3868⟩,⟨⟨Z977,(R (R Z5404 u90 90) u117 117),Z977,Z977⟩,⟨(R u71 Z2018 71),(R Z6216 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7134 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R (R Z4419 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4586 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1097 u18 18) u30 30),(R Z5469 u117 117),(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,⟨Z2136,(R (R Z6332 u80 80) u104 104),Z2136,Z2136⟩,⟨(R u126 Z3207 126),(R (R Z7252 u28 28) u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4995,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1378,(R Z5678 u107 107),Z1378,Z1378⟩,⟨(R u126 Z2384 126),(R Z6536 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3525,(R Z7554 u18 18),Z3525,Z3525⟩⟩,⟨⟨(R Z518 u12 12),(R Z5131 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1695 65),(R Z5833 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2623,(R Z6754 u28 28),Z2623,Z2623⟩,⟨Z3739,(R (R Z7757 u28 28) u116 116),Z3739,Z3739⟩⟩,⟨⟨Z774,(R Z5308 u117 117),Z774,Z774⟩,⟨Z1839,Z6068,Z1839,Z1839⟩,⟨(R u57 Z2942 57),Z6893,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4666,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1137 7),(R (R Z5502 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2188,(R Z6372 u18 18),Z2188,Z2188⟩,⟨Z3351,(R Z7412 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z334,(R (R Z5035 u63 63) u127 127),Z334,Z334⟩,⟨Z1447,(R Z5756 u107 107),Z1447,Z1447⟩,⟨(R Z2451 u127 127),Z6586,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3574,(R (R Z7595 u28 28) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u76 Z592 76),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1753,(R (R Z5862 u63 63) u127 127),Z1753,Z1753⟩,⟨(R Z2663 u116 116),(R Z6800 u18 18),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3786,Z7797,Z3786,Z3786⟩⟩,⟨⟨(R u65 Z856 65),(R Z5353 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1908,Z6118,Z1908,Z1908⟩,⟨(R u121 Z2959 121),(R Z6961 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4905 u84 84) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u120 Z1224 120),(R (R Z5580 u63 63) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2248,(R Z6409 u28 28),Z2248,Z2248⟩,⟨Z3388,(R Z7457 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z395 1),(R Z5063 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1558,(R (R Z5778 u63 63) u127 127),Z1558,Z1558⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z6646 u116 116),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3619,(R Z7673 u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u77 Z644 77),Z5210,(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1788,Z5978,Z1788,Z1788⟩,⟨Z2729,(R (R Z6843 u28 28) u104 104),Z2729,Z2729⟩,⟨Z3833,Z7827,Z3833,Z3833⟩⟩,⟨⟨Z938,(R (R Z5384 u90 90) u107 107),Z938,Z938⟩,⟨Z1977,(R Z6178 u18 18),Z1977,Z1977⟩,⟨(R u57 Z3022 57),Z7024,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4319⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4950 u90 90),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1341,Z5633,Z1341,Z1341⟩,⟨(R u76 Z2288 76),Z6460,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3470,(R Z7506 u18 18),Z3470,Z3470⟩⟩,⟨⟨Z459,(R Z5088 u84 84),Z459,Z459⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5802 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2581,(R Z6694 u116 116),Z2581,Z2581⟩,⟨Z3692,(R Z7738 u28 28),Z3692,Z3692⟩⟩,⟨⟨(R Z704 u80 80),Z5275,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1823,Z6018,Z1823,Z1823⟩,⟨Z2837,(R Z6867 u116 116),Z2837,Z2837⟩,Z3876⟩,⟨⟨(R (R Z994 u18 18) u28 28),(R (R Z5413 u90 90) u117 117),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨(R u71 Z2023 71),Z6224,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3120 u128 128),Z7146,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R Z4466 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4602 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1103,(R Z5479 u107 107),Z1103,Z1103⟩,⟨(R Z2159 u46 46),(R Z6340 u80 80),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3317,Z7275,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z310 7),Z5014,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1386,Z5688,Z1386,Z1386⟩,⟨(R Z2396 u102 102),(R Z6544 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3533,(R (R Z7562 u18 18) u116 116),Z3533,Z3533⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u65 Z1703 65),(R Z5839 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,(R Z6762 u116 116),Z2635,Z2635⟩,⟨Z3758,(R (R Z7764 u28 28) u116 116),Z3758,Z3758⟩⟩,⟨⟨Z782,(R Z5317 u90 90),Z782,Z782⟩,⟨Z1853,Z6080,Z1853,Z1853⟩,⟨(R u57 Z2946 57),Z6897,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4185 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4687,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1145 7),(R Z5517 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2198,(R Z6380 u18 18),Z2198,Z2198⟩,⟨Z3357,(R (R Z7421 u80 80) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5041 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u77 Z1479 77),Z5761,(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2459,Z6600,Z2459,Z2459⟩,⟨Z3591,(R Z7613 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1760 u102 102),(R Z5895 u80 80),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2669,(R Z6808 u28 28),Z2669,Z2669⟩,⟨Z3799,(R Z7808 u104 104),Z3799,Z3799⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5358 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6136,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z2963 121),(R Z6969 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4267 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4915 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1239 57),Z5593,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2256,Z6416,Z2256,Z2256⟩,⟨Z3415,(R (R Z7469 u80 80) u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5069 u84 84) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1580,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1580,Z1580⟩,⟨(R u57 Z2518 57),Z6658,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3647,(R Z7689 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u77 (R Z650 u69 69) 77),(R Z5231 u117 117),(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨Z1797,(R Z5990 u28 28),Z1797,Z1797⟩,⟨Z2744,Z6849,Z2744,Z2744⟩,⟨Z3858,(R Z7834 u104 104),Z3858,Z3858⟩⟩,⟨⟨Z943,(R Z5390 u90 90),Z943,Z943⟩,⟨(R u7 Z1987 7),Z6188,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3046 121),(R Z7034 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4957 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1363 u28 28),(R Z5643 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2318 u13 13) u46 46),Z6480,(R (R Z2318 u13 13) u46 46),(R (R Z2318 u13 13) u46 46)⟩,⟨Z3498,(R Z7516 u18 18),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z467 76),(R Z5095 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1637,(R (R Z5807 u107 107) u117 117),Z1637,Z1637⟩,⟨(R Z2586 u18 18),Z6713,(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3710,(R Z7742 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1827,Z6028,Z1827,Z1827⟩,⟨(R u120 Z2857 120),(R (R Z6876 u104 104) u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3881⟩,⟨⟨Z1032,Z5429,Z1032,Z1032⟩,⟨(R Z2055 u56 56),(R (R Z6294 u18 18) u80 80),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7155,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4486⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4510 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5445 u107 107),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u57 Z2099 57),(R (R Z6310 u28 28) u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7189 u80 80),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z284,(R (R Z4965 u63 63) u127 127),Z284,Z284⟩,⟨Z1370,Z5665,Z1370,Z1370⟩,⟨Z2332,Z6500,Z2332,Z2332⟩,⟨Z3509,(R (R (R Z7526 u18 18) u28 28) u104 104),Z3509,Z3509⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5111 u84 84) u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5817,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R Z2610 u116 116),Z6728,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3719,(R (R Z7749 u28 28) u104 104),Z3719,Z3719⟩⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R Z5294 u117 117),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨Z1832,(R Z6042 u80 80),Z1832,Z1832⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6886 u80 80),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4635 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1121,Z5489,Z1121,Z1121⟩,⟨Z2173,(R Z6354 u18 18),Z2173,Z2173⟩,⟨Z3326,(R (R Z7398 u18 18) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z319 71),(R Z5022 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1392,Z5696,Z1392,Z1392⟩,⟨Z2412,(R Z6554 u28 28),Z2412,Z2412⟩,⟨Z3563,(R Z7588 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5153 u84 84) u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u38 Z1724 38),(R (R Z5846 u63 63) u127 127),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2655,(R Z6790 u80 80),Z2655,Z2655⟩,⟨Z3775,Z7779,Z3775,Z3775⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5336 u90 90) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6092,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u121 Z2951 121),(R Z6915 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4199⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4715 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1187,(R (R Z5550 u63 63) u127 127),Z1187,Z1187⟩,⟨Z2212,(R Z6392 u18 18),Z2212,Z2212⟩,⟨Z3376,(R (R Z7442 u80 80) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5050 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1536 126),Z5769,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6622 u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3610,Z7627,Z3610,Z3610⟩⟩,⟨⟨(R u77 Z629 77),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u77 Z629 77),(R u77 Z629 77)⟩,⟨Z1765,Z5960,Z1765,Z1765⟩,⟨Z2680,Z6822,Z2680,Z2680⟩,⟨Z3809,(R Z7818 u104 104),Z3809,Z3809⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5375 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u38 Z1931 38),(R Z6150 u104 104),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6995 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4287 u90 90)⟩⟩,⟨⟨⟨Z160,Z4935,Z160,Z160⟩,⟨(R u121 Z1277 121),(R Z5618 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2281 76),Z6436,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3428,(R Z7490 u18 18),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5078 u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5794 u107 107),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u121 Z2542 121),(R Z6676 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3671,Z7698,Z3671,Z3671⟩⟩,⟨⟨(R (R (R Z676 u13 13) u30 30) u46 46),Z5251,(R (R (R Z676 u13 13) u30 30) u46 46),(R (R (R Z676 u13 13) u30 30) u46 46)⟩,⟨(R Z1816 u107 107),Z6004,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6858 u104 104),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3863,(R Z7849 u116 116),Z3863,Z3863⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R Z5399 u90 90) u117 117),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u7 Z1996 7),Z6208,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3092 u64 64),Z7100,(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R Z4366 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4570,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1076,(R Z5450 u117 117),Z1076,Z1076⟩,⟨(R u121 Z2126 121),(R Z6322 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),Z7223,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z4979,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1375,(R (R Z5671 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2342,Z6520,Z2342,Z2342⟩,⟨Z3519,(R Z7542 u18 18),Z3519,Z3519⟩⟩,⟨⟨Z512,(R Z5125 u84 84),Z512,Z512⟩,⟨(R u65 Z1689 65),(R (R Z5827 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2616,(R Z6743 u104 104),Z2616,Z2616⟩,⟨Z3735,(R Z7753 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u71 Z751 71),Z5301,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1836,Z6050,Z1836,Z1836⟩,⟨(R u57 Z2939 57),Z6890,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4651,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1128,Z5494,Z1128,Z1128⟩,⟨Z2185,(R (R Z6363 u18 18) u28 28),Z2185,Z2185⟩,⟨Z3337,(R (R (R Z7406 u18 18) u80 80) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u76 Z1430 76),(R (R Z5707 u63 63) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6576,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3569,(R (R Z7592 u28 28) u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5158 u84 84) u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1741,(R (R Z5856 u63 63) u127 127),Z1741,Z1741⟩,⟨(R Z2660 u116 116),(R (R Z6796 u18 18) u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3782,(R (R Z7789 u104 104) u116 116),Z3782,Z3782⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5348 u90 90) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z1879 38),(R Z6110 u80 80),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u121 Z2956 121),(R Z6951 u18 18),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4223⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4730 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1206 u56 56),(R (R Z5565 u63 63) u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2244,(R Z6400 u18 18),Z2244,Z2244⟩,⟨Z3384,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z5057 u84 84) u90 90),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1547 u90 90),Z5774,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6638,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3615,Z7636,Z3615,Z3615⟩⟩,⟨⟨(R u77 Z637 77),(R (R Z5204 u90 90) u117 117),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1773,(R Z5972 u80 80),Z1773,Z1773⟩,⟨(R Z2689 u56 56),(R Z6839 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3824,(R Z7823 u104 104),Z3824,Z3824⟩⟩,⟨⟨Z924,(R (R (R Z5381 u63 63) u90 90) u127 127),Z924,Z924⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z6164 u116 116),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨Z3018,(R Z7007 u116 116),Z3018,Z3018⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4945 u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R (R Z1310 u18 18) u28 28) u30 30),(R (R (R Z5624 u63 63) u107 107) u127 127),(R (R (R Z1310 u18 18) u28 28) u30 30),(R (R (R Z1310 u18 18) u28 28) u30 30)⟩,⟨Z2285,Z6448,Z2285,Z2285⟩,⟨Z3456,(R Z7498 u18 18),Z3456,Z3456⟩⟩,⟨⟨Z440,(R (R Z5083 u84 84) u90 90),Z440,Z440⟩,⟨Z1606,(R (R Z5798 u107 107) u117 117),Z1606,Z1606⟩,⟨Z2561,(R Z6688 u104 104),Z2561,Z2561⟩,⟨Z3689,(R Z7734 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u77 Z685 77),(R Z5268 u107 107),(R u77 Z685 77),(R u77 Z685 77)⟩,⟨Z1820,(R Z6012 u104 104),Z1820,Z1820⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6864 u104 104),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3873⟩,⟨⟨Z980,(R Z5406 u90 90),Z980,Z980⟩,⟨(R u71 Z2019 71),Z6218,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3107,(R (R Z7135 u28 28) u116 116),Z3107,Z3107⟩,Z4431⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4587 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1098 u18 18) u30 30),Z5471,(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨Z2145,(R Z6334 u80 80),Z2145,Z2145⟩,⟨(R u126 Z3208 126),(R Z7254 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4997,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1379,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1379,Z1379⟩,⟨(R u126 Z2386 126),(R Z6538 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3527,(R (R Z7558 u18 18) u104 104),Z3527,Z3527⟩⟩,⟨⟨Z519,(R Z5132 u84 84),Z519,Z519⟩,⟨(R u65 Z1698 65),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2625,Z6757,Z2625,Z2625⟩,⟨Z3741,(R (R Z7759 u28 28) u104 104),Z3741,Z3741⟩⟩,⟨⟨Z778,(R (R (R Z5309 u63 63) u117 117) u127 127),Z778,Z778⟩,⟨Z1842,Z6070,Z1842,Z1842⟩,⟨(R u57 Z2943 57),Z6894,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4670 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1139 7),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2193,(R Z6374 u18 18),Z2193,Z2193⟩,⟨Z3352,(R (R Z7413 u28 28) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z335 7),Z5036,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1470 u13 13) u30 30),(R (R Z5757 u107 107) u117 117),(R (R Z1470 u13 13) u30 30),(R (R Z1470 u13 13) u30 30)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6588,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3575,(R Z7596 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R (R Z5171 u63 63) u84 84) u127 127),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1754,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1754,Z1754⟩,⟨(R Z2664 u116 116),(R (R Z6801 u18 18) u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3789,(R Z7798 u104 104),Z3789,Z3789⟩⟩,⟨⟨Z859,(R (R Z5354 u90 90) u107 107),Z859,Z859⟩,⟨(R (R (R Z1920 u69 69) u102 102) u117 117),Z6120,(R (R (R Z1920 u69 69) u102 102) u117 117),(R (R (R Z1920 u69 69) u102 102) u117 117)⟩,⟨(R u121 Z2960 121),Z6962,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4247⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4906 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u120 Z1228 120),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2250,(R Z6410 u28 28),Z2250,Z2250⟩,⟨Z3390,(R Z7458 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5064 u84 84) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1564,Z5781,Z1564,Z1564⟩,⟨Z2507,Z6652,Z2507,Z2507⟩,⟨Z3620,Z7675,Z3620,Z3620⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),Z5216,(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨Z1790,Z5980,Z1790,Z1790⟩,⟨Z2735,(R Z6844 u28 28),Z2735,Z2735⟩,⟨Z3837,(R Z7828 u116 116),Z3837,Z3837⟩⟩,⟨⟨Z940,(R (R (R Z5386 u90 90) u107 107) u117 117),Z940,Z940⟩,⟨(R u7 Z1981 7),(R Z6180 u18 18),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),(R Z7025 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4322⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4951 u63 63) u90 90) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1355,(R (R Z5637 u63 63) u127 127),Z1355,Z1355⟩,⟨(R Z2289 u107 107),Z6468,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3471,(R (R Z7507 u18 18) u104 104),Z3471,Z3471⟩⟩,⟨⟨Z460,(R Z5090 u84 84),Z460,Z460⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5803 u107 107) u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2582 u18 18),(R Z6695 u116 116),(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3696,(R (R Z7739 u28 28) u116 116),Z3696,Z3696⟩⟩,⟨⟨Z705,(R (R Z5276 u63 63) u127 127),Z705,Z705⟩,⟨Z1824,Z6020,Z1824,Z1824⟩,⟨(R Z2848 u56 56),(R Z6869 u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3877⟩,⟨⟨(R (R Z996 u18 18) u28 28),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨(R Z2024 u104 104),(R Z6226 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7147 u104 104),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R (R Z4467 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4607 u107 107) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1105,Z1105⟩,⟨(R Z2161 u46 46),(R (R Z6342 u80 80) u116 116),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3318,(R Z7276 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z314 7),Z5015,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1388,(R Z5689 u117 117),Z1388,Z1388⟩,⟨Z2401,(R Z6546 u28 28),Z2401,Z2401⟩,⟨Z3534,(R (R Z7564 u18 18) u116 116),Z3534,Z3534⟩⟩,⟨⟨Z531,(R (R Z5148 u84 84) u107 107),Z531,Z531⟩,⟨(R u65 Z1704 65),Z5841,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2637,(R (R Z6779 u18 18) u80 80),Z2637,Z2637⟩,⟨Z3759,(R (R Z7766 u28 28) u116 116),Z3759,Z3759⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5318 u90 90) u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1859,(R Z6082 u104 104),Z1859,Z1859⟩,⟨(R u57 Z2947 57),Z6898,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4690 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1146 7),(R (R Z5520 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2204,(R (R Z6382 u18 18) u104 104),Z2204,Z2204⟩,⟨Z3359,(R Z7427 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z340 7),Z5042,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u77 Z1487 77),(R Z5764 u117 117),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2461,Z6602,Z2461,Z2461⟩,⟨Z3593,Z7614,Z3593,Z3593⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5179 u84 84) u117 117),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R Z1761 u102 102),Z5918,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2670,Z6811,Z2670,Z2670⟩,⟨Z3801,(R Z7809 u104 104),Z3801,Z3801⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5361 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u38 Z1925 38),Z6138,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u121 Z2964 121),Z6976,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4917 u84 84) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1242 57),Z5596,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2259,Z6424,Z2259,Z2259⟩,⟨Z3422,(R (R Z7472 u80 80) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z5071 u84 84),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1582,(R (R Z5788 u63 63) u127 127),Z1582,Z1582⟩,⟨(R u57 Z2521 57),Z6660,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3649,(R Z7690 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u77 (R Z651 u69 69) 77),Z5241,(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨Z1803,(R Z5992 u28 28),Z1803,Z1803⟩,⟨Z2772,(R Z6851 u104 104),Z2772,Z2772⟩,⟨Z3859,(R Z7838 u116 116),Z3859,Z3859⟩⟩,⟨⟨Z958,(R (R Z5393 u90 90) u117 117),Z958,Z958⟩,⟨(R u7 Z1990 7),Z6192,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),(R Z7051 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4341⟩⟩,⟨⟨⟨Z247,Z4959,Z247,Z247⟩,⟨(R Z1364 u28 28),(R (R Z5646 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2319 u13 13) u46 46),Z6484,(R (R Z2319 u13 13) u46 46),(R (R Z2319 u13 13) u46 46)⟩,⟨Z3501,(R (R Z7520 u18 18) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z470 76),(R Z5096 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1643,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1643,Z1643⟩,⟨Z2596,Z6714,Z2596,Z2596⟩,⟨Z3712,(R (R Z7743 u28 28) u104 104),Z3712,Z3712⟩⟩,⟨⟨(R u7 Z722 7),(R Z5288 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1828,Z6030,Z1828,Z1828⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6878,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R Z3939 u107 107)⟩,⟨⟨Z1038,(R (R Z5430 u63 63) u127 127),Z1038,Z1038⟩,⟨Z2083,(R (R Z6296 u18 18) u80 80),Z2083,Z2083⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7156 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4487⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4511 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5447,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u121 Z2115 121),(R (R Z6312 u28 28) u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3197 126),(R Z7195 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z287,(R Z4975 u117 117),Z287,Z287⟩,⟨Z1372,Z5667,Z1372,Z1372⟩,⟨(R u77 Z2334 77),Z6508,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3512,(R (R Z7527 u18 18) u28 28),Z3512,Z3512⟩⟩,⟨⟨Z484,(R (R (R Z5114 u63 63) u84 84) u127 127),Z484,Z484⟩,⟨Z1659,(R Z5819 u117 117),Z1659,Z1659⟩,⟨Z2611,(R Z6729 u116 116),Z2611,Z2611⟩,⟨Z3722,(R Z7750 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R u77 (R u71 Z746 71) 77),Z5296,(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨Z1833,(R Z6043 u80 80),Z1833,Z1833⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z6887 u18 18),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4643,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1124,(R Z5490 u117 117),Z1124,Z1124⟩,⟨Z2177,(R Z6356 u18 18),Z2177,Z2177⟩,⟨Z3328,(R (R Z7399 u18 18) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z320 71),(R Z5023 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1393,(R (R Z5697 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2423,(R Z6558 u28 28),Z2423,Z2423⟩,⟨Z3564,(R Z7589 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u76 Z580 76),(R Z5155 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1726,(R Z5848 u117 117),Z1726,Z1726⟩,⟨Z2656,(R (R Z6791 u80 80) u116 116),Z2656,Z2656⟩,⟨Z3776,(R Z7780 u116 116),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6094 u116 116),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u121 Z2953 121),(R Z6939 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4717 u63 63) u117 117) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1193,(R Z5552 u107 107),Z1193,Z1193⟩,⟨Z2213,(R (R Z6394 u18 18) u116 116),Z2213,Z2213⟩,⟨Z3378,(R (R Z7445 u28 28) u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z361 71),(R Z5052 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1541 126),(R Z5770 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6632,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3611,(R Z7628 u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u77 Z631 77),(R Z5195 u90 90),(R u77 Z631 77),(R u77 Z631 77)⟩,⟨Z1767,Z5962,Z1767,Z1767⟩,⟨Z2681,(R Z6824 u104 104),Z2681,Z2681⟩,⟨Z3818,Z7819,Z3818,Z3818⟩⟩,⟨⟨Z917,(R Z5376 u90 90),Z917,Z917⟩,⟨(R u38 Z1936 38),Z6154,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6996 u28 28) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4936 u63 63) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u121 Z1279 121),(R Z5620 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2282,Z6438,Z2282,Z2282⟩,⟨Z3430,(R (R Z7491 u18 18) u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R (R Z5795 u63 63) u107 107) u127 127),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u121 Z2547 121),(R Z6678 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3675,(R Z7713 u104 104),Z3675,Z3675⟩⟩,⟨⟨(R (R (R Z677 u13 13) u30 30) u46 46),Z5252,(R (R (R Z677 u13 13) u30 30) u46 46),(R (R (R Z677 u13 13) u30 30) u46 46)⟩,⟨(R Z1817 u107 107),Z6006,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2790 62),Z6859,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3864,(R Z7852 u116 116),Z3864,Z3864⟩⟩,⟨⟨(R Z969 u87 87),(R Z5401 u90 90),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1997 7),Z6212,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7105 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4575 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1079,(R (R Z5453 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u121 Z2128 121),(R Z6328 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),Z7224,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z4986,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1376,(R Z5673 u107 107),Z1376,Z1376⟩,⟨(R u126 Z2377 126),Z6524,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3521,(R (R Z7547 u18 18) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5126 u63 63) u84 84) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1692 65),(R Z5828 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2619,Z6745,Z2619,Z2619⟩,⟨Z3737,(R (R Z7754 u28 28) u104 104),Z3737,Z3737⟩⟩,⟨⟨Z762,(R (R Z5302 u63 63) u127 127),Z762,Z762⟩,⟨Z1837,Z6052,Z1837,Z1837⟩,⟨(R u57 Z2940 57),(R Z6891 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨Z35,Z4654,Z35,Z35⟩,⟨(R u7 Z1132 7),(R Z5495 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2186,(R Z6368 u18 18),Z2186,Z2186⟩,⟨Z3339,(R (R Z7408 u18 18) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z331 71),(R Z5032 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u76 Z1439 76),(R Z5754 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2449 u107 107),Z6580,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3570,(R Z7593 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5159 u84 84) u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1746,(R Z5858 u117 117),Z1746,Z1746⟩,⟨(R Z2661 u116 116),(R Z6798 u18 18),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3783,Z7791,Z3783,Z3783⟩⟩,⟨⟨(R u65 Z853 65),(R Z5350 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1885,(R Z6112 u80 80),Z1885,Z1885⟩,⟨(R u121 Z2957 121),(R Z6953 u18 18),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4227⟩⟩,⟨⟨⟨Z87,(R (R Z4731 u63 63) u127 127),Z87,Z87⟩,⟨(R Z1207 u56 56),(R (R Z5571 u63 63) u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2245,Z6404,Z2245,Z2245⟩,⟨Z3385,(R Z7454 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z387,(R Z5058 u84 84),Z387,Z387⟩,⟨Z1553,(R Z5775 u117 117),Z1553,Z1553⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6642,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3616,(R (R Z7650 u28 28) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u77 Z638 77),(R Z5206 u90 90),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨Z1782,(R Z5974 u18 18),Z1782,Z1782⟩,⟨(R Z2691 u56 56),(R Z6840 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3825,(R Z7824 u104 104),Z3825,Z3825⟩⟩,⟨⟨Z926,(R (R Z5382 u90 90) u107 107),Z926,Z926⟩,⟨(R (R u38 Z1949 38) u46 46),(R Z6174 u80 80),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u57 Z3020 57),(R Z7017 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4310 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4947 u90 90),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5631 u63 63) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u76 Z2286 76),Z6452,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3458,(R (R Z7499 u18 18) u116 116),Z3458,Z3458⟩⟩,⟨⟨Z450,(R (R Z5086 u84 84) u90 90),Z450,Z450⟩,⟨Z1614,(R Z5800 u107 107),Z1614,Z1614⟩,⟨Z2563,Z6690,Z2563,Z2563⟩,⟨Z3690,(R Z7735 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u77 Z686 77),Z5270,(R u77 Z686 77),(R u77 Z686 77)⟩,⟨Z1821,Z6014,Z1821,Z1821⟩,⟨(R u126 Z2816 126),Z6865,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3874⟩,⟨⟨Z989,(R (R (R Z5407 u63 63) u90 90) u127 127),Z989,Z989⟩,⟨(R u71 Z2021 71),Z6220,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7143 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4594 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1101 u18 18) u30 30),(R (R Z5472 u63 63) u127 127),(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨Z2151,(R Z6336 u80 80),Z2151,Z2151⟩,⟨(R u126 Z3209 126),(R (R Z7255 u28 28) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z308 7),Z5000,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1381,(R Z5683 u117 117),Z1381,Z1381⟩,⟨(R u126 Z2390 126),(R Z6539 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3530,(R (R (R Z7559 u18 18) u104 104) u116 116),Z3530,Z3530⟩⟩,⟨⟨(R u76 Z520 76),(R Z5133 u84 84),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u65 Z1700 65),(R (R Z5837 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,(R Z6759 u104 104),Z2632,Z2632⟩,⟨Z3753,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3753,Z3753⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5312 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1846,Z6074,Z1846,Z1846⟩,⟨(R u57 Z2944 57),Z6895,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4671 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1141 7),(R (R Z5508 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2194,(R Z6376 u18 18),Z2194,Z2194⟩,⟨Z3353,(R Z7416 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z336 7),Z5037,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1472 u13 13) u30 30),(R Z5759 u107 107),(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6592,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3579,Z7602,Z3579,Z3579⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5172 u84 84),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1758,(R (R Z5868 u63 63) u127 127),Z1758,Z1758⟩,⟨Z2665,(R Z6803 u18 18),Z2665,Z2665⟩,⟨Z3792,Z7799,Z3792,Z3792⟩⟩,⟨⟨Z897,(R Z5356 u90 90),Z897,Z897⟩,⟨(R (R (R Z1921 u69 69) u102 102) u117 117),Z6124,(R (R (R Z1921 u69 69) u102 102) u117 117),(R (R (R Z1921 u69 69) u102 102) u117 117)⟩,⟨(R u121 Z2961 121),Z6964,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4912 u84 84) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5586 u63 63) u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2253,(R Z6411 u28 28),Z2253,Z2253⟩,⟨Z3412,(R (R Z7459 u80 80) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z401 1),(R Z5065 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1574,(R (R Z5782 u63 63) u127 127),Z1574,Z1574⟩,⟨(R u57 Z2509 57),(R Z6654 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,(R Z7676 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),Z5220,(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨Z1791,Z5984,Z1791,Z1791⟩,⟨Z2738,(R Z6845 u28 28),Z2738,Z2738⟩,⟨Z3840,(R Z7830 u116 116),Z3840,Z3840⟩⟩,⟨⟨Z941,(R (R Z5388 u90 90) u107 107),Z941,Z941⟩,⟨(R u7 Z1984 7),Z6182,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),(R (R Z7029 u104 104) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4330⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4954,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1358,Z5641,Z1358,Z1358⟩,⟨Z2295,Z6472,Z2295,Z2295⟩,⟨Z3472,(R Z7509 u18 18),Z3472,Z3472⟩⟩,⟨⟨(R Z461 u12 12),(R Z5092 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5805 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2584 u18 18),(R Z6704 u116 116),(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3707,(R Z7740 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u7 Z710 7),(R Z5278 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1825,(R Z6022 u116 116),Z1825,Z1825⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6874 u104 104),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,Z3878⟩,⟨⟨Z1023,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1023,Z1023⟩,⟨(R u38 Z2031 38),(R Z6228 u116 116),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z3124,(R Z7150 u116 116),Z3124,Z3124⟩,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4614 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1108,Z5482,Z1108,Z1108⟩,⟨(R Z2162 u46 46),(R (R Z6344 u80 80) u116 116),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3319,(R (R Z7285 u104 104) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z315 7),Z5019,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1389,Z5691,Z1389,Z1389⟩,⟨Z2402,(R Z6548 u28 28),Z2402,Z2402⟩,⟨Z3545,(R Z7568 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R Z545 u107 107),(R Z5150 u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1706,(R (R Z5842 u63 63) u127 127),Z1706,Z1706⟩,⟨Z2639,(R (R Z6783 u28 28) u80 80),Z2639,Z2639⟩,⟨Z3760,Z7770,Z3760,Z3760⟩⟩,⟨⟨Z811,(R Z5321 u90 90),Z811,Z811⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6084 u104 104),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u57 Z2948 57),(R Z6899 u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4691 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1148 7),(R Z5528 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,(R Z6386 u18 18),Z2207,Z2207⟩,⟨Z3372,(R Z7428 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z341 7),(R Z5043 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1495,Z5766,Z1495,Z1495⟩,⟨Z2463,Z6606,Z2463,Z2463⟩,⟨Z3595,Z7615,Z3595,Z3595⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R (R Z5182 u63 63) u84 84) u127 127),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1762,Z5954,Z1762,Z1762⟩,⟨Z2674,(R Z6813 u104 104),Z2674,Z2674⟩,⟨Z3805,(R (R Z7810 u104 104) u116 116),Z3805,Z3805⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5362 u63 63) u90 90) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u38 Z1927 38),Z6142,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6979,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4919 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1248 57),(R (R Z5597 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2264 u12 12),Z6428,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3424,(R (R (R Z7481 u80 80) u104 104) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1585,(R Z5789 u107 107),Z1585,Z1585⟩,⟨(R u57 Z2522 57),Z6664,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3651,(R (R Z7692 u28 28) u104 104),Z3651,Z3651⟩⟩,⟨⟨Z652,(R Z5243 u117 117),Z652,Z652⟩,⟨(R Z1813 u107 107),Z5996,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 Z2777 62),Z6853,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3860,(R Z7840 u116 116),Z3860,Z3860⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z5395 u90 90),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u7 Z1992 7),(R Z6194 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),(R (R Z7080 u80 80) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4342⟩⟩,⟨⟨⟨(R u38 Z262 38),Z4960,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1365 u28 28),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2320 u13 13) u46 46),(R Z6486 u116 116),(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨Z3503,(R (R Z7522 u18 18) u28 28),Z3503,Z3503⟩⟩,⟨⟨Z473,(R Z5097 u84 84),Z473,Z473⟩,⟨(R Z1654 u128 128),(R (R Z5812 u107 107) u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2605,Z6722,Z2605,Z2605⟩,⟨Z3713,(R Z7744 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5291 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1829,Z6032,Z1829,Z1829⟩,⟨(R u120 Z2908 120),(R Z6879 u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z4071⟩,⟨⟨Z1044,Z5431,Z1044,Z1044⟩,⟨(R u57 Z2086 57),(R Z6300 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7158 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4494⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30361 ok30361)
