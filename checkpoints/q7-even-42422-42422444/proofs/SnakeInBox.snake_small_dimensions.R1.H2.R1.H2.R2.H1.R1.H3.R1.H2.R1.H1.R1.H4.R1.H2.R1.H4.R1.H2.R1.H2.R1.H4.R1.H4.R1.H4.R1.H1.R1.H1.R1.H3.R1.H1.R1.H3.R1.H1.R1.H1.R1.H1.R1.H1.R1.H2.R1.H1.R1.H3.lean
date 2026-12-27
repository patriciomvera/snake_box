import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s39451 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954846689523990552) (lf 90117) (lf 90117)) (node (lf 87046201075363972919787536) (lf 981886979388424246) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13624713411) (lf 1130484879457419272) (lf 13624713411) (lf 13624713411)) (node (lf 62129856897103) (lf 7969687068957837836296) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 95118293049477) (lf 85769020948508) (lf 95118293049477) (lf 95118293049477)) (node (lf 101166211170440) (lf 1026922976333332538) (lf 101166211170440) (lf 101166211170440)) (node (lf 112713566560397) (lf 1103478675661520916) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121024600) (lf 675621314945531924) (lf 8121024600) (lf 8121024600))) (node (node (lf 83418980840616371656237060) (lf 954857684640120876) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1450033) (lf 1008918473160097864) (lf 1450033) (lf 1450033)) (node (lf 66526426865689) (lf 138004682096672) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178789) (lf 8781442897289941483546) (lf 3178789) (lf 3178789))) (node (node (lf 50029725442067) (lf 1035926877187260468) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953526453) (lf 8486511196778003169364) (lf 12953526453) (lf 12953526453)) (node (lf 15504007363) (lf 16845832296) (lf 15504007363) (lf 15504007363)) (node (lf 1116998268757737483) (lf 7969903263730184568880) (lf 1116998268757737483) (lf 1116998268757737483)))) (node (node (node (lf 1597603) (lf 8486457120597125791768) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 7114129462) (lf 15235113123) (lf 15235113123)) (node (lf 97926090784102505085681668) (lf 1103486371437723656) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7584153648) (lf 972878683709308936) (lf 7584153648) (lf 7584153648))) (node (node (lf 385055) (lf 9150449837458353291292) (lf 385055) (lf 385055)) (node (lf 837765199746654370) (lf 9150611983537613340730) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1728595) (lf 1130493676490096662) (lf 1728595) (lf 1728595)) (node (lf 17249018049) (lf 6494019607249497178132) (lf 17249018049) (lf 17249018049))) (node (node (lf 117110136283269) (lf 864785693569187884) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879686289) (lf 1117012562409111624) (lf 11879686289) (lf 11879686289)) (node (lf 136903762026649) (lf 1130496976098770982) (lf 136903762026649) (lf 136903762026649)) (node (lf 3244337) (lf 118759604551712) (lf 3244337) (lf 3244337))) (node (node (lf 837756402579759250) (lf 8855301945472603127860) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34088820293674) (lf 136353669906516) (lf 34088820293674) (lf 34088820293674)) (node (lf 1892455) (lf 1130525565414785092) (lf 1892455) (lf 1892455)) (node (lf 702645108377616408) (lf 882809987549134910) (lf 702645108377616408) (lf 702645108377616408)))) (node (node (node (lf 13221568645) (lf 9150611964845915668504) (lf 13221568645) (lf 13221568645)) (node (lf 11611185285) (lf 1008926169741606966) (lf 11611185285) (lf 11611185285)) (node (lf 1884354) (lf 1103464381473275916) (lf 1884354) (lf 1884354)) (node (lf 2056437) (lf 7010429357724455305228) (lf 2056437) (lf 2056437))) (node (node (lf 11879456909) (lf 116558702215196) (lf 11879456909) (lf 11879456909)) (node (lf 130303739125925) (lf 12885491776) (lf 130303739125925) (lf 130303739125925)) (node (lf 48384216547396) (lf 134700509429786) (lf 48384216547396) (lf 48384216547396)) (node (lf 3211529) (lf 972859988789952534) (lf 3211529) (lf 3211529))) (node (node (lf 10671546515) (lf 954857686116761644) (lf 10671546515) (lf 10671546515)) (node (lf 3959840787) (lf 15435874376) (lf 3959840787) (lf 3959840787)) (node (lf 1126021967331803290) (lf 134702523826218) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3318163) (lf 101166076461092) (lf 3318163) (lf 3318163))) (node (node (lf 10537353364) (lf 9150503893848021368884) (lf 10537353364) (lf 10537353364)) (node (lf 34638576148527) (lf 9150612004428334268512) (lf 34638576148527) (lf 34638576148527)) (node (lf 62129454243941) (lf 134706147213416) (lf 62129454243941) (lf 62129454243941)) (lf 810731500642664472))) (node (node (node (lf 10268778629) (lf 9150359765465805717532) (lf 10268778629) (lf 10268778629)) (node (lf 15503515811) (lf 1080990361923141686) (lf 15503515811) (lf 15503515811)) (node (lf 120410282221763) (lf 1130514566540247052) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007269) (lf 738667311682322444) (lf 2007269) (lf 2007269))) (node (node (lf 10403111059) (lf 8855473069064303984668) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 8486511185782886891584) (lf 4228243499) (lf 4228243499)) (node (lf 16577716441) (lf 137999715434528) (lf 16577716441) (lf 16577716441)) (node (lf 3195157) (lf 972878684648833046) (lf 3195157) (lf 3195157))) (node (node (lf 119307280507029) (lf 1026915280154820652) (lf 119307280507029) (lf 119307280507029)) (node (lf 1098979476296319140) (lf 9150593979034708475980) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332622901280) (lf 1130522265537675312) (lf 53332622901280) (lf 53332622901280)) (node (lf 1116978477548142603) (lf 972868785957175334) (lf 1116978477548142603) (lf 1116978477548142603))) (node (node (lf 12819095707) (lf 123157382692916) (lf 12819095707) (lf 12819095707)) (node (lf 4362584112) (lf 15301689444) (lf 4362584112) (lf 4362584112)) (node (lf 58830516477995) (lf 666607518621007880) (lf 58830516477995) (lf 58830516477995)) (lf 10200989720)))) (node (node (node (node (lf 286727) (lf 83569997840408) (lf 286727) (lf 286727)) (node (lf 2885984291) (lf 12482723894) (lf 2885984291) (lf 2885984291)) (node (lf 1728707) (lf 134699301470216) (lf 1728707) (lf 1728707)) (node (lf 13503516619794991923246) (lf 882780298318970888) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 774704907479523460) (lf 7084387479601361141788) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 32438747504683) (lf 12482838586) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062962225558880396) (lf 1103486372243030036) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1121531563521802424) (lf 792714901499150356) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 99516339626131) (lf 94565113970732) (lf 99516339626131) (lf 99516339626131)) (node (lf 62125695672337) (lf 1117004865827602504) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526426767385) (lf 1103478676735262756) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211559) (lf 882790196339834906) (lf 3211559) (lf 3211559))) (node (node (lf 85231410240267290920763402) (lf 12080037940) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622837) (lf 123159530176596) (lf 16711622837) (lf 16711622837)) (node (lf 57731139018789) (lf 1130511271360757822) (lf 57731139018789) (lf 57731139018789)) (node (lf 1117009263874179083) (lf 909831590682116158) (lf 1117009263874179083) (lf 1117009263874179083)))) (node (node (node (lf 1409359877) (lf 116558433779736) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275619) (lf 1008918473160097846) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840311491) (lf 1103492968507588616) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175194289) (lf 855758702970912776) (lf 16175194289) (lf 16175194289))) (node (node (lf 1302673) (lf 1026906483658915868) (lf 1302673) (lf 1302673)) (node (lf 102266259726498) (lf 1080966172667363386) (lf 102266259726498) (lf 102266259726498)) (node (lf 14698586323) (lf 134702523662358) (lf 14698586323) (lf 14698586323)) (node (lf 1157561459784024256) (lf 7231979442191768993812) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 7822230218758660702340) (lf 1008900880974020652) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132503030833297) (lf 123152416637000) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232909905995) (lf 1130507971215212582) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244351) (lf 972881979022753824) (lf 3244351) (lf 3244351))) (node (node (lf 981886983952621714) (lf 954862082686779444) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105015911276699) (lf 125358956118106) (lf 105015911276699) (lf 105015911276699)) (node (lf 61029808365607) (lf 1130522267282505802) (lf 61029808365607) (lf 61029808365607)) (node (lf 8412417942723020161048) (lf 8781623064364780814404) (lf 8412417942723020161048) (lf 8412417942723020161048)))) (node (node (node (lf 11074183301) (lf 1080947480969691160) (lf 11074183301) (lf 11074183301)) (node (lf 15369281669) (lf 14630469686) (lf 15369281669) (lf 15369281669)) (node (lf 57730333745161) (lf 134699569905676) (lf 57730333745161) (lf 57730333745161)) (node (lf 2056439) (lf 8191020978444014092300) (lf 2056439) (lf 2056439))) (node (node (lf 1450129) (lf 8412724189696705167388) (lf 1450129) (lf 1450129)) (node (lf 130303739076749) (lf 8855355995265201438784) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307530437) (lf 1130496975293464602) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326217) (lf 7969732112650693017622) (lf 3326217) (lf 3326217))) (node (node (lf 13745439023113) (lf 8265123224305089069100) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550824099) (lf 1117024657037197384) (lf 12550824099) (lf 12550824099)) (node (lf 53332690034719) (lf 1103500667370799146) (lf 53332690034719) (lf 53332690034719)) (node (lf 3342697) (lf 828755801064947750) (lf 3342697) (lf 3342697))) (node (node (lf 1302559) (lf 8486457135990288580660) (lf 1302559) (lf 1302559)) (node (lf 11732412989545260630046) (lf 126458870415456) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 62129454243913) (lf 6272523563778688778248) (lf 62129454243913) (lf 62129454243913)) (lf 8412526029114077249560))) (node (node (node (lf 221195) (lf 8264952078723155656732) (lf 221195) (lf 221195)) (node (lf 12416508069) (lf 868406) (lf 12416508069) (lf 12416508069)) (node (lf 119860459299010) (lf 134699570495500) (lf 119860459299010) (lf 119860459299010)) (node (lf 8121147495) (lf 855785093665898508) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 136349911810076) (lf 14161240211) (lf 14161240211)) (node (lf 7449600047) (lf 1026926275271098432) (lf 7449600047) (lf 7449600047)) (node (lf 16577667223) (lf 16443179040) (lf 16577667223) (lf 16577667223)) (node (lf 3227927) (lf 855766399552307222) (lf 3227927) (lf 3227927))) (node (node (lf 101715094446217) (lf 126455380754476) (lf 101715094446217) (lf 101715094446217)) (node (lf 1098979476296204436) (lf 9150611993433217990732) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 17248821471) (lf 138000521297968) (lf 17248821471) (lf 17248821471)) (node (lf 918833285130780683) (lf 7969786166841337839658) (lf 918833285130780683) (lf 918833285130780683))) (node (node (lf 14966841503) (lf 9150611980239078457396) (lf 14966841503) (lf 14966841503)) (node (lf 106115691389105) (lf 1080990361923174502) (lf 106115691389105) (lf 106115691389105)) (node (lf 58830449360938) (lf 6272568599774962565128) (lf 58830449360938) (lf 58830449360938)) (lf 102264782405656)))) (node (node (node (node (lf 548883) (lf 7822338305145354944536) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 1116998268757737526) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 1103473177297993736) (lf 1613893) (lf 1613893)) (node (lf 16108085422) (lf 6493992579054663139336) (lf 16108085422) (lf 16108085422))) (node (node (lf 918828892453707908) (lf 837755299711893532) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 90067113590792198824411146) (lf 8486457139288823463994) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16175079629) (lf 1103500665894404116) (lf 16175079629) (lf 16175079629)) (node (lf 2105595) (lf 909808493555613716) (lf 2105595) (lf 2105595))) (node (node (lf 99516339658901) (lf 7084387488397454164012) (lf 99516339658901) (lf 99516339658901)) (node (lf 91882494649641645491191824) (lf 1035944469373550664) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 15101272277) (lf 1130507971080994852) (lf 15101272277) (lf 15101272277)) (node (lf 3326247) (lf 855777391849848864) (lf 3326247) (lf 3326247))) (node (node (lf 87421711769747) (lf 8264979113515059462196) (lf 87421711769747) (lf 87421711769747)) (node (lf 136902151184537) (lf 125358553464916) (lf 136902151184537) (lf 136902151184537)) (node (lf 57181383196708) (lf 1130525565012131902) (lf 57181383196708) (lf 57181383196708)) (node (lf 15033171979) (lf 1071961177267748926) (lf 15033171979) (lf 15033171979)))) (node (node (node (lf 2483134469) (lf 8412724187497681911832) (lf 2483134469) (lf 2483134469)) (node (lf 10773348927598900822020) (lf 1117004865827602486) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125907840311429) (lf 1103503963624030216) (lf 125907840311429) (lf 125907840311429)) (node (lf 974947) (lf 5534689831825006821388) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 1116978477548503068) (lf 1187857) (lf 1187857)) (node (lf 24741897609229) (lf 131953878499386) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728707) (lf 1130514567211335702) (lf 1728707) (lf 1728707)) (node (lf 3219847) (lf 7969903248337021779988) (lf 3219847) (lf 3219847))) (node (node (lf 84022336846697872777953286) (lf 1116987273641525292) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132504104607889) (lf 1035953265466703944) (lf 132504104607889) (lf 132504104607889)) (node (lf 51683154083914) (lf 1103500667102363686) (lf 51683154083914) (lf 51683154083914)) (node (lf 3162443) (lf 111057654333472) (lf 3162443) (lf 3162443))) (node (node (lf 15944730714125) (lf 1035926877187407924) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126004372998078618) (lf 1080983764853407834) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040911075) (lf 1130534361910591562) (lf 16040911075) (lf 16040911075)) (lf 85772107743256))) (node (node (node (lf 188423) (lf 131951596797976) (lf 188423) (lf 188423)) (node (lf 125906229436549) (lf 1080987063388209206) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979623499) (lf 1130494775330652172) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056419) (lf 6272568601973985820684) (lf 2056419) (lf 2056419))) (node (node (lf 3422724115) (lf 9150593952646429409308) (lf 3422724115) (lf 3422724115)) (node (lf 1062944631225090188) (lf 8265096213702441074752) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098997070630109380) (lf 1130507970409906202) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3260685) (lf 6494019608349008805910) (lf 3260685) (lf 3260685))) (node (node (lf 48929945346057) (lf 119858310889516) (lf 48929945346057) (lf 48929945346057)) (node (lf 29140480991253) (lf 8855392030659290234956) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101321435) (lf 1130534359763107882) (lf 15101321435) (lf 15101321435)) (node (lf 3342703) (lf 855785095410728998) (lf 3342703) (lf 3342703))) (node (node (lf 6375612447) (lf 116560312827956) (lf 6375612447) (lf 6375612447)) (node (lf 105565935583406) (lf 131956428636256) (lf 105565935583406) (lf 105565935583406)) (node (lf 66527500738633) (lf 5682263782215928414216) (lf 66527500738633) (lf 66527500738633)) (lf 98966247473176))) (node (node (node (lf 24740152582149) (lf 9150395794262824747036) (lf 24740152582149) (lf 24740152582149)) (node (lf 12416508041) (lf 864793387868880954) (lf 12416508041) (lf 12416508041)) (node (lf 5167988804) (lf 134700106776596) (lf 5167988804) (lf 5167988804)) (node (lf 16712130791) (lf 7969876222341210996748) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801122323) (lf 8043591158634331406380) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468655) (lf 8855473088855513284672) (lf 16040468655) (lf 16040468655)) (node (lf 1826967) (lf 138001863180320) (lf 1826967) (lf 1826967)) (node (lf 3195163) (lf 101165404782618) (lf 3195163) (lf 3195163))) (node (node (lf 828746454143238280) (lf 9150666019036560490540) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34638307581975) (lf 1117004865827848268) (lf 34638307581975) (lf 34638307581975)) (node (lf 6913040483) (lf 134703329247300) (lf 6913040483) (lf 6913040483)) (node (lf 12080021515) (lf 1071957877793341482) (lf 12080021515) (lf 12080021515))) (node (node (lf 35736342732817) (lf 1080962874132480052) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115624272048) (lf 136354877866086) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906676941) (lf 7453160220494521352200) (lf 15906676941) (lf 15906676941)) (lf 8043645190834743672856)))) (node (node (node (node (lf 1335429) (lf 9150503878454858579992) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 119852807815222) (lf 11476983971) (lf 11476983971)) (node (lf 55530505183301) (lf 1103478674856214536) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129856913457) (lf 6494019600652427411464) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 647185) (lf 8043645193033766928412) (lf 647185) (lf 647185)) (node (lf 96218878664867) (lf 119859250413626) (lf 96218878664867) (lf 96218878664867)) (node (lf 16107962572) (lf 137998642249748) (lf 16107962572) (lf 16107962572)) (node (lf 2007277) (lf 6272631656766815633428) (lf 2007277) (lf 2007277))) (node (node (lf 117110136316053) (lf 102266124582956) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953460911) (lf 14227767368) (lf 12953460911) (lf 12953460911)) (node (lf 15101272217) (lf 1130525563267301412) (lf 15101272217) (lf 15101272217)) (node (lf 3260715) (lf 96764002959392) (lf 3260715) (lf 3260715))) (node (node (lf 120407060603027) (lf 864790089333997620) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576115755) (lf 1117009263874359380) (lf 34638576115755) (lf 34638576115755)) (node (lf 1099008066820260004) (lf 1103492972534120516) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 868363) (lf 118759604682840) (lf 868363) (lf 868363)))) (node (node (node (lf 4630814725) (lf 123155503644696) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499043) (lf 116555346772022) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026932878448541828) (lf 1103512759717183496) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 811059) (lf 6124985642184786214924) (lf 811059) (lf 811059))) (node (node (lf 2214731785) (lf 8412670146501176623132) (lf 2214731785) (lf 2214731785)) (node (lf 24741830492172) (lf 1035933474257174592) (lf 24741830492172) (lf 24741830492172)) (node (lf 1744981) (lf 1130525562327777302) (lf 1744981) (lf 1744981)) (node (lf 3285391) (lf 693636812966674454) (lf 3285391) (lf 3285391))) (node (node (lf 10256632915856673923078) (lf 9150503889449974857772) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 3959857203) (lf 15301640264) (lf 3959857203) (lf 3959857203)) (node (lf 122610245001371) (lf 137999850209318) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277145) (lf 765702103586127908) (lf 3277145) (lf 3277145))) (node (node (lf 15944663597068) (lf 12080185396) (lf 15944663597068) (lf 15944663597068)) (node (lf 1564735) (lf 131956025983066) (lf 1564735) (lf 1564735)) (node (lf 135805726941351) (lf 1130534362850115672) (lf 135805726941351) (lf 135805726941351)) (lf 8486276976612030644248))) (node (node (node (lf 79791760533807327459983364) (lf 8043555121041219354652) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10847144912192639614982) (lf 1080989262411497526) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99739700883462732043010058) (lf 1130500272888872972) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859763) (lf 7010456379322219577356) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 8855464061865049227292) (lf 10134659219) (lf 10134659219)) (node (lf 3288719399) (lf 116561118134336) (lf 3288719399) (lf 3288719399)) (node (lf 1098997070629994644) (lf 1130522264061280282) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3244303) (lf 7453277321781414592534) (lf 3244303) (lf 3244303))) (node (node (lf 48930482233353) (lf 8855446056262632734764) (lf 48930482233353) (lf 48930482233353)) (node (lf 3557064724) (lf 8412724216084984234060) (lf 3557064724) (lf 3557064724)) (node (lf 123160269373598) (lf 1103489672657010736) (lf 123160269373598) (lf 123160269373598)) (node (lf 3219847) (lf 999900283486847014) (lf 3219847) (lf 3219847))) (node (node (lf 4228112407) (lf 8412724202890844700724) (lf 4228112407) (lf 4228112407)) (node (lf 105015844126878) (lf 9150621013826612281444) (lf 105015844126878) (lf 105015844126878)) (node (lf 13282196226605860028488) (lf 7010429355525432049672) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 1008889885857595416))) (node (node (node (lf 81000834017446539126980612) (lf 954848888547098652) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416589961) (lf 864793390150582330) (lf 12416589961) (lf 12416589961)) (node (lf 13758980293) (lf 1103473178103300116) (lf 13758980293) (lf 13758980293)) (node (lf 66528440295513) (lf 6493929535256949604372) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 46732801187861) (lf 9150395803058917769260) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 12885770304) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769429) (lf 134705073340448) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211553) (lf 8781397861293667696666) (lf 3211553) (lf 3211553))) (node (node (lf 972878684850667656) (lf 918833285130797108) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 531458844581576742) (lf 136353133035596) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 106993846205060452603936802) (lf 138003206307928) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 864793387331960839) (lf 855785096081817648) (lf 864793387331960839) (lf 864793387331960839))) (node (node (lf 53330676293649) (lf 131953475846196) (lf 53330676293649) (lf 53330676293649)) (node (lf 140750441873584) (lf 136355548954736) (lf 140750441873584) (lf 140750441873584)) (node (lf 1957999) (lf 6051225685288554807304) (lf 1957999) (lf 1957999)) (lf 8855301930079440338968))))) (node (node (node (node (node (lf 155653) (lf 1008889885857742872) (lf 155653) (lf 155653)) (node (lf 87046201075363972785569808) (lf 1035930175722176566) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 14161584323) (lf 1103464381204840456) (lf 14161584323) (lf 14161584323)) (node (lf 61030076833871) (lf 8781343808202534502408) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 112710479093893) (lf 1080949679992520732) (lf 112710479093893) (lf 112710479093893)) (node (lf 101166882275464) (lf 1035930175722291258) (lf 101166882275464) (lf 101166882275464)) (node (lf 15906480325) (lf 1130500273425743892) (lf 15906480325) (lf 15906480325)) (node (lf 1153058410315284696) (lf 693635708623208468) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 86321931657363) (lf 981879282806997036) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737416622125) (lf 1035940071326974024) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526963769417) (lf 1130494776941264932) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195173) (lf 855785094605422618) (lf 3195173) (lf 3195173))) (node (node (lf 50031738724379) (lf 98963160481844) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288703129) (lf 1008922871877861460) (lf 106115288703129) (lf 106115288703129)) (node (lf 15504007331) (lf 134706147819630) (lf 15504007331) (lf 15504007331)) (node (lf 12885426187) (lf 8781623053369664536624) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 106663500726404) (lf 954846691000483864) (lf 106663500726404) (lf 106663500726404)) (node (lf 8338730055520019054755) (lf 131948912115766) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 1130507969201946632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175194349) (lf 101164197412872) (lf 16175194349) (lf 16175194349))) (node (node (lf 647199) (lf 105563585773596) (lf 647199) (lf 647199)) (node (lf 95669055742114) (lf 125356808634426) (lf 95669055742114) (lf 95669055742114)) (node (lf 6107603027) (lf 1130494776001740822) (lf 6107603027) (lf 6107603027)) (node (lf 17248952545) (lf 855785094202769428) (lf 17248952545) (lf 17248952545))) (node (node (lf 6641530511650192507012) (lf 9150449846254446313516) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16174686381) (lf 14630469704) (lf 16174686381) (lf 16174686381)) (node (lf 136904298930329) (lf 1130500274633703462) (lf 136904298930329) (lf 136904298930329)) (node (lf 3260721) (lf 12348882976) (lf 3260721) (lf 3260721))) (node (node (lf 981871590655615122) (lf 9150449850652492824628) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34088820293658) (lf 123159932829786) (lf 34088820293658) (lf 34088820293658)) (node (lf 57731273482279) (lf 134703328591940) (lf 57731273482279) (lf 57731273482279)) (node (lf 7084252369413516525592) (lf 972881980096708670) (lf 7084252369413516525592) (lf 7084252369413516525592)))) (node (node (node (lf 10000375941) (lf 125354526933016) (lf 10000375941) (lf 10000375941)) (node (lf 15369347237) (lf 1035947767908483126) (lf 15369347237) (lf 15369347237)) (node (lf 57730333745221) (lf 1130485979237498892) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007267) (lf 7231790286609372577804) (lf 2007267) (lf 2007267))) (node (node (lf 1187981) (lf 981870487788011548) (lf 1187981) (lf 1187981)) (node (lf 130303739125901) (lf 8043699256020504772672) (lf 130303739125901) (lf 130303739125901)) (node (lf 48384216547348) (lf 137999044313114) (lf 48384216547348) (lf 48384216547348)) (node (lf 3227913) (lf 82470351667222) (lf 3227913) (lf 3227913))) (node (node (lf 86871620378770) (lf 8855392013067104190508) (lf 86871620378770) (lf 86871620378770)) (node (lf 12550840499) (lf 131948912394312) (lf 12550840499) (lf 12550840499)) (node (lf 1126020317460381850) (lf 138001058709546) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162467) (lf 7231979450987862016036) (lf 3162467) (lf 3162467))) (node (node (lf 10537353356) (lf 112162266251316) (lf 10537353356) (lf 10537353356)) (node (lf 96111964126363120197550110) (lf 125359358771296) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66527500755045) (lf 138004682096744) (lf 66527500755045) (lf 66527500755045)) (lf 7527082313574408159256))) (node (node (node (lf 10268844169) (lf 94568469331996) (lf 10268844169) (lf 10268844169)) (node (lf 15503581351) (lf 15435874358) (lf 15503581351) (lf 15503581351)) (node (lf 119860459299010) (lf 1103500665357533196) (lf 119860459299010) (lf 119860459299010)) (node (lf 2007253) (lf 828753600296828940) (lf 2007253) (lf 2007253))) (node (node (lf 12013723795) (lf 126454307012636) (lf 12013723795) (lf 12013723795)) (node (lf 7449468971) (lf 9150593972437638709312) (lf 7449468971) (lf 7449468971)) (node (lf 14967054487) (lf 137999849668640) (lf 14967054487) (lf 14967054487)) (node (lf 3227925) (lf 101165136936982) (lf 3227925) (lf 3227925))) (node (node (lf 101715094462601) (lf 9150611975841031946284) (lf 101715094462601) (lf 101715094462601)) (node (lf 1098979476296319124) (lf 123158993305676) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510329888) (lf 1103503966308384816) (lf 6510329888) (lf 6510329888)) (node (lf 10469212171) (lf 8781623047872106397734) (lf 10469212171) (lf 10469212171))) (node (node (lf 14966579355) (lf 8486529193584326639668) (lf 14966579355) (lf 14966579355)) (node (lf 4362584096) (lf 9150666049822886068324) (lf 4362584096) (lf 4362584096)) (node (lf 60480320979018) (lf 5682272789415183171592) (lf 60480320979018) (lf 60480320979018)) (lf 837753098406936600)))) (node (node (node (node (lf 155659) (lf 1080947480969412632) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 105557948629046) (lf 2886000675) (lf 2886000675)) (node (lf 1859779) (lf 137997836353544) (lf 1859779) (lf 1859779)) (node (lf 132507192058031) (lf 972852292208558088) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 918820095555379332) (lf 8043618171436002656284) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 58827026571307) (lf 918836585679126586) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989323) (lf 1130507970007253012) (lf 6375989323) (lf 6375989323)) (node (lf 1153058410180837560) (lf 101165002129428) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 117108525670547) (lf 1080958476085542956) (lf 117108525670547) (lf 117108525670547)) (node (lf 11215908654132681342992) (lf 13690830920) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12691792317210304249880) (lf 1130500274499485732) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3227943) (lf 101166075904032) (lf 3227943) (lf 3227943))) (node (node (lf 85232590831888008332066826) (lf 7084387492795500675124) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136901614280857) (lf 8486529211176512684116) (lf 136901614280857) (lf 136901614280857)) (node (lf 57181383442500) (lf 1130514569895690302) (lf 57181383442500) (lf 57181383442500)) (node (lf 119853881704455) (lf 972881985465417790) (lf 119853881704455) (lf 119853881704455)))) (node (node (node (lf 2483101701) (lf 8412697165899917639704) (lf 2483101701) (lf 2483101701)) (node (lf 55528894341157) (lf 1035940071326974006) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182403) (lf 1130514566271811592) (lf 125908377182403) (lf 125908377182403)) (node (lf 16175177905) (lf 909801898499457032) (lf 16175177905) (lf 16175177905))) (node (node (lf 1433745) (lf 1035913683047874588) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 1116994970223198266) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 138001058545686) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 855765300040679444) (lf 3162371) (lf 3162371))) (node (node (lf 7822230220957683957892) (lf 1035922479140896812) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953460881) (lf 1080987063388209224) (lf 12953460881) (lf 12953460881)) (node (lf 52232909905947) (lf 1103489671985922086) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277119) (lf 104460584468512) (lf 3277119) (lf 3277119))) (node (node (lf 1286173) (lf 981883680853655604) (lf 1286173) (lf 1286173)) (node (lf 105015911211163) (lf 1035947768177016922) (lf 105015911211163) (lf 105015911211163)) (node (lf 65428391780391) (lf 1130525565817438282) (lf 65428391780391) (lf 65428391780391)) (node (lf 8486204919017992585240) (lf 1071964470836527172) (lf 8486204919017992585240) (lf 8486204919017992585240)))) (node (node (node (lf 13221666949) (lf 1116976278525526040) (lf 13221666949) (lf 13221666949)) (node (lf 99517413499013) (lf 1026943867054456886) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 137998104789004) (lf 1663051) (lf 1663051)) (node (lf 2023651) (lf 666609717644263436) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 8486511165991677591580) (lf 1204243) (lf 1204243)) (node (lf 792728653582860428) (lf 9150503900445091135552) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307530389) (lf 1130500273828397082) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178765) (lf 6494001593950499291158) (lf 3178765) (lf 3178765))) (node (node (lf 48929945346069) (lf 8412697176895033917484) (lf 48929945346069) (lf 48929945346069)) (node (lf 12550824083) (lf 16107044936) (lf 12550824083) (lf 12550824083)) (node (lf 12913153249393756454942) (lf 1130522265135022122) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244399) (lf 7010528451209908797478) (lf 3244399) (lf 3244399))) (node (node (lf 2214846491) (lf 954862084163272756) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405487) (lf 1117015860944126048) (lf 106115691405487) (lf 106115691405487)) (node (lf 66527500755017) (lf 6493884492663606050824) (lf 66527500755017) (lf 66527500755017)) (lf 8486313005409049673752))) (node (node (node (lf 352267) (lf 8412526031313100505116) (lf 352267) (lf 352267)) (node (lf 11208532105) (lf 1117024657037197366) (lf 11208532105) (lf 11208532105)) (node (lf 14631395522) (lf 1130534357749841932) (lf 14631395522) (lf 14631395522)) (node (lf 8121147447) (lf 882806691430170636) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 810742494550982700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702699) (lf 9150611986836148224064) (lf 11879702699) (lf 11879702699)) (node (lf 1827027) (lf 16845832224) (lf 1827027) (lf 1827027)) (node (lf 3277079) (lf 909809595080851478) (lf 3277079) (lf 3277079))) (node (node (lf 119307280490633) (lf 1080958476085968940) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638307680295) (lf 125358016593996) (lf 34638307680295) (lf 34638307680295)) (node (lf 17248821465) (lf 1130534360165761072) (lf 17248821465) (lf 17248821465)) (node (lf 1026919677798285323) (lf 792726999885283370) (lf 1026919677798285323) (lf 1026919677798285323))) (node (node (lf 999903581552459926) (lf 125356405981236) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197744825) (lf 1117019159479009382) (lf 141300197744825) (lf 141300197744825)) (node (lf 16175177957) (lf 6493929528659879837704) (lf 16175177957) (lf 16175177957)) (lf 864774696171208728)))) (node (node (node (node (lf 548899) (lf 8265060162915189489688) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 12885426230) (lf 11476967587) (lf 11476967587)) (node (lf 46734412128323) (lf 1130494775062216712) (lf 46734412128323) (lf 46734412128323)) (node (lf 131957436235950) (lf 7969732104954111623176) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 139275) (lf 102265050841116) (lf 139275) (lf 139275)) (node (lf 90068884478223274941366282) (lf 9150539925943575281722) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101173905) (lf 1130522263658627092) (lf 15101173905) (lf 15101173905)) (node (lf 2056429) (lf 972858889278324756) (lf 2056429) (lf 2056429))) (node (node (lf 117108525703317) (lf 8043618180232095678508) (lf 117108525703317) (lf 117108525703317)) (node (lf 11216124835161333678096) (lf 116555346772040) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16711885013) (lf 1130514568150859812) (lf 16711885013) (lf 16711885013)) (node (lf 3162411) (lf 972870983906312224) (lf 3162411) (lf 3162411))) (node (node (lf 102815008792731) (lf 8412553066105004310580) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622809) (lf 1035944469642133588) (lf 16711622809) (lf 16711622809)) (node (lf 125909316706469) (lf 134702925938750) (lf 125909316706469) (lf 125909316706469)) (node (lf 15301640199) (lf 909834889216999492) (lf 15301640199) (lf 15301640199)))) (node (node (node (lf 4630618117) (lf 1008889886529028120) (lf 4630618117) (lf 4630618117)) (node (lf 11611185315) (lf 13690830902) (lf 11611185315) (lf 11611185315)) (node (lf 125908377182341) (lf 1130525561388253192) (lf 125908377182341) (lf 125908377182341)) (node (lf 974931) (lf 5682263784414951669772) (lf 974931) (lf 974931))) (node (node (lf 1140957193) (lf 10469572636) (lf 1140957193) (lf 1140957193)) (node (lf 26941055082509) (lf 136351925076026) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728659) (lf 1103500666028621846) (lf 1728659) (lf 1728659)) (node (lf 3227907) (lf 6493947550754970746902) (lf 3227907) (lf 3227907))) (node (node (lf 10256524826167014998022) (lf 11543314476) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8855301943827497320592) (lf 125351439925320) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 51683154083866) (lf 1130522264866586662) (lf 51683154083866) (lf 51683154083866)) (node (lf 3195211) (lf 118754235842592) (lf 3195211) (lf 3195211))) (node (node (lf 18143888187405) (lf 98963160629300) (lf 18143888187405) (lf 18143888187405)) (node (lf 1126004372998013082) (lf 1117012562409242714) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 131407143526567) (lf 1103503968992739416) (lf 131407143526567) (lf 131407143526567)) (lf 7084324427007554584600))) (node (node (node (lf 319495) (lf 136349643374616) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 1117015860944044086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829174300739) (lf 1103475376589717516) (lf 58829174300739) (lf 58829174300739)) (node (lf 2056403) (lf 6493929530858903093260) (lf 2056403) (lf 2056403))) (node (node (lf 5570207763) (lf 123155772080156) (lf 5570207763) (lf 5570207763)) (node (lf 1062946280693858444) (lf 8486457142587358347328) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1098997070630109332) (lf 1103489671180615706) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3293453) (lf 7010528442413815775254) (lf 3293453) (lf 3293453))) (node (node (lf 18143619751945) (lf 8412724198492798189612) (lf 18143619751945) (lf 18143619751945)) (node (lf 3557179428) (lf 9150539935839179931724) (lf 3557179428) (lf 3557179428)) (node (lf 123710025195679) (lf 134702523875376) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162487) (lf 882806693175001126) (lf 3162487) (lf 3162487))) (node (node (lf 2080595991) (lf 8265123228703135580212) (lf 2080595991) (lf 2080595991)) (node (lf 105565935583390) (lf 136354475212896) (lf 105565935583390) (lf 105565935583390)) (node (lf 66528037642313) (lf 666607513789169672) (lf 66528037642313) (lf 66528037642313)) (lf 83567715991576))) (node (node (node (lf 42334217805837) (lf 98966515908636) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416589989) (lf 7527136375461634375738) (lf 12416589989) (lf 12416589989)) (node (lf 5167988748) (lf 137998641659924) (lf 5167988748) (lf 5167988748)) (node (lf 2040055) (lf 909804097522712588) (lf 2040055) (lf 2040055))) (node (node (lf 29139004497941) (lf 8264952087519248678956) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 126456722931776) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568621060246) (lf 138002265882656) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3244315) (lf 855768595756744730) (lf 3244315) (lf 3244315))) (node (node (lf 972861642219094152) (lf 131952938975276) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 65425170161703) (lf 13691076684) (lf 65425170161703) (lf 65425170161703)) (node (lf 7181475939) (lf 134703731900490) (lf 7181475939) (lf 7181475939)) (node (lf 102258474139655) (lf 7231979454286396899370) (lf 102258474139655) (lf 102258474139655))) (node (node (lf 53330676293661) (lf 1116991671688314932) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027620231119024) (lf 1117024657037197418) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906676909) (lf 7969669054559328321544) (lf 15906676909) (lf 15906676909)) (lf 8412580072309605793816)))) (node (node (node (node (lf 1597573) (lf 112160387203096) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 123151745351734) (lf 12013854883) (lf 12013854883)) (node (lf 55531042054213) (lf 1130500272620437512) (lf 55531042054213) (lf 55531042054213)) (node (lf 7584202856) (lf 7010528434717234380808) (lf 7584202856) (lf 7584202856))) (node (node (lf 385035) (lf 8412580074508629049372) (lf 385035) (lf 385035)) (node (lf 102816082665643) (lf 8412724206189379584058) (lf 102816082665643) (lf 102816082665643)) (node (lf 15034056848) (lf 1130534358286712852) (lf 15034056848) (lf 15034056848)) (node (lf 140754267570412) (lf 6493992585651732906004) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 99516339626117) (lf 864785691287486508) (lf 99516339626117) (lf 99516339626117)) (node (lf 16174686383) (lf 1026940568519524424) (lf 16174686383) (lf 16174686383)) (node (lf 16711884953) (lf 134701181108260) (lf 16711884953) (lf 16711884953)) (node (lf 3309867) (lf 104465953177632) (lf 3309867) (lf 3309867))) (node (node (lf 120409073885339) (lf 7527136372163099492404) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576115739) (lf 14227947604) (lf 34638576115739) (lf 34638576115739)) (node (lf 1099004218327990436) (lf 1130514570298343492) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 16643981319) (lf 1071975470918910040) (lf 16643981319) (lf 16643981319)))) (node (node (node (lf 9463472261) (lf 8486529178191163850776) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565667) (lf 1080980466318344246) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276495052932) (lf 1130534357481406472) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 679987) (lf 6272559594774731063308) (lf 679987) (lf 679987))) (node (node (lf 3288473609) (lf 8486457122796149047324) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292645) (lf 105560230395968) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972369429) (lf 134700241584150) (lf 48933972369429) (lf 48933972369429)) (node (lf 3293443) (lf 792716001010778134) (lf 3293443) (lf 3293443))) (node (node (lf 10256632915856606773254) (lf 112161729380396) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3557187619) (lf 126450951569480) (lf 3557187619) (lf 3557187619)) (node (lf 120410684874907) (lf 1130534359494672422) (lf 120410684874907) (lf 120410684874907)) (node (lf 3342681) (lf 792723701350400036) (lf 3342681) (lf 3342681))) (node (node (lf 17594132365324) (lf 8265060178308352278580) (lf 17594132365324) (lf 17594132365324)) (node (lf 35738356244535) (lf 136354072559706) (lf 35738356244535) (lf 35738356244535)) (node (lf 16040911015) (lf 134705073422430) (lf 16040911015) (lf 16040911015)) (lf 774702705905336344))) (node (node (node (lf 9740205138888510980100) (lf 8264916049926136627228) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10847144912193109417990) (lf 1117018059967332406) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291179273090748661770) (lf 134702523580428) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1728691) (lf 101164465258508) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 9150611967044938924060) (lf 10403094675) (lf 10403094675)) (node (lf 4228259887) (lf 981890278997311552) (lf 4228259887) (lf 4228259887)) (node (lf 14967054547) (lf 1130525562596212762) (lf 14967054547) (lf 14967054547)) (node (lf 3260687) (lf 7969786155846221561878) (lf 3260687) (lf 3260687))) (node (node (lf 396334361072533512) (lf 9150593961442522431532) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 101716973740181) (lf 8486511192379956658252) (lf 101716973740181) (lf 101716973740181)) (node (lf 1843297) (lf 1130511270421233712) (lf 1843297) (lf 1843297)) (node (lf 1116976278524854283) (lf 101166210678822) (lf 1116976278524854283) (lf 1116976278524854283))) (node (node (lf 6375596055) (lf 8486511179185817124916) (lf 6375596055) (lf 6375596055)) (node (lf 1581121) (lf 126459138850916) (lf 1581121) (lf 1581121)) (node (lf 61030076801099) (lf 7453151213295266594824) (lf 61030076801099) (lf 61030076801099)) (lf 1035911484024471576))) (node (node (node (lf 95118293082253) (lf 1008892084880850972) (lf 95118293082253) (lf 95118293082253)) (node (lf 828759099600830600) (lf 105565599039546) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15906480331) (lf 1130494775867523092) (lf 15906480331) (lf 15906480331)) (node (lf 66528373178456) (lf 828744804740546580) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 46732801122309) (lf 98967589650476) (lf 46732801122309) (lf 46732801122309)) (node (lf 16040452263) (lf 9150666030031676768320) (lf 16040452263) (lf 16040452263)) (node (lf 53332287332377) (lf 138003608223776) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244321) (lf 6494019610548032061466) (lf 3244321) (lf 3244321))) (node (node (lf 972878684850651272) (lf 954862082686631988) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 531458844581576726) (lf 9150566961834990714964) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 15504023779) (lf 134705074077790) (lf 15504023779) (lf 15504023779)) (node (lf 12482723851) (lf 972878686393663536) (lf 12482723851) (lf 12482723851))) (node (node (lf 87045020344130017658339344) (lf 136351522422836) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1597507) (lf 1103458883646619656) (lf 1597507) (lf 1597507)) (node (lf 62129856929895) (lf 6272586614173472079880) (lf 62129856929895) (lf 62129856929895)) (lf 9150449835259330035736))))) (node (node (node (node (node (lf 286725) (lf 1026904284635660312) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 102261695397942) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 1130485978969063432) (lf 15235326147) (lf 15235326147)) (node (lf 110620845065368920025317422) (lf 792708304429383688) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112711552835717) (lf 1116978477548355612) (lf 112711552835717) (lf 112711552835717)) (node (lf 101166882259080) (lf 1080966172667084858) (lf 101166882259080) (lf 101166882259080)) (node (lf 13758931085) (lf 134702523645972) (lf 13758931085) (lf 13758931085)) (node (lf 1153058410315284664) (lf 828747003763834900) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 99516071190675) (lf 1008900880973873196) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416605713) (lf 112157300195400) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332287234073) (lf 1103475378200330276) (lf 53332287234073) (lf 53332287234073)) (node (lf 3309861) (lf 882806692369694746) (lf 3309861) (lf 3309861))) (node (node (lf 50031738740763) (lf 1080962874132054068) (lf 50031738740763) (lf 50031738740763)) (node (lf 136902151184565) (lf 8855446078252865290324) (lf 136902151184565) (lf 136902151184565)) (node (lf 1035953273856082082) (lf 138004682702958) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 112157300195339) (lf 1071953475720249392) (lf 112157300195339) (lf 112157300195339)))) (node (node (node (lf 1089541) (lf 8855392002071987912728) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 136347495497782) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 1103489669972656136) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17248952559) (lf 7231979435594699227144) (lf 17248952559) (lf 17248952559))) (node (node (lf 647215) (lf 954848888547246108) (lf 647215) (lf 647215)) (node (lf 102266259734699) (lf 8855473085556978401338) (lf 102266259734699) (lf 102266259734699)) (node (lf 5704933443) (lf 1130496975025029142) (lf 5704933443) (lf 5704933443)) (node (lf 17248952513) (lf 972878684514615316) (lf 17248952513) (lf 17248952513))) (node (node (lf 7822122132367603810436) (lf 105564659515436) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751766673) (lf 1026943867054456904) (lf 106114751766673) (lf 106114751766673)) (node (lf 1117015867454554264) (lf 134702523793446) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3309873) (lf 130854232637472) (lf 3309873) (lf 3309873))) (node (node (lf 981886983952629915) (lf 105565196386356) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 34088820228122) (lf 8486529214475047567450) (lf 34088820228122) (lf 34088820228122)) (node (lf 61029942616103) (lf 1103512763743715396) (lf 61029942616103) (lf 61029942616103)) (node (lf 702645109585575960) (lf 1071961172301643838) (lf 702645109585575960) (lf 702645109585575960)))) (node (node (node (lf 11074117765) (lf 8855473066865280729112) (lf 11074117765) (lf 11074117765)) (node (lf 12148056197) (lf 1080983764853276726) (lf 12148056197) (lf 12148056197)) (node (lf 48933166948361) (lf 1103466580496564236) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007251) (lf 7453151215494289850380) (lf 2007251) (lf 2007251))) (node (node (lf 11879456905) (lf 9150566931048665137180) (lf 11879456905) (lf 11879456905)) (node (lf 97318390243469) (lf 8412634137495366893632) (lf 97318390243469) (lf 97318390243469)) (node (lf 46734747664404) (lf 1130493676758532122) (lf 46734747664404) (lf 46734747664404)) (node (lf 3260681) (lf 6272631657866327261206) (lf 3260681) (lf 3260681))) (node (node (lf 1253401) (lf 9150539918246993887276) (lf 1253401) (lf 1253401)) (node (lf 12148170915) (lf 136347495776328) (lf 12148170915) (lf 12148170915)) (node (lf 1826911) (lf 1130507971483648042) (lf 1826911) (lf 1826911)) (node (lf 3228009) (lf 972867686445547556) (lf 3228009) (lf 3228009))) (node (node (lf 86321998758028) (lf 8265096207105371308084) (lf 86321998758028) (lf 86321998758028)) (node (lf 11732417495893935505438) (lf 8855473106447699329120) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 57731273498697) (lf 5460866824533992112136) (lf 57731273498697) (lf 57731273498697)) (lf 7822230218754297856024))) (node (node (node (lf 83572548509828) (lf 810733698457960476) (lf 83572548509828) (lf 83572548509828)) (node (lf 126455515504802) (lf 131948912394294) (lf 126455515504802) (lf 126455515504802)) (node (lf 13691871426) (lf 1103503963892465676) (lf 13691871426) (lf 13691871426)) (node (lf 2007221) (lf 765688909446594572) (lf 2007221) (lf 2007221))) (node (node (lf 14161207443) (lf 1116978477548781596) (lf 14161207443) (lf 14161207443)) (node (lf 4228243495) (lf 123158187999296) (lf 4228243495) (lf 4228243495)) (node (lf 2023641) (lf 138000118136864) (lf 2023641) (lf 2023641)) (node (lf 3162391) (lf 1071957876451164182) (lf 3162391) (lf 3162391))) (node (node (lf 119307280507017) (lf 125355869110316) (lf 119307280507017) (lf 119307280507017)) (node (lf 9002839869819446395028) (lf 8486529206778466173004) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510280736) (lf 1130525564072607792) (lf 6510280736) (lf 6510280736)) (node (lf 981879282806915079) (lf 1071947978162110502) (lf 981879282806915079) (lf 981879282806915079))) (node (node (lf 12819095703) (lf 1026919678201331764) (lf 12819095703) (lf 12819095703)) (node (lf 35738289045536) (lf 131956697071716) (lf 35738289045536) (lf 35738289045536)) (node (lf 60480320978986) (lf 675614713043927048) (lf 60480320978986) (lf 60480320978986)) (lf 8043618169236979400728)))) (node (node (node (node (lf 286731) (lf 1116976278525247512) (lf 286731) (lf 286731)) (node (lf 3422871587) (lf 1008911876090232886) (lf 3422871587) (lf 3422871587)) (node (lf 14161633475) (lf 1103472077786349576) (lf 14161633475) (lf 14161633475)) (node (lf 16108085478) (lf 74773770272776) (lf 16108085478) (lf 16108085478))) (node (node (lf 918828891648401540) (lf 8264979100320919928860) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 58827831877675) (lf 112162668904506) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 1103489670777962516) (lf 7449731147) (lf 7449731147)) (node (lf 2056411) (lf 855765297221861396) (lf 2056411) (lf 2056411))) (node (node (lf 117110136283283) (lf 1116987273641377836) (lf 117110136283283) (lf 117110136283283)) (node (lf 11216124835161333678124) (lf 1008922871206674504) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12691900407449987481624) (lf 134702523777060) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3260711) (lf 972867685371379744) (lf 3260711) (lf 3260711))) (node (node (lf 85232590957989897477251082) (lf 837768491569725492) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526425) (lf 8855464092651374805076) (lf 12953526425) (lf 12953526425)) (node (lf 57181383442468) (lf 1103500668712976446) (lf 57181383442468) (lf 57181383442468)) (node (lf 1117012562409111563) (lf 999903583229689918) (lf 1117012562409111563) (lf 1117012562409111563)))) (node (node (node (lf 4630585349) (lf 9150566928849641881624) (lf 4630585349) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 112157300195382) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377247941) (lf 1103500665089097736) (lf 125908377247941) (lf 125908377247941)) (node (lf 17248952497) (lf 972852293282758664) (lf 17248952497) (lf 17248952497))) (node (node (lf 1433759) (lf 85769021095964) (lf 1433759) (lf 1433759)) (node (lf 26941055131685) (lf 12483117114) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 1130507970141470742) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 7969876226739257507860) (lf 3187075) (lf 3187075))) (node (node (lf 7822230220957885309060) (lf 94565114118188) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16174817457) (lf 1117015860944044104) (lf 16174817457) (lf 16174817457)) (node (lf 52232909840411) (lf 1130511269750145062) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 972885277557686304) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236565) (lf 1008905279020531764) (lf 18143888236565) (lf 18143888236565)) (node (lf 102816351084699) (lf 8855473103149164445786) (lf 102816351084699) (lf 102816351084699)) (node (lf 495453140528414758) (lf 134703731245130) (lf 495453140528414758) (lf 495453140528414758)) (node (lf 8855139800492854706200) (lf 1071975465952804952) (lf 8855139800492854706200) (lf 8855139800492854706200)))) (node (node (node (lf 13221798021) (lf 10201415704) (lf 13221798021) (lf 13221798021)) (node (lf 125906229502117) (lf 1035951066443415606) (lf 125906229502117) (lf 125906229502117)) (node (lf 50033081294923) (lf 1103472078054785036) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023635) (lf 8781316788803793485836) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 1008892085552283676) (lf 1543675923) (lf 1543675923)) (node (lf 1062946280693907620) (lf 112163071557696) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 117112149942421) (lf 134702523695130) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195149) (lf 828753600967917590) (lf 3195149) (lf 3195149))) (node (node (lf 18143619768329) (lf 981879283881033772) (lf 18143619768329) (lf 18143619768329)) (node (lf 837768498751226002) (lf 16643981384) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12913153249393756454942) (lf 1130525563669954602) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3285391) (lf 828759099599880230) (lf 3285391) (lf 3285391))) (node (node (lf 2214846487) (lf 8855392017465150701620) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405471) (lf 15033253984) (lf 106115691405471) (lf 106115691405471)) (node (lf 66528037642341) (lf 7969624018563054534664) (lf 66528037642341) (lf 66528037642341)) (lf 810731502924365848))) (node (node (node (lf 614411) (lf 8486313007608072929308) (lf 614411) (lf 614411)) (node (lf 12416589991) (lf 16107044918) (lf 12416589991) (lf 12416589991)) (node (lf 1679437) (lf 1130485979774369812) (lf 1679437) (lf 1679437)) (node (lf 7986798647) (lf 101164465848332) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 7084360466799689891884) (lf 1220629) (lf 1220629)) (node (lf 11879702695) (lf 125357211287616) (lf 11879702695) (lf 11879702695)) (node (lf 1728663) (lf 138001460477984) (lf 1728663) (lf 1728663)) (node (lf 3293463) (lf 972859989864153110) (lf 3293463) (lf 3293463))) (node (node (lf 119309428007061) (lf 1116987273641803820) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638307680279) (lf 8855473095452583051340) (lf 34638307680279) (lf 34638307680279)) (node (lf 140752589668568) (lf 134702926594110) (lf 140752589668568) (lf 140752589668568)) (node (lf 98963160465419) (lf 972878685991010346) (lf 98963160465419) (lf 98963160465419))) (node (node (lf 35736342732825) (lf 8855473082258443518004) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197744817) (lf 9150666050922397696102) (lf 141300197744817) (lf 141300197744817)) (node (lf 16175177933) (lf 828744803935240200) (lf 16175177933) (lf 16175177933)) (lf 7527136356769936703512)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486421091800106762264) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 112155286896694) (lf 12013838499) (lf 12013838499)) (node (lf 55530505150531) (lf 1103475376321282056) (lf 55530505150531) (lf 55530505150531)) (node (lf 16040902830) (lf 6272640657369000624136) (lf 16040902830) (lf 16040902830))) (node (node (lf 139271) (lf 864776895194464284) (lf 139271) (lf 139271)) (node (lf 90068884532267570048622602) (lf 116560715481146) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16174915729) (lf 1130525562193559572) (lf 16174915729) (lf 16174915729)) (node (lf 2105589) (lf 999880487445200916) (lf 2105589) (lf 2105589))) (node (node (lf 99516071190661) (lf 837764095804915756) (lf 99516071190661) (lf 99516071190661)) (node (lf 11879702701) (lf 1080980466318344264) (lf 11879702701) (lf 11879702701)) (node (lf 14564368537) (lf 1103500666968145956) (lf 14564368537) (lf 14564368537)) (node (lf 3195179) (lf 101166881308704) (lf 3195179) (lf 3195179))) (node (node (lf 120407194837147) (lf 9150422829054728552500) (lf 120407194837147) (lf 120407194837147)) (node (lf 1116998273120764056) (lf 8855473099850629562452) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 130307497435301) (lf 138001460822078) (lf 130307497435301) (lf 130307497435301)) (node (lf 15301640203) (lf 972888582535184458) (lf 15301640203) (lf 15301640203)))) (node (node (node (lf 2483200005) (lf 8855446045267516456984) (lf 2483200005) (lf 2483200005)) (node (lf 12148056227) (lf 1008922871206674486) (lf 12148056227) (lf 12148056227)) (node (lf 1026937276964839618) (lf 134699302060040) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 974899) (lf 666609712812425228) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 8412634117704157593628) (lf 2214731789) (lf 2214731789)) (node (lf 26391299309604) (lf 954868679756546112) (lf 26391299309604) (lf 26391299309604)) (node (lf 14698569923) (lf 1130522263792844822) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 828747003898052630) (lf 3252619) (lf 3252619))) (node (node (lf 10256632915856673923090) (lf 8265060173910305767468) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 1466419) (lf 1080989262411497544) (lf 1466419) (lf 1466419)) (node (lf 50033282596890) (lf 1130525563401519142) (lf 50033282596890) (lf 50033282596890)) (node (lf 3260747) (lf 130849266532384) (lf 3260747) (lf 3260747))) (node (node (lf 17594132414484) (lf 1080962874132201524) (lf 17594132414484) (lf 17594132414484)) (node (lf 1126002723126591642) (lf 14630600794) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15504007335) (lf 134704670769240) (lf 15504007335) (lf 15504007335)) (lf 774702703623634968))) (node (node (node (lf 1122313) (lf 6862963500321660567580) (lf 1122313) (lf 1122313)) (node (lf 10846928735012479320070) (lf 15033172022) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979639883) (lf 1130496974353940492) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056371) (lf 7969669056758351577100) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 8486529180390187106332) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 954868681233039424) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 1130511268944838682) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162383) (lf 7969759134248457289750) (lf 3162383) (lf 3162383))) (node (node (lf 48930482233365) (lf 8486511174787770613804) (lf 48930482233365) (lf 48930482233365)) (node (lf 3557179412) (lf 116561923440716) (lf 3557179412) (lf 3557179412)) (node (lf 15101321375) (lf 138001058758704) (lf 15101321375) (lf 15101321375)) (node (lf 3252619) (lf 909828290939273254) (lf 3252619) (lf 3252619))) (node (node (lf 4228112411) (lf 9150566944242804670516) (lf 4228112411) (lf 4228112411)) (node (lf 864796144299262110) (lf 1035953265735155812) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 13282196226605860044900) (lf 6493920521460625080328) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 918817891968008216))) (node (node (node (lf 80999653353768227677749252) (lf 837755296490635292) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879620745) (lf 8043645209526441345082) (lf 11879620745) (lf 11879620745)) (node (lf 42336164282380) (lf 1103472078591655956) (lf 42336164282380) (lf 42336164282380)) (node (lf 2023655) (lf 1071933684510949388) (lf 2023655) (lf 2023655))) (node (node (lf 46731190542357) (lf 8486313016404165951532) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 1080969471202246720) (lf 12819226795) (lf 12819226795)) (node (lf 1777753) (lf 134704670638112) (lf 1777753) (lf 1777753)) (node (lf 3277083) (lf 972862187813208090) (lf 3277083) (lf 3277083))) (node (node (lf 972878684850667668) (lf 136350985551916) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 65425170161687) (lf 9150666036628746534988) (lf 65425170161687) (lf 65425170161687)) (node (lf 6778806339) (lf 138002266783818) (lf 6778806339) (lf 6778806339)) (node (lf 105557411676171) (lf 7969849217236121141290) (lf 105557411676171) (lf 105557411676171))) (node (node (lf 35736342700049) (lf 12080463924) (lf 35736342700049) (lf 35736342700049)) (node (lf 140750441922744) (lf 16107044970) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906480301) (lf 675614717875765256) (lf 15906480301) (lf 15906480301)) (lf 8486367048604578218008)))) (node (node (node (node (lf 1335443) (lf 8265096191712208519192) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 125351037042742) (lf 15235080355) (lf 15235080355)) (node (lf 55530236715013) (lf 134702523547656) (lf 55530236715013) (lf 55530236715013)) (node (lf 62129789796400) (lf 7969786148149640167432) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 385031) (lf 8486367050803601473564) (lf 385031) (lf 385031)) (node (lf 102815948431523) (lf 1008908578226700346) (lf 102815948431523) (lf 102815948431523)) (node (lf 16107798672) (lf 1130488178931875862) (lf 16107798672) (lf 16107798672)) (node (lf 17249018097) (lf 738671709728833556) (lf 17249018097) (lf 17249018097))) (node (node (lf 117108525670533) (lf 8265006130714777223212) (lf 117108525670533) (lf 117108525670533)) (node (lf 132504104607919) (lf 1035947767908483144) (lf 132504104607919) (lf 132504104607919)) (node (lf 136904298930389) (lf 137999715991588) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178801) (lf 107764488110112) (lf 3178801) (lf 3178801))) (node (node (lf 120409073901723) (lf 8412580087702768582708) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576050203) (lf 9150666041026793046100) (lf 34638576050203) (lf 34638576050203)) (node (lf 9003074083391570215076) (lf 1103500669115629636) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 16643981323) (lf 130854232637544) (lf 16643981323) (lf 16643981323)))) (node (node (node (lf 10000343173) (lf 1026904285038542872) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436579) (lf 1117009263874179126) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026937276964839556) (lf 1103463281961631756) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 64877763379250) (lf 6493920523659648335884) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 3288604689) (lf 8855392004271011168284) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292621) (lf 1080969471201968192) (lf 97318390292621) (lf 97318390292621)) (node (lf 46734814781461) (lf 137998776467478) (lf 46734814781461) (lf 46734814781461)) (node (lf 3318163) (lf 101165136347158) (lf 3318163) (lf 3318163))) (node (node (lf 10268893331) (lf 8265096202707324796972) (lf 10268893331) (lf 10268893331)) (node (lf 3557187603) (lf 1080990361923141704) (lf 3557187603) (lf 3557187603)) (node (lf 1126021967331868874) (lf 1103478677137915946) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3211615) (lf 855785095276511268) (lf 3211615) (lf 3211615))) (node (node (lf 86322065875085) (lf 8486421107193269551156) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356244527) (lf 8486529217773582450784) (lf 35738356244527) (lf 35738356244527)) (node (lf 16577781927) (lf 138003608305758) (lf 16577781927) (lf 16577781927)) (lf 9150359763266782461976))) (node (node (node (lf 9740205143286557491204) (lf 8486276978811053899804) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 88859811120685952352403462) (lf 15301640246) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385855918090) (lf 1130507969470382092) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9224480056518695862450) (lf 855760899175350284) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013707411) (lf 125354795368476) (lf 12013707411) (lf 12013707411)) (node (lf 7449485359) (lf 119859653066816) (lf 7449485359) (lf 7449485359)) (node (lf 1777875) (lf 137999044902938) (lf 1777875) (lf 1777875)) (node (lf 3293455) (lf 8781442895090918227990) (lf 3293455) (lf 3293455))) (node (node (lf 84122774184073) (lf 123156845821996) (lf 84122774184073) (lf 84122774184073)) (node (lf 99517816152213) (lf 1008918473831350348) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690018337) (lf 1130514568956166192) (lf 53332690018337) (lf 53332690018337)) (node (lf 10200743943) (lf 1071957877524906022) (lf 10200743943) (lf 10200743943))) (node (node (lf 6375858207) (lf 1008905279691817012) (lf 6375858207) (lf 6375858207)) (node (lf 35738356162593) (lf 1080989262411546724) (lf 35738356162593) (lf 35738356162593)) (node (lf 61030076801067) (lf 7969660047360073564168) (lf 61030076801067) (lf 61030076801067)) (lf 83569997692952))) (node (node (node (lf 112710479126669) (lf 1026906483658768412) (lf 112710479126669) (lf 112710479126669)) (node (lf 101166882275492) (lf 954865381221662778) (lf 101166882275492) (lf 101166882275492)) (node (lf 13758980237) (lf 1103475377126588436) (lf 13758980237) (lf 13758980237)) (node (lf 8121139304) (lf 7453160227091591118868) (lf 8121139304) (lf 8121139304))) (node (node (lf 83417800140907063963435012) (lf 94562832269356) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040583343) (lf 131954281152576) (lf 16040583343) (lf 16040583343)) (node (lf 66526426865737) (lf 16442523680) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277089) (lf 7969786158045244817434) (lf 3277089) (lf 3277089))) (node (node (lf 1269787) (lf 981883680853508148) (lf 1269787) (lf 1269787)) (node (lf 531454995955236886) (lf 119860995244116) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 15369789635) (lf 138003608961118) (lf 15369789635) (lf 15369789635)) (node (lf 105560230330375) (lf 1071957878195994672) (lf 105560230330375) (lf 105560230330375))) (node (node (lf 87046200935750735069642768) (lf 864793387331960886) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033730115) (lf 1130480481410842632) (lf 5033730115) (lf 5033730115)) (node (lf 62129856929871) (lf 6493947543058389352456) (lf 62129856929871) (lf 62129856929871)) (lf 105563317338136))))) (node (node (node (node (node (lf 548869) (lf 1035911484024619032) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 1116994970222805046) (lf 2617548835) (lf 2617548835)) (node (lf 1663171) (lf 1130488177992351752) (lf 1663171) (lf 1663171)) (node (lf 13503521126143398363182) (lf 101164196823048) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 112711552966797) (lf 10469425180) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400875) (lf 1116994970222919738) (lf 1400875) (lf 1400875)) (node (lf 15906480269) (lf 138001058529300) (lf 15906480269) (lf 15906480269)) (node (lf 9445854497302812229816) (lf 7010456383720266088468) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 117108257235091) (lf 1035922479140749356) (lf 117108257235091) (lf 117108257235091)) (node (lf 62126769446957) (lf 1080976068271767624) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769369) (lf 1130496975964553252) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162407) (lf 972878684917268506) (lf 3162407) (lf 3162407))) (node (node (lf 50031738707987) (lf 1116991671687888948) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416622745) (lf 9150593983432754987092) (lf 12416622745) (lf 12416622745)) (node (lf 1876069) (lf 1103489673596534846) (lf 1876069) (lf 1876069)) (node (lf 13690830859) (lf 882809992917844030) (lf 13690830859) (lf 13690830859)))) (node (node (node (lf 872488965) (lf 9150539907251877609496) (lf 872488965) (lf 872488965)) (node (lf 29140078338083) (lf 589878) (lf 29140078338083) (lf 29140078338083)) (node (lf 117111747289283) (lf 1130511267736879112) (lf 117111747289283) (lf 117111747289283)) (node (lf 141303419363505) (lf 7969849198544423469064) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 81605370723245044590002182) (lf 1008892084880998428) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102266125508770) (lf 126456320278586) (lf 102266125508770) (lf 102266125508770)) (node (lf 1745107) (lf 1130500273559961622) (lf 1745107) (lf 1745107)) (node (lf 17248821441) (lf 101165002719252) (lf 17248821441) (lf 17248821441))) (node (node (lf 7822230220957885309074) (lf 954857684640268332) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132504104607917) (lf 1035951066443415624) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794139) (lf 138001058676774) (lf 1794139) (lf 1794139)) (node (lf 3162431) (lf 882809985133166624) (lf 3162431) (lf 3162431))) (node (node (lf 981886983818403986) (lf 918833285130944564) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 32438948806682) (lf 9150612001129799385178) (lf 32438948806682) (lf 32438948806682)) (node (lf 65427989127207) (lf 1130534361507938372) (lf 65427989127207) (lf 65427989127207)) (node (lf 7822122132363240767512) (lf 972885278631592004) (lf 7822122132363240767512) (lf 7822122132363240767512)))) (node (node (node (lf 13221601413) (lf 126454038577176) (lf 13221601413) (lf 13221601413)) (node (lf 15369412773) (lf 1117012562409111606) (lf 15369412773) (lf 15369412773)) (node (lf 57729259970569) (lf 1130488178260787212) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007219) (lf 7969660049559096819724) (lf 2007219) (lf 2007219))) (node (node (lf 1187977) (lf 119857237147676) (lf 1187977) (lf 1187977)) (node (lf 130304007577741) (lf 918839884214009920) (lf 130304007577741) (lf 130304007577741)) (node (lf 48384216432660) (lf 1130494776270176282) (lf 48384216432660) (lf 48384216432660)) (node (lf 3293449) (lf 6493992586751244533782) (lf 3293449) (lf 3293449))) (node (node (lf 18143619768341) (lf 116559775957036) (lf 18143619768341) (lf 18143619768341)) (node (lf 12148170899) (lf 868424) (lf 12148170899) (lf 12148170899)) (node (lf 53332690034767) (lf 1130514568553513002) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309929) (lf 1071946878650482724) (lf 3309929) (lf 3309929))) (node (node (lf 10537304204) (lf 8412670159695316156468) (lf 10537304204) (lf 10537304204)) (node (lf 11732417495893667069982) (lf 9150621011627589025888) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 66528037642343) (lf 6051162634893771505672) (lf 66528037642343) (lf 66528037642343)) (lf 8264952076524132401176))) (node (node (node (lf 106507) (lf 810733699665920028) (lf 106507) (lf 106507)) (node (lf 11879637157) (lf 136347495776310) (lf 11879637157) (lf 11879637157)) (node (lf 14631403723) (lf 1130525561656688652) (lf 14631403723) (lf 14631403723)) (node (lf 2023543) (lf 792710507210866700) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 9150666010240467468316) (lf 12013756563) (lf 12013756563)) (node (lf 7449468967) (lf 8486529200181396406336) (lf 7449468967) (lf 7449468967)) (node (lf 1777815) (lf 138000520839200) (lf 1777815) (lf 1777815)) (node (lf 3211543) (lf 7969849206241004863510) (lf 3211543) (lf 3211543))) (node (node (lf 119309428007063) (lf 8855473077860397006892) (lf 119309428007063) (lf 119309428007063)) (node (lf 1098977826827436180) (lf 1026932872340865100) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101321433) (lf 134701986414640) (lf 15101321433) (lf 15101321433)) (node (lf 94565113888779) (lf 828759099868315690) (lf 94565113888779) (lf 94565113888779))) (node (node (lf 14966579351) (lf 8855464075059188760628) (lf 14966579351) (lf 14966579351)) (node (lf 4362469408) (lf 136354743648356) (lf 4362469408) (lf 4362469408)) (node (lf 60480320782378) (lf 6051207670890045292552) (lf 60480320782378) (lf 60480320782378)) (lf 9150422813661565763608)))) (node (node (node (node (lf 286739) (lf 10201137176) (lf 286739) (lf 286739)) (node (lf 6644097059) (lf 1035933474257109046) (lf 6644097059) (lf 6644097059)) (node (lf 15235375299) (lf 1130493675550572552) (lf 15235375299) (lf 15235375299)) (node (lf 131957436235950) (lf 6272631650169745866760) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 918828892453732493) (lf 8412553052910864777244) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 58827831894059) (lf 8265096210403906191418) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449862223) (lf 1130514567077117972) (lf 7449862223) (lf 7449862223)) (node (lf 2056379) (lf 882786895388737556) (lf 2056379) (lf 2056379))) (node (node (lf 86321931657349) (lf 11543167020) (lf 86321931657349) (lf 86321931657349)) (node (lf 11216124826914795126800) (lf 1026937269984591944) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12691900407449987383320) (lf 138001058660388) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3309863) (lf 101166210138144) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897410068490) (lf 7822257255745224917044) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711688377) (lf 9150611997831264501844) (lf 16711688377) (lf 16711688377)) (node (lf 55531914428452) (lf 1130522266477199422) (lf 55531914428452) (lf 55531914428452)) (node (lf 1117015860944044043) (lf 104465953521726) (lf 1117015860944044043) (lf 1117015860944044043)))) (node (node (node (lf 1409392645) (lf 119856968712216) (lf 1409392645) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 1080976068271767606) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747289221) (lf 1130522262853320712) (lf 117111747289221) (lf 117111747289221)) (node (lf 1153054011731837104) (lf 1071931485487693832) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 11678236816) (lf 1080949679992668188) (lf 11678236816) (lf 11678236816)) (node (lf 26941055131661) (lf 9150666026733141884986) (lf 26941055131661) (lf 26941055131661)) (node (lf 1794259) (lf 1103489670912180246) (lf 1794259) (lf 1794259)) (node (lf 3195139) (lf 882786897804951572) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 1080958476085690412) (lf 1237015) (lf 1237015)) (node (lf 16174686353) (lf 15033172040) (lf 16174686353) (lf 16174686353)) (node (lf 50033349713947) (lf 1130514568285077542) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195205) (lf 107759119400992) (lf 3195205) (lf 3195205))) (node (node (lf 18143888236557) (lf 1026919677798449204) (lf 18143888236557) (lf 18143888236557)) (node (lf 1126004372998078634) (lf 126458467762266) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 531485236149411878) (lf 138002266128458) (lf 531485236149411878) (lf 531485236149411878)) (lf 9150287705672744402968))) (node (node (node (lf 73735) (lf 9150666008041444212760) (lf 73735) (lf 73735)) (node (lf 125905692565637) (lf 123152416636982) (lf 125905692565637) (lf 125905692565637)) (node (lf 50032947060803) (lf 1130493675819008012) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023603) (lf 6051207673089068548108) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 8855446047466539712540) (lf 1812111379) (lf 1812111379)) (node (lf 1062946280693907596) (lf 8043735284817523802176) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307415701) (lf 138001058578458) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244301) (lf 8781397859094644441110) (lf 3244301) (lf 3244301))) (node (node (lf 48930482233367) (lf 9150566939844758159404) (lf 48930482233367) (lf 48930482233367)) (node (lf 1482805) (lf 8486457149184428113996) (lf 1482805) (lf 1482805)) (node (lf 1576312102422429726) (lf 138000118644778) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3309935) (lf 7969786164642314584102) (lf 3309935) (lf 3309935))) (node (node (lf 4228128799) (lf 9150539922645040398388) (lf 4228128799) (lf 4228128799)) (node (lf 864796144299262110) (lf 9150666047623862812768) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 62129454227529) (lf 5534689829625983565832) (lf 62129454227529) (lf 62129454227529)) (lf 9150395792063801491480))) (node (node (node (lf 1155085) (lf 810733701947621404) (lf 1155085) (lf 1155085)) (node (lf 11879637129) (lf 16643981366) (lf 11879637129) (lf 11879637129)) (node (lf 42336231399437) (lf 1130488178797658132) (lf 42336231399437) (lf 42336231399437)) (node (lf 1684412239321022518) (lf 7231979437793722482700) (lf 1684412239321022518) (lf 1684412239321022518))) (node (node (lf 29139004465171) (lf 810742495758942252) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819243183) (lf 1035933474525855808) (lf 12819243183) (lf 12819243183)) (node (lf 2023647) (lf 134703328296992) (lf 2023647) (lf 2023647)) (node (lf 3162395) (lf 1071939182069088278) (lf 3162395) (lf 3162395))) (node (node (lf 119309428007049) (lf 11543593004) (lf 119309428007049) (lf 119309428007049)) (node (lf 30239992635415) (lf 126457528238156) (lf 30239992635415) (lf 30239992635415)) (node (lf 1859683) (lf 138001461477438) (lf 1859683) (lf 1859683)) (node (lf 1116991671687872523) (lf 101166479114282) (lf 1116991671687872523) (lf 1116991671687872523))) (node (node (lf 53328528777241) (lf 126455917625396) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197695665) (lf 131956831289446) (lf 141300197695665) (lf 141300197695665)) (node (lf 16175177901) (lf 7010438362724686807048) (lf 16175177901) (lf 16175177901)) (lf 7822284261949826400280)))) (node (node (node (node (lf 1204357) (lf 918817893981454360) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 116553870278710) (lf 15235063971) (lf 15235063971)) (node (lf 46734412161093) (lf 1130496974085505032) (lf 46734412161093) (lf 46734412161093)) (node (lf 1974385) (lf 828753600028393480) (lf 1974385) (lf 1974385))) (node (node (lf 385041) (lf 7822284264148849655836) (lf 385041) (lf 385041)) (node (lf 90068884532267569981440010) (lf 981886980462428218) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16175079569) (lf 134700107366420) (lf 16175079569) (lf 16175079569)) (node (lf 2105581) (lf 81370840039444) (lf 2105581) (lf 2105581))) (node (node (lf 117108257235077) (lf 9150422824656682041388) (lf 117108257235077) (lf 117108257235077)) (node (lf 132503030849709) (lf 1117009263874179144) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711950553) (lf 1103503965503078436) (lf 16711950553) (lf 16711950553)) (node (lf 3244331) (lf 972874282441244704) (lf 3244331) (lf 3244331))) (node (node (lf 102814874558611) (lf 102266661453876) (lf 102814874558611) (lf 102814874558611)) (node (lf 1531963) (lf 126458065109076) (lf 1531963) (lf 1531963)) (node (lf 1099008066820260036) (lf 1130534361105285182) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 131948912394247) (lf 111063023288394) (lf 131948912394247) (lf 131948912394247)))) (node (node (node (lf 4630683653) (lf 9150593950447406153752) (lf 4630683653) (lf 4630683653)) (node (lf 15369281699) (lf 1035944469373550646) (lf 15369281699) (lf 15369281699)) (node (lf 954875284410613892) (lf 137997836943368) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 811091) (lf 6051198665889813790732) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 9150503880653881835548) (lf 3288473613) (lf 3288473613)) (node (lf 26391299309580) (lf 1008911876090298432) (lf 26391299309580) (lf 26391299309580)) (node (lf 14698569875) (lf 1103503964563554326) (lf 14698569875) (lf 14698569875)) (node (lf 3260675) (lf 7969687076654419230742) (lf 3260675) (lf 3260675))) (node (node (lf 10256632912558071889926) (lf 918828889097732140) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3691421747) (lf 1117018059967332424) (lf 3691421747) (lf 3691421747)) (node (lf 122610245066907) (lf 134701315325990) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227993) (lf 828753601907441700) (lf 3227993) (lf 3227993))) (node (node (lf 17594132414476) (lf 1116991671688036404) (lf 17594132414476) (lf 17594132414476)) (node (lf 9224227823600260169882) (lf 9150666044325327929434) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577847527) (lf 1103512765085892696) (lf 16577847527) (lf 16577847527)) (lf 8264916047727113371672))) (node (node (node (lf 9739988966106397196292) (lf 774704902646890524) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 1035953265466703926) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979607107) (lf 1103478675124649996) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859795) (lf 828747003226963980) (lf 1859795) (lf 1859795))) (node (node (lf 5570224147) (lf 1026906484061798428) (lf 5570224147) (lf 5570224147)) (node (lf 3288719403) (lf 9150539929242110165056) (lf 3288719403) (lf 3288719403)) (node (lf 1098995421161226388) (lf 1130514567479771162) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3211535) (lf 828759098526138390) (lf 3211535) (lf 3211535))) (node (node (lf 48929945329673) (lf 1008900881645305900) (lf 48929945329673) (lf 48929945329673)) (node (lf 29140413874196) (lf 9150566957436944203852) (lf 29140413874196) (lf 29140413874196)) (node (lf 14967070879) (lf 1130507971886301232) (lf 14967070879) (lf 14967070879)) (node (lf 3187075) (lf 972878685722574886) (lf 3187075) (lf 3187075))) (node (node (lf 6375596059) (lf 119858847760436) (lf 6375596059) (lf 6375596059)) (node (lf 105565935485086) (lf 8855473108646722584676) (lf 105565935485086) (lf 105565935485086)) (node (lf 13282160193960349040712) (lf 828743704423596040) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 954846689523843096))) (node (node (node (lf 81000833945388945089052676) (lf 85766739247132) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416491657) (lf 8412580091001303466042) (lf 12416491657) (lf 12416491657)) (node (lf 5167939596) (lf 1130493676355878932) (lf 5167939596) (lf 5167939596)) (node (lf 2039929) (lf 675621310113693716) (lf 2039929) (lf 2039929))) (node (node (lf 46732801155093) (lf 810742498040643628) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 1116998268758081600) (lf 16040452267) (lf 16040452267)) (node (lf 53332287332425) (lf 138003205521440) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178785) (lf 828753601236353050) (lf 3178785) (lf 3178785))) (node (node (lf 7969822186296669536392) (lf 98960878780468) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 279253416822489110) (lf 131955086458956) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 7181492323) (lf 134704671424600) (lf 7181492323) (lf 7181492323)) (node (lf 442379) (lf 8781505956480817807402) (lf 442379) (lf 442379))) (node (node (lf 53330676293657) (lf 9150666023434607001652) (lf 53330676293657) (lf 53330676293657)) (node (lf 140750441922736) (lf 16643981418) (lf 140750441922736) (lf 140750441922736)) (node (lf 1080994217999302828) (lf 8781325793804024987656) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 864774698452910104)))) (node (node (node (node (lf 1597587) (lf 8412670144302153367576) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 126450682888246) (lf 12013887651) (lf 12013887651)) (node (lf 55531042086981) (lf 138001058430984) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584202800) (lf 855785093397463048) (lf 7584202800) (lf 7584202800))) (node (node (lf 647175) (lf 864776897476165660) (lf 647175) (lf 647175)) (node (lf 102816082649251) (lf 123157785346106) (lf 102816082649251) (lf 102816082649251)) (node (lf 16107962512) (lf 137998775877654) (lf 16107962512) (lf 16107962512)) (node (lf 17249018081) (lf 828753600833699860) (lf 17249018081) (lf 17249018081))) (node (node (lf 117110136348821) (lf 8412580083304722071596) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953460909) (lf 1080983764853276744) (lf 12953460909) (lf 12953460909)) (node (lf 123709622493337) (lf 1130534359360454692) (lf 123709622493337) (lf 123709622493337)) (node (lf 3211569) (lf 111063023042592) (lf 3211569) (lf 3211569))) (node (node (lf 120409073868947) (lf 864790091615698996) (lf 120409073868947) (lf 120409073868947)) (node (lf 32439015923739) (lf 131955623329876) (lf 32439015923739) (lf 32439015923739)) (node (lf 1099008066820014244) (lf 1103503967650562116) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 6641530511643681980440) (lf 7969876249829001691198) (lf 6641530511643681980440) (lf 6641530511643681980440)))) (node (node (node (lf 11074084997) (lf 8855464059666025971736) (lf 11074084997) (lf 11074084997)) (node (lf 12148121765) (lf 14227767350) (lf 12148121765) (lf 12148121765)) (node (lf 1892547) (lf 1130484879725854732) (lf 1892547) (lf 1892547)) (node (lf 2023669) (lf 828743704692031500) (lf 2023669) (lf 2023669))) (node (node (lf 9731940489) (lf 9150539909450900865052) (lf 9731940489) (lf 9731940489)) (node (lf 95119232770189) (lf 1116998268757803072) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972254741) (lf 1130534358420930582) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178761) (lf 882787994900365334) (lf 3178761) (lf 3178761))) (node (node (lf 10671562903) (lf 8486457131592242069548) (lf 10671562903) (lf 10671562903)) (node (lf 3959873587) (lf 1117019159478976584) (lf 3959873587) (lf 3959873587)) (node (lf 1126021967331868826) (lf 1130500274902138922) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3277151) (lf 972878685588357156) (lf 3277151) (lf 3277151))) (node (node (lf 86321998758028) (lf 918833287144243252) (lf 86321998758028) (lf 86321998758028)) (node (lf 35738356211759) (lf 8855464099248444571744) (lf 35738356211759) (lf 35738356211759)) (node (lf 1108016365720846502) (lf 1130534363252768862) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 94568200896536))) (node (node (node (lf 9740205143287027277830) (lf 774704904928591900) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11745419427) (lf 126450951569462) (lf 11745419427) (lf 11745419427)) (node (lf 99740291233317385788735498) (lf 1103489670241091596) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040053) (lf 972854491231813644) (lf 2040053) (lf 2040053))) (node (node (lf 14161191059) (lf 1035913683316555804) (lf 14161191059) (lf 14161191059)) (node (lf 3154468903) (lf 8412724209487914467392) (lf 3154468903) (lf 3154468903)) (node (lf 1827033) (lf 1130534358689366042) (lf 1827033) (lf 1827033)) (node (lf 3178773) (lf 855785094336987158) (lf 3178773) (lf 3178773))) (node (node (lf 101715094462613) (lf 8486529189186280128556) (lf 101715094462613) (lf 101715094462613)) (node (lf 101716973625493) (lf 8855446073854818779212) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510329944) (lf 1103500667773452336) (lf 6510329944) (lf 6510329944)) (node (lf 864776894657298439) (lf 7231979452087373643814) (lf 864776894657298439) (lf 864776894657298439))) (node (node (lf 10671579287) (lf 9150593965840568942644) (lf 10671579287) (lf 10671579287)) (node (lf 35738289045536) (lf 1117018059967381604) (lf 35738289045536) (lf 35738289045536)) (node (lf 61030076604459) (lf 8191020976244990836744) (lf 61030076604459) (lf 61030076604459)) (lf 1116976278525100056))) (node (node (node (lf 112711552868493) (lf 1035913683047727132) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768164659336) (lf 1008908577555415098) (lf 96768164659336) (lf 96768164659336)) (node (lf 130305886871749) (lf 1130496974890811412) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121139288) (lf 7969669061156398088212) (lf 8121139288) (lf 8121139288))) (node (node (lf 83418980732527781374738436) (lf 918828887084285996) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8781505959783715651750) (lf 136352327729216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972287513) (lf 16845176864) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293473) (lf 792718203792261146) (lf 3293473) (lf 3293473))) (node (node (lf 32437539397651) (lf 1008905279020384308) (lf 32437539397651) (lf 32437539397651)) (node (lf 531458844581478422) (lf 8412724220483030745172) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 15369789603) (lf 16443179112) (lf 15369789603) (lf 15369789603)) (node (lf 1080969471201902599) (lf 882802290967740464) (lf 1080969471201902599) (lf 1080969471201902599))) (node (node (lf 87046201075363972919820304) (lf 102259413696566) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1614019) (lf 1103463281693196296) (lf 1614019) (lf 1614019)) (node (lf 62129856929839) (lf 7453178234893030866952) (lf 62129856929839) (lf 62129856929839)) (lf 918817891968155672))))))
set_option maxRecDepth 524288 in
private def p39451 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7a40e4809519ce329c6b2848f129a426460d507580a241d284cc2711aa92536028802b0172053442cc057014e216435f409582fe0be435c909704120b8c03581e103ca07a40e48693059a1a3c34682ad012a0f441ed830b0e3a3fec35687130526177c6588051208902563468095017a253482e8cf2a12f07840f281e9039234fc6648ca51a9a339416e806900a2123c05e80a70daa1ab438e82dd0d1e0f441ed831320a718646a746f58e9a1bd24a6c2e300d61a3424685df129a0a4c38a86b10dae029c05e8cc30a5a33ea822c2e300d635746898cf31b560ab405e848f20791ae6347909682ff1a4c34786b902fe411417c9053059a425e10c82a8a1230824035848508fa369c6d8803907fa005283bc68f20ed41168229090a12b0bd41ec50939fea0c2a848d0911ad6414e347905307a142460bf8d3b0d720aac349868f06020b3417a82a9003a41b466f80692122423c05e8d00a1230bd48179033015e07a46df508f85b2014c3479041a11640f20bfc17f0392410435c82bf1aa201ac1628d6b05ae07a46df903303ca32fc0288d01017a029c36a86ad0e3a0aac185868f21170f6c1e8417f8d1e05fc833c2f907b105fe82086b9058a35ac8458c3b01760afc6a88d3b0416014c83381ab20f2337c022902f01160b5c03582ab0d1e0f441ed830b0e3a1ab4242847d0d561c4c6d38db1052200b41fe817f0029417e82f8706a11b074c09850679a02419c8458c3aa0cf410435c82bf1aa2416c17c8d3b04160b146b582d70d1e0f441ed9066a11709dc6c250878eae1c1a820cc6b0d72421468080b500ce1a4c8438d5105a2422c0f481e503c236fc65f8cdf20820534846504180a240cc8209071014e0b7c1338d3aa1171ae484282ef0d1e422a846c2751875422e82983d4a1131d64378508798d61ae48428d01016a4104177806705561a3c34682bb0552347c00e8021006241b466f81af00ea1b2c35686ef210e0f540f481e508d636fc65f8db101aa14b40c550878d72414c842c6930d1e0b3c16982f52101420e169908184260aa283fc0a70de241f63ac86d68d731ae46c2507b8dee07f2838c0d500a241c283cc68f0d1a069235cc68f0d7235ac83bc3e907a141ae35686bf00ad1ae68248d510d720ab468f906b1a0209dc61d804f017a410416b806b20b607a40f281e11b7e32fc66f9033029a41d606a9073814e41c636c906f8d6a1ba4099506d83c2409a835c6b92092354434780ab015a0b5417c82ef1a7635ac10582ad055e347c6358045011206ac1e883db1a02419c13b8c3aa0cf419c0a28153029a326c65f906981b2050a833c0bd2082014c0fd86f70df61ab435a87070d86095c02b85a1005a3f4c6d3506584aa418e375874d0e19418609880570dca417e3ab86bea0b31be439ac7590dc11ae634787350d720f4239ac68d208a02a40f481e503c236fc65f8cdf01aa1cd4818476588da116235cc68f07b20f6c8248d510d1a1a3c35c8913129a0a3c3b2904500d602ac82c46b9a0921ae46a8505387d2361235cd04d07b6414c822806b20b602ac16a82f905de34ec6b580530d71417623e8466a0b71a3c1ec505985de35ac35cc6b91a01415e376820b04aa415635e870ea0a71a340f481e11b7e337c2969030a0a31c3c827c0a70d7a1b72826c68f07a1412e347868d207d4126347904785ea0a92822cd0120830724347868d03960734820504384160952820ccbf19be40fe07081a8a07b0c2c81dc0a720731c7442cc7570da91ae6347868d017a0c2c38e87230d5a1ae436a86fd014e40cc6df85590ab607fc0d59037034a337a39accdf1a0240dc81980690d1a14b442c818b0386070437a8043011a1ae4236873508b20ff42428da6a06f06ac0d681af193631ac81ac043011140ce346848b20633fec6d8502f8d1e40b6054902b81560f62814c2471ff1409e347868d03510f4e32886490b7d0f461e980ad07a140962e9867a843b198c28986868437086c10e865ca0470cac1fc456183de1582810c6690b9619ea80fc65f0d3a1a12341c65f0d3a1a0a80ec2170045405e32f84a70a26405a80dc4a30a650e2e088838aa03307dc1f15017823e134a1c5c65f06860e2c1b150158cc6129c28a811309a5404e0f983e2a0230e1c331834302320d8a807c65f0d050cc634783b107660d24151431d86620c740574585803a007c2c2500d84420bdc151407d80fa070a805c6510c861a6a804c2f30545401e33084d0a00b085410983b4a0070ec41da821320030bd41514fff89e213ac0754ffd880e118a7fdc40708d53fe6332838106c11a2e34f868a9fef0c3c7fac7071fe71d5c38e43b58d1e0ed2393c7570e4d3fc63a686ea9fdf0d0c1b04217842a085c32e4fed8cea11027f5c6730d053fa6325865709e53f9e350868a9fcb19c43444fe381b204927f0c65f0d153f7e3478aac8ad315a434d4fdd893e02a42ac4fdb985614b46194fd98cca091c2cf4fd78d4e1a6a7eac4f30cea3f4a7e7c4011f9d3f4e1ff84409fa3031c0324fcf88f2118a7e6c2511f9708f40114fc98cd6141c33f4fc78c8a1a6a298c4510a613f1617b82a49f8717d434d4fc188a214d27dfc5bb1f613ef607481a29f7719ac33f4fb9895612b40114fb78cfe18d41a94fb58bfa17fc0534621860e18827d9c33f07760e827d8c21905e609927d7c3070569) (ReplayFast.packedGroup 6 0x410c1b783d10f2f0e041a989f48d5b437c855839f00a605fc246806d01260b745d690490f2e33940e680a70db21ad438586ad182e09dc6a78d070b4a081c12b46ad80a6073405386d90d6a1c2c36a86ad0d7e053402b80051a9e169412b50c5814e1b6435a86e902751e5e8248796975b437c855839f00a605fc246806d01260b7434982ab175a0b3413b8d4f182e186405d903b039a33925d6d0850556437c1cf817f091a01b404980090d261a44347868d0ca2192417a82a9003a41b4872908f017a330c31785bf19fe18642d28bad218a2fa4228808716d943960e681d31985437e1cf817f091a01b4184809300121a3c86f8ca505ea0a9415482ab003a327c83680bd193a072c84750df8bbe437a871c71521c31c7c18750df8d261a4432886490c5e16fc65e90958c3216945f44c4f855a313a66ec02900ad0e7e0048ce302fe0024049830919460144246806d05ba1a3c05e81cd014e1b54356871d1a72186466e4309a12a00241cf830921bb428c69750d78eb21b3281dd03b061d428e3468ffa861305fc184839f0d1a16947fd8dae99bb422c189439f83ca412c184800902fe0e7c66385a519b90e7e0bf90a300120e7c86b50db817a338a86bc5df21ae13c469a439f82fe428c2ef83090b5616a486d852f0c7a0e7c7ef50db8d1a2ed286cc4f118cd435e346852d1769428e0f2904b213e0c240bf809305ba0024347868d1a4233240298ffb09e21e5c6a38d4d091a075c29680a70daa1ab438e83d107b60c4c2fd8bb4a083030c358c04501110c260f2904b02fe024c16e80090d1a3fec2788309212a34846a68cc91a8e123c036879700a613c46a6868f03ae1ac48204797817a3392358c1e509e2353429681d700da014c82582ab0d62029c05880bb016e305c62a878ba186431a358c2ab00da014c36b86d90d621ad437887330e16095c0078013205e062c22c81ab08da01cc0478c5486130794278904b02fe024c16e800906121e2c2ef909b198e1e5c69a509b80d6014c10583fb05261c245d5c7590e291e5e0bf800901260794184878b0bbe1a3432886490a5a16fc5d5478b80d60794278868d1ff6412c66b8d2f1b56075c24790d7211d182601d8064861301ac278868d1ff6412c16e82ab055a0abc3cb86190612182466b8d2f1b56075c02983fb091e41423a5d0a30e151826346848d0bbe426c304805321b61e2a304c48d0bbe182435a870b07f634e2304c74b0c11426e0358c671a3234d40228053018602341fd846d090a1c246d086b107fa426a3cbc4f120960b7486c848d0bbe18143a586b50e161e5c69a8bb180a60fea3cbc6930d2218bc346879717620fec86dc52d198d4366035868d1ff60b74697805307f61c2c35a86d90d1a3fec8258cd705ba13c46d5848f03ae029c86bc0bd19e5435634790c117d1434e0e581af21a3029c03b90cf8daa1d5c36550cd81861214865c0470119432605b82b3061d431e01d808890bb2174436822b11a94316347868d175a2a940c188e0a18742f4032815d038142f601d803d038942ee36c80a6a12b079484a50b983ca416a84bc20505510fee1058256812700240bf8d23212e42ec04980b107f6079484a8d3f217a00ec10581e52096332c17390b90e121ac486184f11ac942e617380532171430e82287150e6641746ae85df0a5a0a4c22e82ab08da023282ec68d20b90fee85d83fb217b306c05c8ce687f700240bf909707f6425485d80b11aaa00ec6918d3f0d261944324864104ee16fc6b48d0b0b320b342d290bd011943061468aa4a17b121423e8d5b1aba16242ef8bd487f7329c85d80b10126425c0bf80091a460b9c3288649015a07846658ce701aa02e460d90ab04ee16fc6b485a50076014c349868f1a16081c12b87090d621abc220802107f60aa400a82cd007202342428d5aa17705fc82280091a460b9c029868f217602b40e481e1199601a405386d90d6a1c2c6b485a504ae081410582a91a7d42ee0048d2302fe430485e90baa12b1a3c84a50c18d1e01a40358ccb1a7e409c17a90bf803a0aa285dd04505ce014c34780a70db21ad438583d905ea34fc10590b8a1530bd4154509782fe41140048d2305ce014c8428c592092019c69f9097217642a405390bd99ce072c0e68ccb2096329a85dc20b05ce014c36c86b50e1642e612b90b78b4a35a284bd09718b142a603381c9014e425e05a8ce6a08b1a34246809f9ff63572004c68f05f2002404ac1c907b100260bf9097012a1a4434790a905c601ac842904905f21a3c134827107a20f641ed81e903ca027c82280091896310c627894d17f941166738d0b18362534653400980d60abc05b8008813f1a3404f848d1ff6411284bc095210a412417c817f0d1e425c1ec50b58dd204c2859cffb19ad42c602b800302610c4618880a6a15f01d418590ad8d9a1c7e3ac871e812b025413490ab8d221a3c854c3f907a1429685280a6a14f1d5437450a58dd2428e3aa86d886231b7418886bd8d7a1c92004c2dd0d1a0c2c81e871d001201443568ca50e263fec14990a18bbe32c284fc06900d6332204ac2f90d1e02541ec509d9a1e0ab46a1509b8e66116a84cc7570dc9025617c86b902fe07240f481e503c2425c03582e3012a342c6508cc519c2346405e848f20ea05346878271181d02560bf82f90d72425c171806b03ca)) (q (ReplayFast.packedGroup 6 0x84c167514581b243da8a1c68f057a0a92867d0cf014d450636b80a6a27f02e4671513d819e0334663904b194544ee69f839d1aad44e634782bb054d449e0a49126a26f437c0fd4cb5a1c232d289ac04f016601d402c9133a1ba1b3a898c0d502612e965d2845116c944be0358290a2334464053512d8d1e448a895c6dd014e122c8518cf2a253013c05c81cd03f604c485386faa24f054c64f46b181820b14358512384320bcc154471b8e360054890c7410d75447e00b803b038e069a88cc74d0db543868708c9f02b23012870c151029e302a65accb519ee0534617509b8d22057c1fa4ff38c521842577c6dd014d2586668904b19591ae619c835485131a34347828912c22bbc7f9904b2232355c656805119da02f40e690e1015a078c6c8909b1a8a0aa435c80211a5211ac16c8d8b00da122c81d86170c22447688e8d96a1370b5c88f8d970c2a168484d85bb1a51447e247911ea1c3412c88c8cad19da07340288d570d1a1a3c0d481a5003a007c06d81c722464384890512588d6362a88fc2d700d602f488f5121818602ba870cd571a8a0b5c03580bd0d1a11ac6c5912105f634a484d820b0b420a4c30687150c2e4382890cd571a8a0b5c03580bd2242365a891d04b195a073405e80510d1a1a3c1cc82a9010e0b5417b84671b2e362c0369121891a447e81d911d8c32365288dc2a91a894466348911507ee2bd27f9caef19a23fcc88ac3db12d63f7a7f9c28915de33444b7896119960b6c348869315ea0fcc88c8cc9213e44541668cc704ee082c603829301761c4e3898ff306154466348896115de334457a83f307020a1c7ef89f5222f0ce41d34af58d1e2bd288ac69312de0b341348ccea173014c347904304aa425c6644af592d629e2577c68f07a22584144809319962bbc1ed8cc705b2014c884868d20b607240f48cc319b602f47fd8cd700da122c81e4aef812a442434986b9217209a4166496185122584049828912c21a3c1e883e9199d25867ef8961223225ae53483bb15f1258688b83011b2a0f84328864104e61a4c2cc896104da19244908ae906460c5457a85c1222a2bba4b0c31f071e0cb44b589610b9a25b288bd11722330c7c4b7511795f23f7c6b783bb14d1445630885be85130a247ef51139ade09a41368d11055a355a888d0a31b15441e6c5848d1b2d0e6634783989a3b084c1534bf583c20f621ccc2a7054a0074056902685130a241cc83a7067e29a23cbc447005a016a370c27307ed0e661cc83b90c82195432886910d2629a41dd8af90dc23fe44fa8797071e2fdc1fb832d17ea16645f0822b0b9a34723cbc69107e91b8634883f5044a1e5a1a0c5c30cf90a261d183a506820cfc19c82890dc2441c0498c07199e09e413b8ccb055a3312883c2ab19a2308c8258cad220e31748868c8b19da051c8258cad19da07348868c8b00a204c437286eb0eae1d3436f870d2222410c01a8d2904d63442883c2b1055e344413a8d568dc3441c6688ced209632b405c814d0dc1412e0ef904a8dc3443c02782ab00ae1afc36087570eb21c1c37090431a52444462e82b1055e34441338d56a2231a34347910d191603f40d581a5034e02a400b8088a21b1a34347910ca21f1a34347802700523174645910d81b606f40d35107809e01ac34791090126441c1ea81c903ca07a464e8cdb198602e40a681310dd61d3436d80a72217122c8518cd6a20f333c1c089828127442434781e1220e024c1ea510985fa0bbc184409383c21a3c049831907b1024e0f0809305fa416a883c1e10d1e0c0418482fd07b1441637087590d81440e19c83a2a20333242ef8cd69fb73f6c6034095812a42e287fc2d705b2348285cc301215502568248301012a0c2417e90b920b607240f081e90c2a184484f86170b761a346518d2119c634d402882d7017a3fec81d848b1a5d43f624586aca1f702fc86350f981b641b287ac0a920692eb65d690f5187e06b462350f5836606bc6374bad98e6330c0d88c4a812b2eb404a4609817a312a04ad0f9012a43cc17e904920b643d405480b7017a18246254c7798ee051c65050f9812a43cc824839f21eb0bf416c805320b607a4308861703c2427c87a903b21e2122c6a650f783ca050a87ac2fd05b2014c30a86110b42185c7fb83fa812b43cc17e868f012943ce1808308a0fb029c83e8714a1cb1d5c3894c4fa1ca313c62a50f18d1a43be7fd8d46a1db009c03b50eb8eaa1c2a874c1490261439615982af1a0d437e37d90dd8eaa1b0a66ec05319b943560a681faa18b1a3424686ac92d30144862436f8196035486f4309861200241b790dc861342ac1b7830902fe024c00486930d2219443248bad12d209dc31785bf214632c46158daf0c321694422814d19e5425619c835292d30dbc049800902fe1a4c34886510c9218bc2df90e51a26347484a86190b4a0b3468390d512d1439613f8bad21c94256347868d212943963468ffb1b5e439430c8973210a439e05f8608a1cb0aac15690491a8d437e8368cc6a12b0bd4847c2a90d6b008423546ad9ff634ba1cfc0bd0176302a1b7c093001205fc1cf86ad0bbe0dbc05e86b486df05fc35685df21be42ac1cf848d00da024c004836f039a1ad25d6c68f071a0f4235ac6930d221944324862f0b7e425467f436f80a60b74347908f014e0ab436c86b50e16) (q (ReplayFast.packedGroup 6 0x1b943ab86bf017202b4852917100ae0b9c002802b216a096612c85a10c2943be0d78074a16b354489c8d1ea14b05340e480b920c30b7c8b8428b8516026c0e186cd809e05340e486cd22621b943ab86bf0dd61d34386814d01720724056804f22e2015c16c82df05ce0014015914b04b2450c2d086151aa11b360a680b901360724056917105b20b7c665914319910a2e04d81c30356053405c81c9009e331c03480d522621bac374874d0eaa1b6c379818903160a2c82e8d2e851701a40e4852d1a6a07a46949115077a1154053409b839202b4346868f03c2078c04d915d0d9a0a2c89f8d291a6a338c8c291871a420e6415482ab003a00840d3846b035634bc036906107ba348c8af91430e9a31443688074a0c305348c2913f03f644a437e913d0e9a31ec368910d00ea3142145c0ad225a4564830918105154186346806b00da43ba145d12d0d9a45740f081c9009e0a2c6a28ce50172053485280a70db241843aa80032169429689680ad05d21dd46a85061a2ba44b4672814d017241aa145d15d03c2412c0e4804f0d1a1a3c8b4828b224e05346758ced231631cc170802701b6029c0d386d503561d5c3658075055e45f2145d1690d9a45740f081c9009e0a2c001910f02620b84852428ba2d21b348ae81c9009e1a34347828b034e032c830516980aa02e41cf80b322d6339a145c055051645a40f0828b231e07248c8c04f10b1463e17082d71aad0a2e0f081c9015a013c145916b20d6029c8c6c2e105c61dd46cb506b809e41aa8c5cc4b221a31ca8b5c17d051202b405c8c4b20ba45ac679428b835605f414481c9009e02cc8c5828b10b1462e05986cd22ba072402780750d9e1d543748138a2b344b4366915d03c607840e4804f1b2233ec6a680b900d60b848c580a70daa1b643ab87550dee1ba48ac83dd1afa09b46b2518b83c61a346c246cda2ba026c0f181e103921a343668d351b2233ec8968d4d1afa01ac17082691a3225346c2cd8523133fec6d54d85815a12343ba8dbe8d9b457404d81e1039202b4027868d0d1e361489f8d2919c6053487e9185230e34841cc82a90556007401081a708d606ac697806d23121d64366807518a2450c69183dd05b640f28c4c6d70df2029c1df81faa30f026c8c290fd22ba338c0a681e11a5244fc0e4804f00d60b8442c5185804e00a4628910d18f5460e027802d088e016287ec68d21f936160568d852303123c3ba9032a2ff0ba46a8517d84da339a8b5c5df22d545ee34886930b7618ba8bbc3dd062536163468d8522ee45e41348ffb1ae945e63468ffb1a2545de0f08d85222244b4878806b1b0a45740e4868d05c225348b24d85a25a45740be828903c207240368d850bbe351467282e91a8609a48b6c94d1a0d36168b691770b76347c1348d84a2ef02b413286150422347a8b6c06d225a45740f081c9015a1dd46cb8d011aa20b844a6515d813605f4144904b194644b465290a31962177c65f912b815a1dd62dd86148137078c0f0904b039202b4027809b2256327c6568cb901720b948ab877522ba029c36c87550e16425e056868f2086095484b8ca48eeb412c0f0912b195a0b9464f80b9013605f4144804f0d220fdc65383dd0eea4582895c05522da44ac8b4c0b9073e339a895c09b03c6412c0e4804f22d20b948b89127029a31cc67d910d1896019c8ba870f0e8244aa8bac0ad0d1e410c12a9173a12e33928b8c04f21621d043878255001e0014830516d8136078c0e480ad009e1a3c8b482e522e245b467d814d21621d04387904304aa425c6a650b1809e1b1c37690b0a2e345a4172809b039202b402780b90166312c886914318e633940a480cd2086418c098516da2d20b9404d81c9015a013c8b6874d0db61c3412a825b001a1684053861522df123c819516da2d20b9404d817d05120724056804f22be1ddc8b683230c2229b468085fb1f6a1d2e3a5825aa2db1a3c5048399121e0a34672516b9fe634028b4c09b03c20724027910f19da02e40a680570d7e1d5c3728138a2cf1a3452451659ff633ca8afc6eb0392013c0a68138a2b30724027868d0d1e053409881fb0196456204dc09b02fa0a240f0904b009e1a4464f8cad01720b948af83f722a60f743c19161a096327c0f08cad07ba078c65c915703921a3c81e82ab073232941468a7aa2bf412c0f18cb922ae078465682e5193e02e40be8289039202b4027868d0d1e457405386d50eae1b2c8af8c43004e45848938c6d01b6069c0d5807700ea11b41558467073232c465285df22c73fcc65f5161a096457c621802703c632e48ab81e1195a0b9464f80b90392013c056915d10b141ae83586d4a2bf412c0f18cb922ae078465682e5193e02e40e4804f015a457405386d50eae1afc8868c6d0052054c02b515d80d6019c652915ba286310a8abc68d09163fec658409b83c202b4027868d0d1e0dc48878ced0172053402b86bf0d821d5c3ac86d50dca1b348ab809b05b20b7c6ab8d450732450c15482ab18ba007403a91598356069a8abc1e119da05340e4804f22ae322c0668132a2af078467680b903c636440e4804f221a317403380a722ab122c88851539aae0dc465351518d1e0bbc5fa514f81aa074c035839d06e20624898914da14e1bca8a5c68f1a16420469f5149a292337a89cc213227145261ce8d50a28f) (ReplayFast.packedGroup 6 0xf7c04d8c9d00d207a465682e5193e02e40e480ad009e1a341e182570b42180430a8ca7197e3fec658848d014e1b5436b87570eb21b2c38a83c7194a0e742ef82968c030f7c04d8c9d00d2327c05c8cad0392013c348830107ee2bd48778cbf0c06449a1efc0ad0d1e081410582a919490f0e027805f03ce07a4656809b193a328c64f80b9078601a417281c9015a1a4438787070e821d5c36e871d07be454c1fb831315ea185c7da8611197d0f7e0f3805f0136327465181e9195a0b940e4870f0e821c2c3aa87290da60f1c652839d07890f1e04d81e7193a01a464f80b9015a1a3c152914305561b3462143c380d20b940e480ad0d1a1a3c84b870f0e0e1c2c3a087570eaa1b7438e8729014e0f0c1ce8ca505520a9401082ab08d60c2c6588ca7091a458a1b7c68d091a459202fc05f06de0f7c82682e506e218041e34ff5815a185430885a10c2e3fd412d43c785ca026c0e480ad21721c2c3aa8729078d44f60568ff2a09b413402f8ceca24f0b9c02780bb014e1b5436c87570eaa1c74385831304ae17ec57c50ef85b202b430a86110b42185c12b8ff59fea0c4a826c0ad00be0f7c1b7904d21de0b6416f82e719ce33946809049064e1842877c0ad009e1a3c67583e919ce02ec6818d010c2a18442d0861706261c843aa870b04ae0fec8b950a585523392681c5f906110f7e02f809b1a0641c41ef8cc2a0e307a467643df815a04bc02f8d0319f60f6c1b7868f209a42941ef82d905be0b9c838915287bf443c02790ef04ae1c3c3a090a31b16122c1ef50ef815a168430a8d970b4a36521efc0690392013c36e80a701760f7a852d10f01aa072402790a520df41bc12a50a5815a1a3c16c82df05ce355c838cd451b2e0a941918610a0df1c3c3a086ed0275340e1b7805f0136330c1b882e50c011b0e15582908c0303540e4804f02761bac3a6870d22e90dbe02f8ce285171a34347916707762a6212cc68d15b9017e14582590c020dbc0a680b90392013c69c913d00be015c8c18449004a009c0148d2d1a66314463d848507fe133c21b4601829a02e402786010df61d5436186e900ae05340e4804f000604ca300cd03029a02e40e4804f03f606ac83786e50dd61d5c3a686bf0e3a1b6c3868057004a00040028027005a41c40e480a9015a0b641858313014e095c15586170c0202243088c6aa0e302a462c91271ab541be0e480b9029a07ec0d5820120e21a4434783d11a060fe40f4809b009e41bc6628cdb0aba336409980cb019a31bc024835f02da048a838c68f1a06053405c809b015a013c4c586bf0d861d5c3aa86e50e4241bc66582d906160aac15682a5199141be0e48d0f81aa04ca681c1e9029a02e404d81c9009e41dc6678d7d01aa340c687913d1315340e04d8ccf00d2053405c81c9009e44e46a1907105be029c24590a31ae9262e02790a4851709640a680b901360724027828b131642d46818cd11aae035489891290dca06ac0d7875721da317435f80590d6200ac6884d0383920a2c4c5814d01720b948b8498b8516026c12c814d01720724056804f198e34a406a913121de44a43748c51035606b43aa8c7b0e5243d489f8d2105c20f061ce83c28517026c12c814d01720724056804f0516331c694806901aa0db48778c51078206ac0d68c7b21ea0aac89f8d2105c20e744c586b11a060824148906f0e2d262e04d8cc71a5234841ce8c7b1a4e1a44349868f07ee0b341af8355131544fe155804f22860afc6918d0305b600ac18580572237437439043c1a1de314404d8cc704b2053405c81c9015a013c34781fb0d5a1bf41e0839d0e9a348439182a522860aac1858d22a1df026c663806904b2053405c81c9015a013c34781af03f61ab437e839d0e9a348436882a50556009c03a46ad81aa01a4356428b8136053405c81c9009e0dc466880d5051642c60d590ef03f50a2e1b8911a84b31a3c1ed825907a20a2c1b890b1223743b404d8cd101aa053405c81c9009e446c02c913d8d7e1d5c3728132a23702a40128027005a31748938d88a21f02b434782050416446a876c12f013607ac8768d89088a443a876c09b19a20354034814d01720724054804f02661b943ab86cb0dee44f40fe855b093611b424290ed18b944f605481ad035e322c62e8043224f121404550b181361a3c1e8837119a203540a680b90392013c0d590b103fa43be83786faa163026c0e1868f07a20dc466880d5025e07ac0a681c9009e04cc37287570d7e42c4877910f89be363a877c55b0152111424d84851b1142c60a680b920c3013c02f428b87b61a3c12c83d1029a026c0e4804f198e34a403480d50776349c3f4828b03561ab60c4906f0de50a2e04d8cc701521a3c44981ad035e31ec628804302da022c69984851a5a11145444259829a02e404d81c9009e0a2c12c8cc700d244c437286eb0eae1d3435f86db0d5a029c8308d03214b00ac02b5061817202a40278057004a009c62886b10112348c15f90fe8d9b009c87746ad8d1a43f469a81e91a52459c88a84550d5909660a680b90136072485a86cd19960964662913920c2332212cc14d0172026c0e480ad009e081c8b890b105ce1d0466f870f04b11b360e490b50d9a053405c804f22621b943ab86bf214a31640138056a16b053405c82d922e14296027814d039244c4375874d0e1a)))) (q (q (ReplayFast.packedGroup 6 0x443e02f912d19ca026c66481c9009e31540e181af118e3534356c1e7194a053489886ad077607ea463c68d0a5a231a87ec2e122fd414e0a686ac86eb44f4004c05f015a0dd48298d570eea0022829c05f225a0dd469f809b19960e74056868d0d1e3fec6ae87751ad62bf62ef8aac8c070b841ce80110026063c22b829686eb0f0c57e809b00be44b434680090c060dd402f912d00122bf404d86910d1e330c67283f71b870e7453d437595fa340404d805f15fa00248968dc30d1a445467285df21660e7457e805f225a1a4c3478ceb04d2338416682ad12310db61ba836d0c79370e896868d0c0741c46688d971a8a3644301911095fb017c0568dc30c22002457e905307ba4472829cdc300be02b430880090d220fdc57e9053225a1b3404d909f0392013c34686930d1e443c87e8cdf1aa245244888a7514f20b3c81e845520ba36c287ec09b00be44b484f81c9009e43f2887c09b00be44b484f81c9009e365c87ed03d0bfb17f457c5053815a184488e830715ea0c1c3478a7b015a184404d805f225a4524146905295fb1a4402f80ad1b86184400483f721fa443c57e5113829a44a2887d12d07ba444c6a250fd80be44b40568dc30c220024366869107ee2bf41ee8d9721fa123488850fd8136017c896909f0392013c81d50d39b22079c65650b98daa029a81cd05d1b1524461ee839d1221370e3488693078618ba366d18f05b635121e3c0a720761b543ab871d22ee35141568d10878744ac02fc09b039202b402783c3078e079436686110c2e370c02f8cc719c634a469a90fd00d202e405386d50eae1c7481c91771a4540e60568ff30d99017e05686cd0786013c347805f207233ec05c913d1aca0f74877820504160aa46a650399b8602b436686150b42026c0e4804f0d1a1a3c81c8cc30172442c85282a9004208142358fb500da335a852d09f1992082c7da50399b8602b436686150b4218440e4804f0d1a01a481c9051214a3ed42459164a14b02ec3148ce6a0a302b434782050416429281cc06900be370c05686cd0c2a168430881c9009e1a3434780b91ff640e4102800f000a082c15490f1091614b405386d50dae1b6c3ab87590e9a1afc378873f00ae062c0f7854ca073185c7da825709161c1c3ab86290e3a45dc6ae5033814e0f7481c831280bf370c05686cd0c2a16841e381e50786017c0e4804f12c233b48878d9100d202e48aa8fb49b8702b43668611078e0794347903305ca0b6416f8d451b86355a819c0ad0d9a18441e381e50d1e34a417082db1a42348c6e1c32305491b361e381e50d9a1b4e36982e705d234a2369cd3b05ca365a366c6d3078e07941e1809b039202b4027868f0d9a34ec66f8d011b2e36fc8198069014e1b543ab86bf0e0241446a882a9054a081410982ab1a3e00ac7da805b045e17146e150518136337c03481c9009e40cc05386d70eb21c5437880a90d1a0e741058291055640dc0c4818d000614b46d8846708da434c82e8c6a8d9b1b4c1e381e50786026c34686cd1a6a364466d90511a9a0e7485c9127891a462285cd0511a9a082c04d8cdb00d20724027868d014e1b5c3ac8715052e425e2ef9188a0a3026c66d8069039202b4027868d0d1e0aa4010820508d636ac24691568d9b1b4c1e381e50d1a1a4436683f720a2456484b90b919c634a469791271a45452e1ee8adca17342e434881e507ee02b4346868f040a081c88782a9229633946a3912787ba14b456e50b9891e07240278069014e1b6c3a6873f0d2207941fb90b922b6449c679852d051542e624781c92172362a8add12707ba456c145512780d2123c3468add224e456e2968d5ca2b31a441e381e507ee123c04d81c9015a1a3c6638cd11986332c66483dd05521e0c1029126a0a31a441e381e50d9a0fdc247809b039201ac8288cc719a2330c665820b07ba449a366c48f0da6026c34686cd0512331c8ac8ffb2201456604d81c9015a013c34782a9228600841028c4700ce455e7da913f8b421102366c48f0da607240278069014e1b6c3a6873f20a2425c36690b919e51b3624786d30392013c03480a720a2425c36d874d0e7e1b543ab86cb015a1a3c89f852d1a8e0a948a182ab0d9a318289fc1c90a9d42e6296854ea12f02b4346868f089611ac01082a921e1414624786d30392013c03480a70db61d3439583c703ca1a347fd81c90d1a41443018d8aa0a31a34347839d15320f24556852d0a561774697904d86e632f61b5863c87bf1a3434783df19d91b4e1e381e50786026c056868d0d1e02e405d80b3198633b467d8d0119ce312c8a1905d19ca0f7e679839d0bbe14b454b43c78786017c04d81c9015a013c64e8ca3197201a41ef91570da6329465e8cbf05ce0f1c7da80bb0166456c6534cbd80be026c64e83c319721a3c05686d3194a328c152915707be01a40e4804f0c2a18442d08cbd1f6a0b641918ca69f6b414412b46d380be0f0c65c915719460f7c04d8c9d00d20724056804f05be1b4c65f86150c22168412b870f0e821b740538cbd817618a465346d380be0f0c65c809b193a1a348518cb10c0714b4300c5df17690f0e02f81e7194607a46568c9f015a0f0c1ee91150516329c8b183df0136327403482e50172072402786010e1e1d0436e80a708aa428c658460185ca095c1e3c5a519790f0e02f81e71946) (q (ReplayFast.packedGroup 6 0xf7e349868f054a0aa40578213078506160c2860305fa0f7c6c8460380121a3c1ef82e387b236420c2c183030a01a402786031b0a0b5417882fd05ee0b8c6a291551aae02cc01382af219e01d26c2c0090d1a18446c290378d5a119a6c2c6030a5a0024347871b87b2362a361c2ad01290f7e00486930d1e0e741ef8d4c8d5b1254057460380121a4c347839d22b60f7e17b82a50552084c30880af0c520f0e06182d286eb1a34235409b8b423ed202fc2f705510026056809b001202ec059805f1996311c82e8ff322210b8e6c88c5d0a5a40e20c6cd4d18aa14b482e8d4680bf002405d80b919ce017c83b8cea80bf002405c80b318964174679805f225a33941e18d010bbe1a343478ced031a0e741fe8a9719e2113c2428a8a831b002405c80b318964174679805f225a33941e18d010bbe02ec67380970136427c67683df073a33ec0f38c9f01aa06341338ce0831b013c01582090e360a5a004c05f015a1a340048ffb0eea44420c3c6011b1500260c3809b00be44b484f81c9015a013c346868f001207a40f386c306ea0b8c7fd8603031a1bc43ac86d71b0a029a0c6c18b031a03541ce8cac8c0702b402f81e90d86026c896909f0392013c63686ad014d0b8e1ba800903d2061c346868f03560b8c3018ffb1b0b41c4883460383560b8c1ba80ad00be00240f486c303ce061c04d912d213e0724054804f0d1a029c36a86d70eae1d6435f86f10e2a1ccc81b8ffb0c0603540c7839d19da362c876814d08be001c02c4603995a32c42a6c60308bd0b8e1ba80ad00be00240f486c303ce44b4636908a8013017c896854d06ea02b4361817f05c6002483b8d428a9b0dd402f80091b0a061c04d912d213e072402780a70a9a41dc0f2817f0136017c896909f0392013c05386d70eb21ccc0c3868d20a63fec84d801101aa117c658509b99d6026c02f912d213e072402780a70db21d543749148a0a7017c8968d428a9b1b6c3a6873f0dae1d6439987150de2427c0e480a90d1a07ac829818d031600442a6839d1b2e3fec22f8d8a8a9b1b6c3a6873f0dae1d6439990f11a9a1164236854d0ab6126a829c1c901521a340d59053206e425c6768ffb035a06bc6c58c8b18ba177c021845d08da022a84bc68d0d1e41c61ce8a98a06f34046cb9037073a0aac0c7800f0521414e3468ce5225635342a681f303de2b7484d882e992b0e7457ec68f15f91ace65c852d19610b166df852d2061061e02f81c9015a1a3464a81e903ce0b14361818720e23fec3ba9107073a424482986b2a12332fc2468cb0a0a7013c8295071a25a1dd463646c3a31a44b46a2877521f9061e1628c9503ce026c02f912d213e0724056804f0d1a029c36b87590de21c547fd87750d5a061c0c4800f01aa0a5c8508cbe830f325416286ad0db21d5437481e90a8a07240c3839d21a633b2356c6d90eaa1ba436a87570dee07a402f912d1a8a1ab467242c5992a079c3618375058a1ace1b78d00858b017c8968c6d014a06040c181ab0012026c84f81c90152013c0d681af058a12348518cb1191e318435890f51a260aac10482910e2e1d543749128858b06bc052818103061a3c818903718d6115422682ab058a2a2c14a8d1f21221c5c3aa86b298db43c42468d508d8732540f4805f225a0f0c36190fd22b11b0e64a81e903ce0f0c0c181ab0136017c896909f039202a4027868d014e1b5c36c87590eaa1bc438a87330dd2422c7fd86c31a0241c467986030bbe116c14a846d00e60aac0478c4a8d8706040c181ab03ce002404d805f225a427c0e481ad035e44a46368c430d621b0a845c09b00be44b484f81c9009e029c36c87550dd21b543ab86f7001235148788ce5194a443c358916c992b002404d805f225a427c0e4804f0d1e456c6c2909703d60f0c0bf82e3014e1b543ab86f7192a447465c908b19f5447602f912d22b6026c84b81eb078605fc17180091b0a427c0e4868d0a5a3fec6798cb1029a41d264ac09b00be44b484f80091b0a0724027915b212e07ac1e1817f05c6029c36b87590e2a1a340d58183192a060c0d5809b00be44b484f80091b0a0724027915b212e07ac1e1817f05c6029c36b87590e2a1a342968ffb19e606b40d78c8f18c21ac489e90f4a12f017c0048d85225a456c04d909f0392013c34681e522ba0e7417080a722be1b5c3ac86f10e2a0dd40c48003001e0a4414b82ab223a425c6df511d8136017c896909f0392013c05386dd0e821d3c36d874d0e561b543ab86bf001202a405686410ca21a4c347852d20620f141ed833304ce447430b805b0b32181c2e28aa29b0b02b43468ff322de36128afc1ab00be44b48ad81e522ba0b841ce809b213e0724027868d014e1b5c36d87590e9a1c54395837522be36fc64accfb1ff606b40d78dab192a319c2ef90f505560a528afd15d05c20e74346852d20620f148af8ffb07bd457e348868f035a07cc0f68a9f0fd215b40b38161190d40c63469030a2bb1a346c88ffb0a5a362a8add0f10a5a35328accd4505c6365a869d12921a5422e0a6908b03f545268948caaa27b0aac04d805f225a427c14882950412347c2ef9178a25733940d68c7e8d8732946218ca121ea08243615129809e0534099511d84da3602888c05f225a026c880c2892202337a22fc5df08bd1ab604d805f225a33240e4804f0d59) (ReplayFast.packedGroup 6 0x16c0028fb49a070ca40574aa98a9e34d2106c04701150606004820d030202c405c80bb19da339c17780ae83030024347818120ce340c0c0912d041a1a346ab8ffb1b7a1b348838aa89a071ca40c0c18121363fcc68150d38dee08027f9d09b00123fca84dc1810bf20834346909b21433fec8834181841a168c0c085a30b4f0bf42d341818302083434680090ab2113c2ad806900aa34a46ab8a8b19da3fec27885a921fe43840e58d8b195a3514554845501aa082c89486e50dd61d5c3a686f70e3207f40c18296a1371b4c5544ff38d1e36a617783d8955306041068069009e13c426f8cad1b1e03540e9815120e52a2e2b38d8e841b0604004868f041a02c405c80bb0166339c14a839d089a428c6798ce309e22a3464f8d010eeb0dc438dc5df1409113617680ae852b33940c28c4a841b1a347fd820d03aa0604004804f0d1a15642ad829509e2137c6588da901aa054409986e50eae1bdc2268cf304020f7438d8d5c889b32c41708d971a5d0a560c0820d0eea1a3400485590ab60e7417081d500d20154347848d089a1154545909b1fe6352c27884df0dca1bac24884930eae1d346808cb5155202bc37b871905da080414a83071ad53fce17d8ff2a1371a3c004909b151a16ac69d83711409426e1dc86910d1e44541fb8a78a0730f7453c4ff389221842546c2f10bb91dd610682e103aa0604034804f014e1b643aa86e90eea32542788cb101aa137c09981511b511dd610682e100d2075402780a70db21d5437481811a961dd41078a8d05c613c4658477585f6184430a877522f5352e02785ab09be035409981511b711dd61768774951b1a340c080090ab20834170806903aa013c05386d90eaa1ba436b87590e2a0e74347820f04160a5c22882e30b5631b43068491151931b6027809a8b5713c465f42e383aa01a4171420d8d1a3fec0ea8181001236bc7f9820d091a31b4278912d212243141b88cf3216a40dc6ae420d9fe60ba40ea818100d2013c05386d90eaa1ba4106912d09e2329406a84df026605446a5420d9fe60ba403481d5009e029c36c87550dd206042d59039041e083427882e3196108360c081d505d201a402780a70db21d54374820f0a5e0832107c04f09e2328c06a84df02660544699420d85d2013c05386d90eaa1ba436a87570e3a0ee434784f109be422c84d82a705560c2c18791150bf63ed4106820ea1371b643aa870b009e0084102913f04ad422e02791531ac2329c0a88138a0a705140a1504d840a3ed281cc009206f0bac2ee45ab85d201a40ea8d2109e216aa7f9c1811b5e1a3c6a88db1225a34ec7f9845509e232fc88a80d506e23404502818322253fce6a8912d1a760ee436981d500d213c41718cbe9b5f36bc6dec2fb0ee936be00481d5089e32f427884df0b5234846a58ca51b4305446cbc37122e132f616d82e51a45180e0ea806909e216a469085ab85c632922d4c2f707bd113e1788ff285c703541b8896883031a347fd82e3030202e467d418585d6450a0c0c2e31b5606046c8818505c60c24004868f05de180c1ea4181830a0b8c6df8181225a32546a64181830a0b8c6df848d00d2075402782e9014e1b5c3ac87151a6a06046a685df073a082c14b418185c634d40c28dbf091a01a40ea804f05d2029c29781811aca113c30c8dbc889f0ba405386d90eaa1c2c347903b05560a9c1028fb504aa16ac2d48cbc83031b5c3ac86af0daa1d5c36582e300d2013c34782eb22860a941548c6705560814013839b00ea113c0c080148e53002438dc2ed0bbb032405745a382fe365a1e2c0b1015d0e6e013807885c71a347fd852d05c6168c296839b1a8e0b8c16a818522de075c034804f073a17741768d5d0176029c36d874d0e560f122eec1850a5a36c41cd8d4705c60b548b781d700d2013c394852b8a5a34bc347839d155a177429581d70db61d34395904d07910e6e17182d5030a14b48b781d700d2013c17a82eb1b16357405d80a70db61d34395839b078b0f141ee8cf2873706148b7806903ae0b8c16a804f0a5a0bac6ae80bb225a34bc6d882f51b1614ac1cd820f06e716946d7420f814e1b643aa870b1f6a096c10783730c790b8e29680090d1e0b8c38d8d9b815e032481b4729814e02e467942e3830a14b46d8916f03ae01a417180bb016635748a18c608b4744246c542e3809e1a3c89682a91a5e008410282e722ad06163468ffb0b4606140348dab05c60b5417882fb05fa0bdc6b28d351b22353405d820b03aa1ca4558c4551fbd1ca602780a71f6a1b542d087571fa61afc6d087971b790b8e2d18dab030a01a4004868f0c2218a46b283df1a9a0b8c16b80bb0c2a168402787751a6a082c1fd8fb50e1611543aa8717052d0b8e0ea82e28c070fa46be45a78012416a2d1c60305fa4574301852b0a5a075c0c280690d1a3fec17b82fb05e20b540278d471aba34bc05d820b0e52182c6d78fd31b3600b4223805b0d7e1d5c38383fb04aa169c2d18cbc8e53082c347860d0b42095c385875515621c5c3948291060e0f12301c52d0012013c34790390c22185430b86290b420f7c3018d8b1a8e35741ea80bb05ae0f6c18987210eaa1c2c1fd87751a5d40e629680090c22180c00486110c520f7c05790379aba351c1dc86910d261a3c0618cf307ee31841678d85855e2442301c68d206d))) (q (ReplayFast.packedGroup 6 0xffc66a47298012414a2f0c7e5197d14a66ae8d3f0bbe35aa1b5cdbd03020dac82586cd03020dac825800920f20dcc346868f0352036c2f082f7019632f402785291a42328c63d8d2f00d6052409986eb0e9a1b6c39480a68a531a34004818106d61a3c0d4801f08821a34004818106d6412c83c83730d1e06a406d85e105ee032c65e804f0b4214a41fd806b04161c3c63687410dda1ca4658876586e204ea394c181011e0a2434884550ec9178600490908a5331fc3948ca486d732f40478ccb19ae331c05d836b09e2137c64e8cd903b236821b5c08f001216a4664820b051217840368ccb0176013c346868f013e336c8858fb5014e31b436c860d0eaa185c385903b20860a34336836b153214a431e5091815e030c0e350459a5e32c4647872986e205248b846cd83b2073c64f4373817202ec673420fa31e1b3469f4181811e0a24004868d0d1e113c1078cd10b4606a400f81810bbe44920c0c20f03020bac6a2420f8e521a347fd844f0da6023c1448009009e1a343479045209606a410780cb01b60bac82b90910bbe34bc6588c8f04160dc40a481370dd61d34386837304b942468258d47194a07648385057809e32fc6a88d3b03b20dc482b8d8ea0e31a3434780090352036c065904b011e0a24027806d091a177c6908c7f194a05241b881310dd61d3436d80a701723392822c0090d1e369c17582a51b5f0c84057420f8d1a1a3c1074da7811e44026c7c04f197e326c3008d3a9973076465f8cb10fcb177c652460186e243a22d3c2e51a41083e83c81a901b6083c05743d380520a560a48056841f03040e34181811e0024346868f19a2351485f81a8813f07640ee8cb92096336a047c009011e02c404f81810612061e17e80ae8303027c04780b92121027e1078181011e02cc04f868d052a31742d1905d030d0a56347868d030241c4107c181011e02ec04f868d041e35ac69f912d1a460a5485b8bae852b023c05d820f013e34fc89683d2841f023c05980b90529027e04780bb01620604004868d0d221a3c227809f1aae0e7405782fb1a46096450083f322a60e343f2814309ce03646b081571905023e300808f0612169c047c1810d1a1a3c1079071011d1cfe1ee8a74811f023c39f868d21411cfe6de820f011e028c052804f00aa363c8aa8d291b2233b427884df195a32d406a91290dca1bac3ab874d0d7e1c3402b83fb005a168439f425985160962107c08f0c0206043468691041e11742a7848d07ee0dbc7fd845f1b151cce34691888a9f1a442d183f71a02117e1ee825888bb41146b5420f811e180400485a91a8a43c42458daf1a99027e2d48d3e811f180404783090b4e023e04f8601030201a4027868d0a9a083c89686cd014e1b5c3ac86f10e2a1ccc2a78da7212e168c7fd8d8b0bbe117c22e8011002611b40c5829303560aac1578c5d0186023a6dcc6191771369e107912d1a8a363e300818115531a443b2c28b07ee09622a7cdbd041f15340c08069009e1a342a786d3014e1b5c36c87590eaa1ccc385820f0eca34a42d18ffb1b160fec22f85a107fa1cfe7e98d88841f1534034804f0a9e1b4c05386db0e9a1cfc36b87590e661b543ab86bf0c020604004868d041e35147fd83df1b1602ac1e98fd31b1200b41fe805b08b211142368d8f0936137c2ad854b1b21083e2a68069009e153c36980a70db61d3439f86d90eaa1ba40c08da7041e2aa26d3c54d00d2013c2a786d3013e18040c0868d0d221a4c88790e10b42369c5da85fb0c5e2ee26d3c09f00d2013c05386d50eae1afc81890ed1fa6016c6d384451b71443e04f860103021a3434883f722963392870c0a70daa1d5c38e868f1f6a081414582a721a70aac185508b818602223cbc2a7055640ea2a7c54d0c0201a4027854f231e029c36a87570d7e1d94694820b18da3f4c6c487971b291d960c090968a9f1804004854f0b5235122a7c54d013e18040c08069009e0b6c05386d50eae1c7487090f11a42434c034804f014e1b5c3ac87330302184430680ab18da127400987648a9b07540e58cec813f180404f83090b4e027e300818100d2013c6ab81d5221e35ac17480a70dae1b6436d87590eaa1d3437887150e661ba439f809f0a9e44b42a68d3e8a9f355c0ea81811a46422c2a78d64a21f18040c080090d1a1a3c2d4913b1531027e346809e9b7336e427382e3197d43b6034804f014e1b5c3ac87330de2060401280070006009c22c818b21da31ac23681ab05560242883c2a51a8943b6034804f03020a2c81e508b89e2137c84550e1801216a2869c61705160c4a6d4c68d1771180639480090d1e36a4300509180120bbc34783d507d233aa3a5c74b014d352e16f90428c03352c064818100121a3422785a31ff6362c05782eb0c0235126a5c18100121a340ea90ed220e1564546855b1ff613c426f90910516352c86283711491352e02a8d4b1b721b948708d010eae434a883c68d089e45bc8938dbea1db07540348009009e43b454686d3014e1b643aa86e9041e43b40ea8069009e00240c08a8d0da6029c36a87570dee1a342ac855b00aa0b8c2b384f1193e32d41458200a1db0754034804f089e1b4c05386db0e9a1cfc0c0868d0d1e41c400490ed206e3532876c1d50302153a463c1af118d426e3ac8732a0cf0bac0574ff3809e029c36a87570d7e) (q (ReplayFast.packedGroup 6 0x1a343478c0b073e0f7453c8a7508aa07d617184f1180907c60388053011e32f434883f70d1a15642ad836b0c020e7406185670012306c6738d610076096455886cd0de207d40f88d55229e329c38cc16300c91bc63478a7908a229cc2428d5b14e2110c6b446cd8012306c105839d00a6075403480a705c61b5c65386038eb21c5414882ab0f15180634685590ab61a441fb8cbd0d1e34fc67283dd017a09643008a7908aa180a300c1d500d2060c0ff86fd0e9a1b6c053845512d50dae02981d500d21a4c34782cf038618041ce820b06d61b343788c4b055e02dc48a829108aa41f2378c6f1073a1b340e1868f07ba02f44888a7911120abc6278455175a00fc1718c4302ba3f42378c0090d1e302c6c28bfc86d70e74004868f1836339c62c81af10aa0ac41b58d0a8c030754034868d1a7e315467281af016e0f74295c1ff113e226437e84552231063636d80a6811f014c348807107ee32f40ea80690d1e14ac300818d073a1acc554852d19f60f7405e8a7908aa029c36b87590de21c5404782ad1a3209dc6be46b3830235920c6c06f0d220fdc69f8ce5031a117a300c6930d1e0b3c0e18601073a1acc366852d19f6361463346cd8d1a1a3c53a891307ba0abc62546b38d1a1a3c6738c591aca06bc296888a8c031a3469f8c5519ca35340d783dd0a5a2262295c0090d1a1a3c60b8c1b18163f6c1ce873e86d709dc6aa42c58a320192038c68f00e202b405481c9058a334466b8cc700da014c172844f2202337c89c8185054a12346628c47055600c41b5809f016a330a1b5c46d06461272162c601058a002461582791ae90b163478071015a0b1415480210c92113c32886b2858b01c429586550c920b1422780a90c821944329836b0d9a00ec13a80650b7e051413c84411fa60d8400f84df09a205d409581ab1a860e7457e8d3b197e014c8a746cd86d61a4434781c30e320e7439985df222a1b3453c47338d1e34ec6808c6b197e0dc4394c1af10e91c666908c55194a33941b881af110d14ae32482c5089e01c405686510d1e14ac15480210d6716fc220452b8a560e7435987288a57348465283710a550b162278071015202b434781e70e32430c399801900760aa4162473381521c6e09f8064858b1c6c1ce90970d1e14b41628cfb18ce177c0d788908e531a343478a051402177c162471b98aa33944638d4c8e3300247ed8c331816425c60b81850386231c5fe46cd84f20fd2300c00907a51536346868f1406290c0c1887e86e70e7438d436b8012305c1ce86cc80e340dc038409fa19e01e2038c0710a9a027c6684071a13e00241b98a8d220218041e9868f073a01c46978cb106e22822038c36b073a1b3406280710e32325469d471986e209e465546b3a12e14b435983711a6901c61ce868d0d1e1dcc5008a0508aa17842ef845701aa34ec10582e302761bac374874d0eaa1adc38c86f3002a0a440c4802500e20aac0d5808918d50f4e1e98c228d9b00243478c13180a1dd461d4601951a44041b9836b0012305c6a28d21194a014c06a837102761bac3a6870d04ea153e683820704a914ae346915b14910f4e13c8d6e86e70f4c227910109e2153c062836b0d1a14ac6c58ced22ba168c2ef80af21860dcc46181af18b914ae2789101213e180464a8d2f19e61ccc029916f212e14ac6cd80a706e602d46304601873a13c4062868d0d1e340416280af21860dcc44581af18d5169e18d80ae8a9f0024346868f184630ac61d839d0bbe2a5c2788fda87a7002460b82791a850dce06290c3062a431a1b5c36b05c20b7c694436b8b4e351214ac52d1af90a2e69a81818a5a0962047c291001e082c0c78d2f0a5a34d2004c08f22121a3c00483d9011f023c004868d0d1e0a2c66881a9003e4494047828b05120604694912d1a8a177c6de85a28303023c145896103020734676418183020a2c047896119a21a3434780090352036c645814906e6337435f87570dca032c027813285171a347fd808f05120dac145912d1b4e412c65c836b051644b46d3868d0d1e00240d480db03020dcc825808f051214a487e804f00aa1a4414a90311962323c6a38029029201ac83580a722de36ac1fb836f09be0f740b987fc852b0dac145912d1b4e1a3434780090352036c0c083732096023c144852921fa013c02a869100da178414a80a70916123422a8c9b1b7e052426f83f71a0205cc1ee87f0852b023c144912d0bc2013c36a87570d7e0a542ef83d318fd0a5636a87570d7e013c1e98c9a85170dac0c086d30e52412c366818106d61b4c394868d0d1e00240d480db06e6412c822836b0da60604394808f05121e5c145845d091a11542a7428b873201b4346868f001206a406d80cb06e6412c02780a70daa1b643ab87550d7e1ba46c7860105164614651829518f50a2e036804f014e1b643aa870b0daa1d5c38e86cb0556023c144830f207a17ec1458fb504b61144002820706e201e465082bf188518060278ca71906180469147978d1a1a3c00481a901b6032c825907120ad1ca60478cdf1b4e332c66b8cc700da1234394809f83b2027c2788c9c8e5302ec0478289009e1a3c05386d50db21d5c3aa86bf0e161ca464e83710e9609542fd82050f2d1ca605d808f0e5203646378cdd02a6330a394c08f009e1ca44c58057198a009401682130046) (ReplayFast.packedGroup 6 0x1047e8408f811e01c46c581f50b46355c69486510c921a44349862f0b7e06046ca41f59ade355c67680bd1a520b64029800918461a3c0fa80c704ee3444103828b0c2e0b8c05686150b42095c38387570e3a0c3c15582ad220d0bfe17b861485c702f40e5800918461a342ac84f10ab62a2c65680d5029e04cc37287570dee1c740fe830f035606bc15590c718b90a2e0e580530d1a18347ee85a1151613c412b8cad0e1e03540a787410dda04ca0facced0396002461180690d1e364424580c703ea0bdc15483df00321c640f541f58012308c6ab80bd00a60b6405386d90eaa1c2c6a281f504ee0f1a0fac2d900a6185c30685a107f5060630c85a517dd026e2fd8bae811f026c0388cbd0d220fdc04781811a5e3574679805307ba02f40fa8dab03ce32c41b88a128303023c056869100e20fdc04d868f030215140f3825905160a940f882ff19c6327c1b88a13222a114417142ff855609642978cbd03aa01a417f83dd017a2bd422a836b0bb60c14651836d14250dae69d830580a640f217fc2590a5e1a3c69191531426445429882e3941209640c18887010e28ca145c69107ee32f434781350516338c6728d01193e0dc41b9428b84b2075403483dd017a2bd422a85e100a2029c36d874d0e560a2c2ef82e31a410a2e0ea8d3b1aa20dc41e041818d2201c41fb81810d65023e348807107ee026c65e81d500d20024346808f185634bc6ae8db119e6014c1ee80bd03ea36ac145855906de1bf43a686db0e46029c2fe9176851733cc63081c3060907d60048c2b19e60754034868d0d1e45bc0538add14f61b540c1875711461bdc85e81c303f602fc1b5408f8d2201c41fb809b00121944324808f05fe060414581f519c6302c680803b017e33ac2788c9f00ca0dc40b481c10b7e33fc2d2854c83eb32f40ea806900121a341ee80bd03ea34ec60990c50ab20dbc37e874d0db6029c02884f1194507d605e83dd03aa01a4346805308ba123405386d50eae1bdc0fa836f0ab107d605e848d001207d222ec053017a0f740ea80090d1a30ec2ac836f0df61d5437485ab01aa1d921b7c55b017e00ec100836b828a0192145c545197a1a340e185590ab60a2c6718d0106de312c05b82e309e2327a145c1d500d20f7405e836b18a206bc3af828a86d707540348053051606bc635848d05c64364621428b8d1a14aa0c0c69100e20fdc04d818106d614a422e828a8a531a4434686931a0233ec296862f1b7233fa22ec0bf00761a441fb845d03aa01a405e8053197a123405386d50eae1c7437b83dd00ca051410091770ab6185c24f445d9b7e14b422f436b80121a346058fdb2295060634883f703860dac34883f7030233ea1b5c3dd03020c1463342ff8d220fdc65e81d51a46339c22e80530302359417f836b09e2329c8a980d520dd0dae3478205040e0a9c15f8d0a861b014c12b42ff98b202d417184f1194d07c6349868f21060a92047c69100e20fdc04d82ff026a0a440f8807101361a441fb81350d261a3c16781c3061a180c047869100e20fdc65e868d0ab2156c1b5430d99ca31541ee8305835e228a148c0090d1e30ec60b8c0b0bbe0e7481c41358a5244ec7ef409b81361a3c17b82a9040a01c409a8d2f1aba33cc02983dd017a43bc2d441358d2201c41fb869301360bdc34782a50552084c169820500320aac65e85a90152185430885a10c2e0a440f38135060a019426f8555028a09f424d8169090a021c1868ce31a7234cc63d8d2d07ba06b42218894861b075402982570e1e1c1c3a087570dda1c7418683dd1a1e327a182c0091826302c1cf805307ba43ba09ac5a1040a006465e81d50012306c6918ca722a6014c06a825d0e1e1d0403286ed028a04d2148c0a90d220fdc00c8cbd03aa01a40f586b30e360024619848b0012304c605839f00a60f7481e41f1817e02ba04dc071013607c46978d470416014c6ae8cf307ba02f487741f1813602b430886170c2a16840548071197a075403486910d1e0fdc04781e704b20c140f8839d0c0200ec03281450c120a4467190db19460f748bb805114f21c9422a904e85230e740ea806900a6082c1fd870f0e161d043aa86dd0e2e0a5c14884550556029c86380bd0356453c64f4609997a07546918ca722a6014c1fd906322611806004868f1826306c6058c0507ba0dc44fe41f183ce07c2182c69100e20fdc04d80ad0c2a023c0f382590b4232f40ea80690d261a3c16781c303e20e7418286010c07338c6c28c508c03014c1fd820b00a61c3c38587410eaa1b7438b8297052211541578609014d0c163478d2319ce454c3948c5883e332f469f8d2119ca329402983dd017a0dc47fa408f80e2023c69a852d1551026e038809b1a8e0e746ae86910d1e0fdc67983dd14f5026e0388cbd03aa01a4004868d0d221a3c1fb809b182634846918ce3018e0e741ee80bd0ef229e453a84550a5a029c69a86d50ab21d5c2ad86f703fe08040d681af028a31ec628804300c9026e348807107ee32f40ea80690d1a1a4c3478053011e15642ad856706d6030c300839d041607c43668259013633dc55886030dae0c14675891904ee0b3236bc68f14f21144539848519e229c42218cfe8c07082c1ce805303aa01a405382e30dae180c64f409b80a61a3c1ee80bd14f2114422a8a730922026c30646cd8012))))) (q (q (q (ReplayFast.packedGroup 6 0x1da14bc06b052d1b763aa87448db71d5439b46d98eaa1b8a337c7570cdd15e63ab85788daf1d5c85c46098eae182236ac7570e611b4e39687508d9b1cb43a446bb8e5a1cea35bc7410e9d1ace3a087468d5f1d0438246ab8e9a1ce2345c74d0df9194e3ac86528d131d6439746878eb21c0a337c7530cdd15e63a18578802b1aec00a46858d6e0052329c6af00291826355801484b302e402782588c07014c6a5460181aa014484642578396095a2fed10920b50876339821c8bc3197c34545db8cbe3f922d5c65f1fcd168e063849e8b3319842cc43658cca0d921b3c66506cd0ec634783b089a7198c269453f8d1a14fa2a0c68d0a81150e34685428a7b1a3429e45978cc2165a2cfc6610b3d166e330859a8b3b19842ce44d98cc6136226ac66309a9134633184d089af198c26b43638cca0d8a1b4c66506d10d8633283608a9f197c342454d8cbe1a22297c65f0d0d0ede34783b687671a3c1d943af8d1e0eba04dc44b013514ae0af91448a5319c4341445f8cca3fba22ec0091875115e0048c3288a70024617444f801230aa1fdc009184d0f7e0048c1a87a7002460b43c78012304a1e0c009181d0e660048c0a86df0024602436d80123002171c00917f90a560048c0685230024611428b801230da144c713052509ae0ac81fc84b344dc02b425780d2033c0d68188841f17d416641f585b602f41ee830a83e31c7c38a417f8d4e3f0a053c559095e150a04dc07122a21a3404d8bb50136029c144409b80e241dc667807105de1a3c1e8868d0ca21924053832d0c22026a053c07105de1a3c1ec81e920ee0a5204dc5bf02fe026c6d4409f8eae1bba038c1f100e235d2047d043051a424a038c1f11ade01c404781f1030a01b40be82890d220fcc12c8455013e44b4135820f014e083c6aa8ceb03b2014405e83dd213a40f2053c06d2096327c65383c107ba0f1a04fc07102fa412c0f882890d22023c1f9825908aa0614036868f026a07d465e809f04ae02b405481c9051635541488ceb21021a3c05e83dd207a029c4fe86d9051a1d5463f86e906e50a461b780708517412c64f8ca7017a458212bd04b02fa0a2417183050c821a3432a86510d261a3c83c81a9003a036c0e38363010e094c242859683f7019c05b82b3006201d20f8c071011e07c40048c2b04e234bc13b8d13040e362c65e904b196201441b882550e0e1d5c38e8d5d02fa0a24348868f07ee33cc05e83dd13fa0c2c14682ab0732351a0f8c28b04e209dc825813500da05f404f89611a5233b46ab8d951a22073416c80bd040e07c481380ad03c636448aa8fb50b42169430a85a283e3081c16c806d02fa0a2400f80cb01b6322c01a913f1f6a095c22983fa813f1a441fb904b026a0a2c036817d051232f412c845508ae11441e081d907be02b4054809f19ce338c670837120a245d438787410dba1aec05380b7231603341b6409f83b232f48258135013e44341e980bd07ba029c81e86d505561d5c1cc90c70dee06ac0fd409f852207c404f83dd189e40f204fcc591a1634fc1588031013d0f7e8258135197a0f04346868f0352032c06d83df19c633846398371040e00d412a83fb802a448438743df8d1a1a3c0d480db20f206ac0ec8cbd209604d41e980bd07ba029c81e86d505561d5c1cc86f703f707ec0a38c77055a31fa1e9c1351a46320c6859153040e41941b943c1a096327c6538ca1039e02f41ee903d05560ab41cc8ca4851701b40be8289209600243488c231836301416d805103b20fdc1cf8c0b07820f741cc82ab051640f21e3d12d0efa36f42f043c180da412c0048c1b073e3014605805103b20f741e08c01019a051c1e381e31866122c83943c78012412c6028051216241e21e0c009182e306c349910d17fa0b3c157892486e703340a38130811f0024047826d04de307a1b6c035002907d60fa8caa830b002460f408f80120f4c038868d0d221a3c04780c5060a0db41cc818505d60aa4191801d204e069c0f181c700ca05ac2b6849e85c70b8c12c436d80e2023c13c844f04ea1b4c062836d028a35d4825813502fa0a242f081d903ea349c09c86eb0e9a1c34821854e86df1924182904b0ca6036c81381e300ca05ac279436d860a01921b5c0db00450c1601e868d0d1e447a171c451195628cc0fac3711a4d04d602880531945023e0be8289209600243468c131856302c602805305ca01b40e78371089e30ec24685df182e0e6489c81850556303c5fe80b50062027c2288a4880e30024038808f180e09c4667408f811e01c40048c2304e235ba047c691011e0fdc038912d0d1e04d46ae8cf31a8e0f746e141358d22023c1fb8071225a1a4c34781f505c60c1413582cd026a32546808d1f055a2442182c1d50d220fdc896820f213e1a4c69f8d5119ca123405e83dd04d618bc6a786190efe0f1a171cdbd00e10a4605e80b518b107d68968009183636f4148408f80e200240fa80710012023c227807104de002461d8009225a325460b41f584de308a047c26f185501c60478cc700a6335c036807119a232f466582890d221a3c1fb8cc3039e0f7405e81f52202337c24680a70daa1d5c38e903d22ee0aac2fd904d054d07d66688cc7051207d4145c45508bd07d605e81cf00da0a2c30b81f4851702f40e78053206507d602986110c1a0bdc2d090a48303) (q (ReplayFast.packedGroup 6 0x40ce347869aa06312ac21c50038c720d5a7fbc41b1feb15cc2c54fef8c66130a7f5c4af199214f27f3c4190ba2162a7f2c58d0c6219f27f0c637097a163a7efc38f1b553f760e181c1008602327edc57b0b2d3f462e28fbd8ae2162a653cca706a93ed61a3810d06cd3bce2fd85770bc53b3e2fa8087059d3a3628f8caa9d0f011c0484e859e923d542ef8f5c9cbb08fc1654e59847e0da24b0c96100b5370e33685770c7936fe07684c29b731a846d8c6730a9d36ae350854e9b53145c7f04da7883e13026d0c5eb0d35366e7458e85035e38fa6cac0f706a9364607c83549b1f03b46b24d8b8cd619f26c2c33701e60d526bec33706a935d62888c7e9ad7123430386b715dd35a62b9858c9acb13e46284ced89f633b26b0c4a309f603dc2614d5d87263f826a6c33f1a8d0e8e19f83a29a9735346a58e8d036239726a6cd4d1de5356e332869a8747060c1d14d57895e150a6aac33f06a9354627c8fba9a9f19cc28d86a10a5d353674381b31cb1352e0d681af1c81351e14683a0843f087c110865c9a8b1a5434883491a87197411083b49a7f30dc2354d3b80da122c36b4d3985ca077485d4d35870634ce08a83689a5f07841d581a088ff11fc34d42bb85d60aec10982a0967b17442e68b3c9a5b19a433e4b358b8e172c2e18b349a53173c20d85909a4717342c84d218a222fbe2538bee9a3f14247dd4d198ae6163a689cfb104fd33b625184c28d930c1c1f046bb8ce633b2287ce4702a238c21bfc50f0d761b221bbc3770c6a0dfa22cc52d08b1344602481289a1f16ec1324ced8a2e33b2298c4a30a61342e1368ece9a0f44cc03a474f806e1d3a681c2f5015d33fe22284bf19fe0162680c0cd01aa38ca67fd10501fd33ee07381a899ef194c3604cf380a241ca0c4c1d30e5e1bcc0c44cf184120ac48974ced8d3e403a0f8c2d7061607c48974c5583c20eac62a4ceb80e611da673c511086d0b1e16380c10119339629185e099c715c42c64ce187120d8a66fc38f0b553376088836299b708fc1b04cd982320e0c1b14cd78d421a6a096c0db0341049e0968017024d335617a83d699a312a42684ccf8a2632aa665c51d195533262038440998f15b41fc888b07e93316346869a99871a7434d4cbf80ce01ac11582b8887b18e42c74435886a006c21e4cbd8186023265cc0470902100421b4cb1866e0d4a656c6590b3932ae25484d2994f18e42c54ca58952135a651c24d06cd328604381c6993f066c0e24c9d885a135a64dc5030cfd3256352832d0c5d323e27c867e9917091c1b44c838d461a6a63fc4a709a531ee216859c98ef1a9c1fa4c738afa165a637c41109a131b60cd853e98d70cd41aa4c678afe008a62ec06900da2eb262cc6a5065a0fe262ac2f507a9314626186330cfd313e0fb8564989718c42c54c47823a135a38cc57f0e31310e254853c9877066c61bc4af0a7d30ce18b8d02985f18fc34d4c2b8a2215b2613c4f50cfd308e08f8366983f044c26942b7860e0ada60dc0f90371305e331869a9827084c1514c0f80da019c2394c0b80da01ac5fa4c07863e0fca602c06900ce30060f981b697fb125c0574bf58ae617a25f7c11f09a52eb6251853495fb0bd41d58bf495eb01b424686d6956300b405d844700b52aa601d808a95330bc4314860e952f077c07081a0951717d42444a7b8a6e3ef253cc0ab0c2129d60738343034129ce0af81428e37197410b871a94270f740e78258941307641b88130940b12bc2a8853c9407050c271817a85270ab41048292940315ac34d49fd810e070a2dbc5b10b6e19724b5c2ef0665102e20584090cb9258682f830c929b1cac21b4919894e13423a3c2c70e8d245602480d906be057c091491383ce050a488d09920f518ae316862b0d35231e05988c3804e015a44fc527031d22661e680ae91170bbc0f485dc911307a40c34875824a04b406e836090ab07940c347f183fa01dc86b86f88fcb1cac21d460585b2169430c86048f2f1b64367478ba0c6096a3bfd0df03f91df684c87448ef304cc3bacff10d090b26164869a8ee70ffc21b476584a61d7e01084388eb311248304757867e0e8a3aac2d90b4a18647fb830c8ea70bf43094751803a094a3a7c4bf01fd1d3610b82528e97199432f83948e9300fc0324747890e02323a2c1d30e870354099429385ae438c14947419fe204ca39fc1d302650f3e1cb83db079d1cee86e80568e730ffc21c473787fe10ea399c0570e631afc84c86e485130abc16b806b0e260014144472fa14e04ca396c06b055a0824144472b880a100c32e472985fa0f5a392c6bf213204ca391c69d1fc11c7e05b803105661c4a38dc2530e3315f40114717882e130238ac70d1fe204ea300c14d0c01023e029808e85130b5c144471380ce42ba387c0531f691c2e02990ee8e0f014c3a54705807a0192381c1cd12991bf67f684f28de30b6c8bb46ef80ce44d2375c65f1fd51ba6347900286e707341b946e5839a44a2371c1cd21690e6e033839a801300247ed405b809e016a02bc04f00ad0176027805c80b3013c02c418980d2062212ac05304a901e60338078852701ac149418b80d2062a0c7c069031d01d6033807488b701b422d425d80a6097212dc05304b504ee028813a82670144099413780a204da09cc051027104c6028813088b301b422c407780ce) (ReplayFast.packedGroup 6 0x463e07c80f70f45330e32f8cc2874f463c1d351ab8426093c01151a197ea2a828c7c087038611840cc8195010e463c169832120cd463e1099188864b0c9416951898482008a66bc65f19ad30be02482d2874f0e9c61b4aad8bf62e5a54ecbf513d52a5e18f82d290fb3eec43e49e581f235f2446c0f9098514ee6a88a5c874f0a1c225817d0a7622341d38a97231e27948c44a97850e26421d3c44b050e0e9c4fa49e581f217a431c8354932f26445fa91171545264688b8aac874f17a431c83a7132d223624991928a7705f4143844b08fa14ec54e899113ca223488b85e9152e2a3a4c8c44b050e26444ee85e90c720e9a54ec46123720a1c2258a9d232630bc5c188cd01f2465c8ccc22506b130be5fa8bc2953b0a1c2259194952f18e46c84a778bf218ba4f2d117153922462e58bbc911f445c54d453b88fa30bc8cc91a10a7646ec24f46fd81f20d6229dd19923422a5c23c853b02fa1184143844b093e1a94316869d05a6089437e91b117351bf622586fd13ca22445fa8a77212a223a53bd17d222e29da448d1ab212a22428d5d17d15f127964d289e517ea45f443549e593ca26cc8d585d113e546ee3169024a3730a740cf91930046032412782d2a36f19a433f51b58486167a8d8cbf51721466614e819f08c246c48cc849ea36713dc27c8b36a36312548c951af8836348a8d6c41b1a3146ae437899f13ca26cc0f9841b1e5d409612182d293e3199c4f889b3204a27ca8d4c1ef0fe5469e07c84c6a337173c7fb4feb83e606d2617d19b08fa1a3461791a1093e1a3434d864322463fac8d386290b7d469e1698213234d1bf627a86fca34f0aa48d2c2f70c5d468e00c8017055202b40d051a1815602a4154801d0341467e0f98afaa33b264c4fa519b88fa11840cf829d2326466601180c904820b4a8cbc32105a5223688b888ca32b27645fa89dca3270a6c0ce80aea31f445c54a518d8986462e31d8354a313445c449518785ee18424c9c5e90c7215cc1d38992a30b19ac4c451819f7626228bfc4f709f226da8bec1f30ac9280e0f38a028e2702dc3894d2d8b8634b269cc0531a7109ae05c826a851302dc144517b818e1c1203cc03100f141360eb904c967b170c59e418981aa0622378c0bd0de11bbe01386eea11b078c846511d83c64472880c02f2201343e17d8d0e8e5307a43944c8b8702322a3a3c0c30e8d0dce0288372873702cc1cd50b380d21a3403690b2834b1a3434781a7003e069423581e100e145e61a183ae8a6f078c29b4da98d3e36a26a7c3911a9d29ee0f18a7aa2ef302c8b4808ca2eb119c23284a922e7100426b517188ce1194010840d18da0a9a8b7c43909a145b631b8534a2d7066c2a05169803611928b3c19b197f14fc32d83b4981702ac151802108c91e1617b80ae8ed315dc2f447678ece1da23b6c19b22911d9e60787670be21e1a3b3c795197e1d9c2fa876c8ecf302c3b3476d98161e123b4cc0f0ed11dae2e686808ed31da42f8876d18161daa8b2c6711fbd458e06c8017003e458663f843aa13f053484f515f86860ec28aec2ad03e940e60f485589f3b082c81c4f979f2e3e742ef8f6ea2b7107c68c51599f6e21ca8abc0f90f8213f43e751558f4e1e9427e87ae97b3173c2e485d317b1454e5a085fb168d454640685c7100d453e4d78b0f01f222a259fc5c10b9e173459f4b35966e2cd45984d07804e341a29bc0e90a6d45368318138955302fc554514b807a03640ae8124a29312a429f514383c604b289ec65d0e5644ee2c18022a27313e433d5137876a0f62804c2192011341e0598d0700ad44d607090f6a17f1a8c85f4a7381b229ca898c1e507ad44ae1088264a25345340c751278d0e1c22892c3370c79448627a8680a23f03b46ba511d8a72068a88ac1cd2229446628c849ea22b02f46795113839a04ca357c6af045d44460e6910f819a04ca886c4791f9e32ac21b413183b604c2885c30707cd441e1398598a20b076484f4733819a054c05c80290e651cc606687308eff073405c877e95eb0b7457a473b8e761bea880c1b3016a01da87ec55103451e5e01780b50f2d43c62cb90ef8cae135a876d0af0a4943a61b886e28eff05343bf8056a1c71afc02b4079856601e2870c5eb1fb50fbe1f7869aa1b70a347d95093a126127a86cc0bb05b2433e36b8cf30d7e000c02b50c7a1e60f7a862c20b0e1d430e115835897630b7c5d850bf8bde1a6a85cc38d024542de0a781cd040142d61588e188d871b0c1e950b18136113a31ac63506a942be25384d6a14b1cc44c550a18af6166284fc2e51b2d42763529032a12f009c42c50938c560a0a3cbc1b30f2d424601480cd0e6532762538c9ca11b14e42ac5083840e414a840c16d099e149283ac1d320e941f625184c08f2f01dc3cb80fea0f717b423250798bd6165a83bc5f30d3541ce3398fdea0e303dc263506fa2360c3a786cec91c260534786506b9c42053c6f65065828e37b282fd05f029a054c73d505f9d16052475e47158e2a097282dc19b0381415e2f9824d195b32b41b0505385b21c3a828c6570cb6088a827c0ab0c29118e20084628a6f14dc0d4504d8a5a063a822c4b1081e1972821c4010096008a81ec5391ff940e616f825c938f076409d48b983da0f8a3e4c7c9138e1ea407b88b8938f03cc07c881e8f931f2443580f5138d))) (q (ReplayFast.packedGroup 6 0x497e20c858aa39317ac8e4525d8bda330a92dc41f20f92c1620f841b160910f621e8352a4b3218490788daa4af23749078862a4ab12442335253809a10ea928c4fd09f22cba927c6690cd6298a926c417249313dc83e52419a32106c5a64a47845632c4523523f84563eda919c3d7066148b627e8b24a44706c423a5221969a08ac8d6521b85460eba90cc0f92409483e1158d68a40b35f453751e381ea1f421d3c3a71ff5470e19b8a30874f0e9c2f691fc91c7112c23945719afa296a1d3c571074e30ec46043a7a3fa238c1d392090d1e198423091c318cd28e67dd8a38a38711e42cb86570cb2192c124871a98cf167c2cc843118cd238e8fe8491074e15c447151bd845632c451c5159865a0fca628c5031351238e4e88b9b128e2e445c4822b1ad234644718ba10cbe427458c8ad9088645f2471c5d1163118ee0f983e68ae347f42489205074e47f42b88c510c76238a453c4f9114d238e46988b311d213dc47190a1044a4562628c19b0a7e195c32d86e90b3a12040e1485f8cb21ba231dd1fd092218ea42dc2250b3118ee2b88661213a18ec42d80f918a22bfc5728ac10d3a13dc42f81ef0ffa1bae28d86ea98a3216c07c868f0c7631446619222a2cf13d43754c5181f2483a434c6730d05217e0da92330985216e347923f0c7715c4330909d243203e442d8d65156e13f426184c70c761044910835690b70e9c225921901f2485462884fd165224a463592408ae3216c8de83a710d2492461d886f10be23941158571083622b2434d1bd074e112c8e1916710e6218c1158cb11a32106c43b485ba37a47f4434885b092230ec46684f92435216e43491bd23fa0e9c248844b2386216c8b3d1e322cd216e90d84f910b648ec43d51c398762372434d1bd245a46f48fe844b249a12442b985e9050e459c8e18868a49b30ec435524b84561bf2924c68f19862f7a8dec3a723fa46f407c9249218603e46be890ea49303e46be8a5ca48303e41ac83550c7217a414382b1055a306c1f0817d07720eda8dec9f5248246f44f5523f998627ea91ec2f7075d46f691e91bd13f548f691f89771f7613e4248923ca48f3eec4c052458cb60eda921c4fd1f754906351869d2481169e19785a6a48327ec90cd21913c148fe2e88ff6a47b48f42e889aca47b3fdc4d652258922278246fca3d247625121a0c66d068115c62c786370ae2130446f84f50a51238e471922511a548ee1158cb0a47312fc68c5237883e2fd423a82b122b548d611290a0a46712840be853ea4633eec4bc522f8bf232527e3c07308e5235e7e3853e9103217c46b822b19622202516c19b2066191429f4937926e28b411591e8a45b30ec43751d7a3ae0a8a4dfc07308e9103e207846491ef23dc4df8073036d48ae022808aa4530cdc909522786020b32912c4f9236d488e6be8a52a44308942cf521f859a0b3c120921d8186022a90dc67f0c661a047db84c10b12237290cc4f92301485e27a918ca42b03e46b25213844a0d4a907d20f1fd548461428aa905a5483e0be8c36a41b1004232520b8d4640ca904c4b7033e14fa903c44b17e948163478cc2a4071064238520181f2462e8c584c4a3ff03e462843a7874e47f62038464a3f727a45fa89f2a3f3090c16651f394923eec5dd4c2f8d1e30ba65fc3d7075d30be23e862b059d0e9e1d38cbf033a067c2308c33059a0b3c0428233004506560ca91a323e630bc25385151502048c10990af0902476a8d5c1f303da20c28d4c31f04fa09fc1c68064a347129c4c951a19f7213442698401233b042c0115195810e0a6c24a80af0326070a8b9c5cd0ba226d2623c7d11f922622617c01b08d52a760f785649503008c091917293e346a444d49978a06141c402436b89a2134c200836a932711e4268488f8a2a048a14cc5cd0b9e2d120cac4a908c214fc4478087033206544c1802304260a642ee82d2930710bc623488f895214fc61784612346223c21684d701b6008c8d582210b39223e44784a90a7e30bc0be82870896265a447c88f095214fc61791a302fa118434682870896260c4c9919d085a134426b851f1321264e8d1844b1326008c06d84d309ea46044fd49938cc60a1c1108213043e31ec8ca8a9d13e626cc28189f09323036c0914983895214fc8d184610ce612a429f868d0cc6087c01180db199d223e254853f111e036c23c84d6911f1a3433184a90a7e30bc8d1817d08c20a1c22580230442084c10f8c7b0cce47dc351869d130626445fa888f17ea264c64d8a809327445c8d049838896264c4c151f78cc63312540d1171501260e4f989dd1366260c8c9c5031f7530be230819f053a12a48c9802300fe10bc26b80c9185d47d60d481c2a3e7007c235508f815a423a8f8c0ed0d7147be00f801b025147b6284867ea3d713f440751e9866e0d5a8f3c65f0d3e1a6a8f2c4b10045478e1438bf4a3c33eec52e51df82fa2eb28eecfbb14d1476e19182d2a3b303e435c516da2da17a28e4c46b081f103c8e451d785d646928eac22104261662594c4f909fa2ca28e9c4f909fa2caa8e8c4110b2d473e0ef91cd81c2068a8e5c4f5098547262008596a38f3eec4c151c58c6a19f28e1cd5110c947060f981baa04b0c7c81251bf894644921d3c3a71ff5158e0f98562a37b197c81951bb81f203dc3d851b980460d2c8d8c4b30cb9) (q (ReplayFast.packedGroup 6 0x110242fc59710be167a5b3c45108e123de25388f6866302b40f4833096bb19842f8903296b318e41a94b058a36176a574cb0517c1255e1d883b505ea44c21c8c39112ad2a0603991c08c770c1c31d499f8af6166a4c9c5c90c41187e183861e926f264c0e049218d1e008c1a4913c91ef144c26848cd8a062882440c8810b9a174c599488197ba17445a1486f8cd629a242ec42d102e195c6004817885a1fde2f88596832b06547fd47cd92de16ae1158cb114d10e461158cb1149d06561d38195095214fc904876d09222a020cac3a7095214fc0be876d032a198c347844b23461a7457492250fee335c2f583910b561f3443789dd03de23da2d5c8810b5612a440b927312421eec0f781b4902f2d9c40b80f3126d16ae5ae895716b220ca1c8c521072216aa3fbc3a70cc6468c34e922509522ba429f817d0eda0654225885d0fee267c43789dd03e623da3fbc4a90a7e05f446687f711012ba693291a2924303b40798cab0a421eea3fbcccf09522ba43fb8921045631ba3fbc0ed01e632ac29087f698df06d41ab81ef0c721fdc2c7852118dd333e7f580ed199d48962f79032a34706548d1885d244a2f32466cb5d119a49cc4ab526f8cea44f2936cbdf24b325b492bd23b14cd48965fb8be1168e17442818680a3470e9c254876d0a7e4824254847909ae47ec0ce8495015e468c28a812324d200f41ca831b050946562bf8596a04317b48194b5980e62d620cac3a7032a3324617c5130a51223e1158d188d6b08ac810440d845625d20cac19508ce065435a83a70bda198c206888f232a30ba206c3a723f60654347888f2392198c7e784950c5611ac00d840d04a6135c0898395200301941424fe7876a40041d8488f874e06547f383a71f9e468c23584d7003e006c44751fb8cc6470e2f6909ca1e3044c8784fc7894e3f1a7f3c4ab08d53f1e26884d709ea23b60768634910b13d448c4195874e198c22584a90eda14fc0be8195213a17bc2f688ed110a21c44e0927311f1221647683a709520654331909d0bd617bc3b68fc710c2236c115857320420cdc4424fc791da0e9c0ca8fe71f8e198c84e85ef0bda24e4225920312613f1e1d3819511da198c84e85ed1fce112c1158fc70ae612a48e1902186ae49c42c74fe78cc642742f685eb0bde258c5b4807311c62da25acc0f3037123b61d3876d16b223b44394d2d89a210447fa4b59832a0e9c4768b589803309c2684b598cc642742f585ef0eda237492b85d1116523b60ca83a7095214fc331909d0bda17ac2f7817d08962d642b9844b11da3f1c7f3893296b32dac93989649337174420c8ff4932703b46be48ed96d62c2c51985d11b1506560ca885d074e23b40ca876d15fe23a421684a909ae1244076853f02fa3fac5e9491f8afe08dc2cc48ed832a0e9c4768993085a4384254891f09a1264e1d384a9085a135c07684d109ea264c31ac6350cfd264e1d3842d21c212a426b80ed09a213d43b6853f02fa12444c98feb10ce4084436499393b640844d6491f95e619a461348f38cd22dba476c19510bb17ac207436b8afe08ec2cc4195874e1db40ca84a9241214fc1b5891f11da23cc248885d11a2228443088b10456496468c8411088613442b281f70a2a1eba42ec4a9092221745718923157e08ac9078d190822110c268856503de14543fd485d895214fc248817d24de256c11584a910b923ce47683a70eda065425492090a7e0dac48f88f3116e21841158d19083222c2479c8ed032a0dac22588f31596248c039847508322afa479c3a709521db4904853f150223b40ca836b089623cc4ad8b6100e611d420c8b2c91db0e9c3b681950952482429f836b123e258c476849115d61db446d84a90a7e05f45e08feb01da03cc93684d291db2bac46d817d15022da44768bc0923f05f422588f9123e124443889e91346277c8fd81f3036a06dc07682b112a7135c2088d18923f21c44d1817d150227044ef88ed80e6300243ec6750cb9217668c927106b10dae0ca83a711da247c4a983a70eda12a429f844b10fa266c5fa8d2d09ea0a1c2688411085e34641b5822510ba0d241308583044521f643e84f52345254e4a98aed124a483c2e88ac092a712a42258953158a13d44c94ac59f6e1a0411585d11265254e24884a90a7e05f44a980ed09a613d4562495383723fac1ac835512a618e415885e8958b19fc4b28bc30c6207cc60085e9055e0f9a48fc3a70eda0654476891f11ba266c27a927693373edc1158862923f0654476844b074e12a429f817d0eda4824540899b123e15cc5668fe71581247e5629273123d266e1d384a90a7e05f44cd8b5924ee13d4912527789521344655840124eb012c21c52259f6e08ac4ae4b599fd603b48ba499b895214fc0be844b13362d649398952933712a429f817d03e630047f583e701da134c27a8fb705662592476c3a70eda21cc0ca83a70eda12a429f920911da269491288f3895214fc0be926e91db05f42258a8111e649bc4cd927311d92a06232802100362a0428f836a91e723cc4dd927380e611d40dc9271882203b426b4195a3fa17bc1d3876d032a17bc3318c2ea4df3fac07684d309ea45f2936c515108131ae0768c6aa4d735f47dd80ed09ea134a934c4a924cf01348dec04909ad25068de8940a4cb1a3c92e52638a062c62930cd2d172d) (ReplayFast.packedGroup 6 0x31cc41749258ce6249496ac51b15f30e4c2a64925a5622b7457c892525aa269490785cf15814b563fe8343202e2b64670cce119d9302e1128c0aa5a710442c752cd8226148426952b183364ac461d84af0aae150c232801b246602ac961c08d03854ac60cd865f0ce612bc2a184611a86416404181c29a871a3c6a18fe6a55b043c04181c4a547173c90752a18ae6179294ac4c319c303b4670528984560d4a671c5c519c5498e20d907ca49303dc6be51d58e5610e28e5c22b22b5353e20f8ff498170e2422f4acd81da472a471c55909e5217e0e081c31037010c09443a790364934407423d874e066c42f8acd074e066c61d8331047a335432d91fd0a8508f611e88e303364a24330868f0ce6353c257865d0a860d2c9614acd959a0e9c1a1819b22be0ed417a8c0b18760cc41eb4c0b83361a3c1e68fdd1816029c8b551d18a0a2c5a4d6c4ff13593f362808fba9f9713ec6274c73860e4ada633c38719b92d762088993848e166a1d3c3a725620d0c81483a713264ac4566c3430be24a8c0cb825116ba165c2cc84291f99264e11e89931712264c1d392a0932708f41d39263074e264c5dd8b230a064afa4c9c23d074e4ac41a18251255a065c4c985eb02fa2b3427b8b5d23a241f24c9c343255a05f44c98bb516e64934566499386864ab40be868f132615ec33086750cba12c496a4acd959a2c2a1d3c3a7259a4a54639842918ce2784966929518e610a463383a7047a2744966929518e610a46338411074e275c92483a71371319e2f891d506860ed40cb8fcb18cd4b3696683a725a6270a966c3a7047a11b496692d38686094411e92ad032e2d7496992d5886e3f342cd52d389624b4a566d2ab15994b4e330868f0ce62d7432e4251823609441b352cf8712153a966c9e113ae1c5e4e884a30e2e26e2961c465003604a40e04acda49a2d1a1d3c34f074e41cc5665297808e0712566cacd033630ec42f92c296df0e4c2a74acda5a64a5c24c4993959a2c8c5dc8baf12a2264c56e4acda59a4b3c56692ab16de24ec4c98b0a98e74a542f88c72a59b2e5c5cf8b190b924b32969c8e30d1e333a968ccd501523f72566cacd25562b72967cb7725562ee2966d2cd128d33561da8cd507614b365cb8ad9173e17ec965c3070c394016158847490bf17c442f84312009363e17583ae91c70e9c4fd88e3047a4ac40cd83a71b1e2742962c69707f14b0e19892c891c727841d3c3a725624b0c0cd8b79038612bc03788e30a854b0e95892c3033608f49628d8f9b1e0702962c937147d4b0e9618a55258a3eea964cfdd015648ca963cfbb14754b1627e8b2ea58708f45c452c1850e17924c2cfbb13094afe7dd8a48a57b17ac85052bb8bd6167a95cc38d02f54ade0fb83e6a56b3eec4bb497b9f7625ea958c3a72561216e2f5885a8e2f13dc38b52b3882e4a92958c23d25624acc95a8bbb16f249345a652b589f23eec52484f91f7641f45198417144d4ace11e92b125434a845e952b19712498e5d09263255f3eec51f52ada5121ba47f38019004210dc2cd52ab89463f02954c019004210da953c04104fd4a9633f863309814a8e94486e90b314a865978ba324ee13f483e529f8492167a93bcb63082e2cba802d2890be2165c2cc8429200a49da949d29324fd4a7627c84fd0a02200a94dc503170131ce8ca8c7324ed4a662518dc2a51719ac3348a36874f0e9c945807d0cc217c484e849ea52f4a2c94a92890be2165c2cc842920b21ba2945c5f103364a545ae85990b2e10a494552958be2006c04184311f8d4a4e27d84ff16594a469318b88a51b294c27b8a2496bb15fc2be9276874f2d742f886a9074e4a3494485990dd2196c327843108524a3a944c6590afe3f9a568d28915a14a3e330868f20b21972946cb5d0d520e9c2188429032e45fc945c23724ed45fe2f88c6698a331444db89df09ee273a628d28b22fe3142945c9ad09fa2712944c50315694a1e51a84fd143549fe41b880d09ee209a1d3c5f110be08f40cd81930ab2065c2f886610d1e0e9c24480830b2e167c32b86590c961c6a8ead1d524ed48d682c83ae91e7088c14f80ae847b49fc11e842b0866129c3398c0124ed08f693f8433085623cc1a1811f06ce08f491a52858a0e140c3e0527d8a0626e2479c8f3202a49f24becfbb12f94a0e2bb85fb0bc94a06335867aa4ff23dc47984a7202a135c08f927d93f6311c4f046e18dc20fd293dc5d3136149e682c83b0a4ef4164939c02324cb065c7f352358382065c011505986920d2c0114fc788d61222635c0ff20b207f2479c8f30952066c2a1876d19ae135c26884e1180231ac7f34cd7885a4832600c6610d1e0d242bf865c91e7335c4798fc7246a30045dd5235885a104491a8c0116ce2de291acc0117ed3f1e47988f7094e135c076920491e749947e38411085a48d4479923524ee2ee49398b22a4ef48d4216841116ce2ddc58592738ba61a0291ac5070a0647ce80a880e91e719dc47688f323e6114423a806f038a05f433f86330a6923ce2f588f3246a3eda479c8f30cfd49968d191dca383141462751a38a0e140c80a8808a27b13d426c4cd7979a2e8c66b8411085a2d9c5b151319f76295266bcfc711ee2f4a667c5eb198531be2be919d09ad3006219842b0cc21a3c253851318fe042c5ee867300460d2432e4bdd8af6)))) (q (q (ReplayFast.packedGroup 6 0x2fbc3b684f9252a251a3b6c38b17de1e6c19a9289158d0e2e5f7879b06861db4479838b17de1e6c1a189bb08aa2b0a4ddcbef0f360d0c62347b599da40543da438b97de1e6c32d838b202a26ec60587b5958e140c28387b493770d0c8c088f3a02a4a121c5c79b07162fbc3b688f312a226ec4a348f38eda1e6c19a92888edb1e6c1a18bef0eda13e44e8476d91e627421c5c3430eda0e2a5f7cbef05721e6c19a865b014e33b44ba4dab882211c2676c5730d692fbe3cd8343014e27ea3b6c34b0692196c3b6819b0a86155c0e09233023a02ac011846125852e1625389290ba23fd49388354958b19d432e87dd8b0244ea3cdc7dd0f362b120fcc22b03f12b164ae923b14a91f76562879b0fba278456dc4f517dd1f7656287dd0f362e244f0850118ce20e2562c7dd0f3644c24a9c42709ad1f763cd80a713be1e6c05382b91796047c4a983668f3733b45c28ac50a0e2b6c3cd87bb247640543ee4ced970a2b142838adb0f3633b480a87be99db13d45bbc22b06b234640768b768f7740543dd49099f762422562cadb158a2e1256dcb8519da141c2818adb1b5640543e04dab99da2b6c0538c5099db2e1456d8fbb12ee33862e8868098e71a948ac4b5583362d5461d4c27894e302e1158638970b0ae40538adb13f6129c206863986b20d4c076863925a6135a5bbc41109b12d562ab8cd495b72b6c3cd4b01984e134a56dc11f06ce2b6c4a98c7f09ea47724a9c225094e254a56dc0a717ee15cc08f8367044a25cc2c7841109ae2b562558acf846a09140114acd959a483c9408988959b2b1c2e889b9159348ec5134ac79f76243a3cdc79b05712b0e3b589f891e746047dd89d3121d1e6e3cd84f90d02217e2e887cd9f76289a3cdc94725ae28fc7e48c6710510ae6053823d05722f9a110c19b076a1ba47f3900903360ed4110802107620f34257854311e601f42324455871a316215cc0a712ea029c15c8949014e2b0c15c922113f50e2e0cd865b069631b42a18557246602ac42f87cd08ca006c96142b9814e2f4c56182b90716029c22a45498962160443e445597760d0c567838106c50e2e1a18ac68573029c4ba80a7158629bc5fb838b159a457c8bc817d050e0d0c0d5879b0f3a2bfc5dd8ab522da115480d854915920efc5678367044a0ae415a8d19016e00cc8684acf81da04446768852959b0ee4564cac9044a4902564c34306ce0444429901915fd0e2e1a1819b22be0ed466a83b9050e0cc42a0844b17ea0e2a563c19b0dd23fe2561c0a71741274e11590c324723eda4ddc4f91f6e41f42c4868092073eec481497da47e25f23fcc7f912e1252692b89f2926f48ec5184935883e24da1f1c3e30b9e2afa492c2251a311fe63fc8ff712611fe62e7893087c73fdc55f438b95ee0f8c0fb8c6710950e16122836683f3346425f8358814f029c0fc823d1785029e05381f91799029e1c58385014e07e43fc895d11ee10444928d188ff325743fc893522b62ad411589d2926b26ec91d8a288ff31fe44e2438b870a029c0fc838b202e2b0c4a489350f6e24f492d84ff12512b0e5d18b89156a204c580841b09fe41f21c2c1f912ba0e140fc89251577295465889e0870b029c0fc838512ba405c1a1868f24ba19cc5d18abb170a128c1c48363159a153255dcba3202e302c1a18d690b9e2adc96c8faf050e0ed48ef8b8892e70074932492584562782041c083038d1fe649e85ffa47628d2053c68f033630ec2ab80a725621a842ff47cd83361184956905883f341cc0fc475182fa070238bc51318fd17fe8fe807d015e0f2c1d99067071e0fca1c2c673070a36aa1f3c34b1fcd0ade024875083f308f495881f9056e2bb45d48b6b167249348e08b91202a210a15bc2b707ce1f344fa43e783f2249415b83e70bfe1c5c4b9869d074e24cc92689468e2f0f9c0fc8925056e4ac42ff8451246e4b7434e83a70e2e2c643c9c22b083234622ffc9c316e62ddc49d822b0d3a34641d38b0b08362d521f3d2b1056e0f9a1d3c6730a26403a15bc92503f217fc3fc90170ce60e2c3c982b7074e20a215bd017056e405c8e08b4716322ad622892368f271e4c5bb494b823e0d8a3fcc5ff07164ac480b87f8926f131c8ad80ed044a0d9a3fcc82f1f962df22ffc38b124a07e42ff90170ff22b1c56a924d15751fe6339893708a2252c92d84f509f61a0c3fc494ba4062ad249bc67315921e4e34e92ce8bff4ac40fc8ac315b6405c567841f181634622d5c5ab13e90f9e4a889d7045632c452442b7928e13ec92d41f9847a1a3c92e92df17ca4b7c11e846d2562252c6398aed175240541cb8be112ca27ac5c881f9203605f449b8a5c83f3128c18387950f2615242a3861f0bfe0f9c0fc855d2282130c84490d704ae44045d685df056d31ce96f823d15da2594639884292974b7c11e92b10716405c576894b17220e2c1a18ce11085252e4a58c7310554b7e347925d2562249496ecbb912e64b744fc822b196229b296ec3430716405c4288ce1173d4b5607b918c924b19cc96a8924a5b7146c3398af8a5b33ebc2ef861ea5af274494ac22b196228fa492c925252a1efc8e08932a52b4a544928c730fa208ac65887e0a52b4ac449292d7202e4a543df90171f96251a94ac343221607dc41484a3252a406c0be83b503860a1c03782b6a52b157494a52d792a2) (q (ReplayFast.packedGroup 6 0x4441b4496fa51a28f24a8c951157e2b5c27b8ae292a32b4427e84f9156d253e5a68ba109ee2f4a4a4cf7b07ba3c824a0c3bb0fd124b606e80df0cb923fe06d81c2913301ec0e147bb896e14fa3dac1e907ad16ae1e588988aa720bc27f8b228a770c642ee451789fa1ed2206c38f1b510e2e0538491044214ec1c58517081a24b428487ba881b10342d54517844213d429d838b0aa6145c5a38509202a21322d5c4f5094e34b228bc4f516ee26e428490150fa10e2e29d88ff0716145c4b78573128e23ec48789510cd646fa1c5c8ff0a7608842d5838b1282173427e920f1371250627e81f913690e2e1c585cd173d24de3e28509135124264a385010f7d23fe1a1853b0442319c47648f191e213f4280880891e32c4c284882291db23b427e8501101d23b658c87b58a1220a229dc53b0f6a23fc47689fa8f6b029c34f9167044114ee1a182210a761ed45d08c670bff214c27f8b4c869319d42df4221814e1a3c110866306921a9c34d85ff0bee1a3c05386630d4e14442b684970c560cc44cb45ff814e08842ff834891db2d344ba92a317f117fe288868f014e198c353869b090624621a4c9090442198c05383490d4640846ba84a7023a1ce426843498692088448485ff11da31fa3b6c66b14d917fe1a485ff158510362e885cd125d0d262ff82210cc6029c484840d0d4640843b6865b0c9e0d2426984d102260474208900f04a60e5479f88f123423e5449a893712da08ac4f9493788a22754447894e926b066c2a1476d8bfe1a3c1108663081a029c35190211aea047448484a709a224dc2089015126a25cc34d83950ada3c8419892550c4606045fe81431f2a3e6c71082d50eda3b84036848d0e06346249bc67323a924d6254819b1fce0084481440d8bfe24d4484822111fe129c26889fb0822103468c4935814e1a3c8f385f70442120c47b490984421444053490388ca150a480c0ab01520f5a47fc94912d923ce4d1822b124523c649c822b13811e4e141874904f91db693689f28ed717145f645ff8a7608822a9c343023e0d9c4b98ad509a514ee69080a6844314ec8ee82208a77088429d8acd158d14ee29d85530bd30e0462c455384424abc7dd8a6d2336289a29dc2210a760d0c2a983351212471a2a9c5e90a760d0c3238221014e17fc35190210aa61dac7db822b120641f47dd841f11fd1dae918841f0ed641f4478476b956a25f22a9c0a70c8e1a8c81085528bff14ec1a18221158648fc7dd876b121517a629d834304421db42f4453b8bfe088429d8a390f26029c3518665204223cc5da8ae920f914ee2ff8221120224d429d890320fa106c4994935844217fc4808935126e41f420d89d3256924de11085ff120214ec4be8935814e1a8c3329021126a3eec5194901a55e08823b6d23f12f514ee0cd853b076a1db466a48f383364b423fcc2ef07ad1e4e4fa923f12dd17fe11085170bfe1e4a3cdcacf06c117fe3b585ff17711e4e3b592c68bd33eec480451787c6029a110c0a70442191c1a185170bd21a8c81087930ff21e6a249c41f09251e4e4a28b9916a6273c3c98b168ff3066c24b8fdc8f371e6c92c87f912ea41f420f89368ff3253c8e58b568bd3088428b85e88f3727044f988f9156a27522f4c0a707c62e843cd80a707c625022a9c65b014e066c63685532591145e053869f0c9e145a1c5d20f13a10886053822111e60f8c2f487f91766128c1c54997815e0f2c1fb47f9844223cc2f480a707c61fe492d926316111fe64a78b5722b608ac49a89d48bd3088447980a7128a2d4c5cc83e316f611442b98b17083217a48028d1887c7154461d422191e60f8c11089970ff20f8c11080a7137612444a0c94124c62d324e5c971045627da4ddc0a7128a273c2488b9d25462c5a3fcc3e304421fe44cbc79b17311fe61f18ba1014e088433291c31282128c34786a71ab6121c6df81c68a6b05f429943e396aa2e843cd83e30922029a1f1cba10ff22d545d083e3132e128c29a499796aa291c4ea43e387c625d24a0cbb723362c821f1c3e31776128c260841b098603b41b382250dd205f45d692d916910f8e1f18afa91e71aec05345178a2e403a3dac0a7071236a23cdcbb324c62d123b6c0a70aa645c48b5433183260cc229dc5ed014e1a8c0cd8a2d07620ed403e85531a0514d64ba8aff17f214ec5dd84c301da07040be853525b20894115836713f514ee053819b07620ed414382f50a76154c903916a8bff498c5a5453b833601f4057449388362c221c5cb991b4e2dc215cc38107e908f624980ae814f17fc15c823d0716029c5e0853b15b6276452586b5894e49aa29dc5ff057208f41c580a7178248b45bf438b87160ae411e853b202a265c2ffc23d07160ae48f045e58aee179229dc38b057208f429d8b90872303b4269438b847a0ae40538be685730e2c3cd834305720e444ee42b98eda2fbc15c857307161e6c19a865b0d6a2e1215cc76d05720e2c2ff838b12b917fe0fc85fe8edb0e2c3cd834313c10ae615c913107171e6c32d80a707161db43da84f509a6044c8d1884b0a0a2d123dac79b07161ed4479833512130d4c115890891e71ed41c580a712da1db43cd865b18151ed61c5879b0686029c8e389f28edb0e2c3cd834305721db427c894113951db61c591dd05710e2e3cd83350cb62fbc1c587b50716) (ReplayFast.packedGroup 6 0x7c1a6872a8513177c144522185ae0c4a907c4851551470e35391c30a3e0e342b683f9063215540575207807a04a2901d20315ca1ff40f788a2a407480c46981ed1071480e0fb81f30f61477e2f58c94a3bb1a5c16647758bde0b321bcc37d06f201443ba51d582320da28e8c04d04a5153e1c4824706c2193c32c854f0d2e1662202c3870809472e5368023020a0d8a202c5eb048e247c7ec859906ca1014025810500450de61bc837d03b204ca8e4c68d19851cf632d864f09e5152e2a5818b21121cf28e3c32d0d4a4af4317859f0c2a413c17d827d04fe0e348e1c04100c944c62b991310b1946fe19391b18d4a0fda8d1c04d151d46862f7909ca32b13bc275821ea30300a406781ad0172062c8028058a2f3076c8875171818e07a4057516d819e072c0c5516b8aba0744135511d81c2447267fc02919fd39e60a9814d1cf13b260a68ec88987035c06684c2a2cf437c02c515f871a05e28abc149028e383267bccf700b544ee19f83bb06f144c69508225050e0b32888c5ef0d4a0c9c31750f181160b4a83ac1472221402e0438a8a9ad717ac94f4c7b8be646d205bc5f118f501e605b807886d717cc1b5472f82961cba663c06d1ad50a3e3538cc6811f0a3c047500181ea455a7b6c70d0d8a015c002830c9e0f01a483a4ea589221192710c03f203935e6191823f050932e612190a098df012c21b4bdd8a3e134a1f2c30707c92e0e25180f509852ca628f856c96272ca458985031705199e7528e2102923b82192c07b0649189e0568610831317ac0c482470b3207162be8bdc831317ac3138189010e090c8ed41898c4e124431384310bd6247c0c4842d18dd06262f58189197106662be844083130714313900b086217ac48f81890af6164c1ca819901560c6c8004199872a099489d832f04f906260c486270bd6247c2188429004612dc0cc84790a8506262f58599044a071405390f1014e17ac48f82a70cce166431384312016071421480230a4a06ac3309131096619d40c480e3072a35e20c4c4b31ff613cc4719039015201c43a4892d170e0e547838f6d1dc206247c551318c4e10a422046678bd6166411281c5014e199c878cc5113e6425453e4667814e17ac48f8627086207142148667004535e66bc865c8ccf03a4070819102fa149433388e2838b189c2f581c5085a43c20e2c1c50bd632e62cb857d13a7438422041c5838a15ec7e941c58c4e10c42f5891f0852008c08189d3096e06642a18cb90389274e31384310bd6247c21480a7201619848e48023027a12cc08183d100e212144e981c50ab205f40738fd50cba13d4333c6670cfe44c2218c5eb08624a7a805c5eb0cc21a94805869b0b2e12145da46278bd61984313824306461664169865100f6320c24d515b817e02326dfc57d0856165a4bec59f0b3215f421b46278bd6189c4be90e10856456448f89bb0c4e456c870462792fa45642f5891f18de17ac4be9159123e10ac4dd86270a2225f238dc153028e37aa313c5eb123e19842f5897d0c4e36fc34891591f72457c2cf859709ae1964325810b0e35457e4be9159085626ec8adc97d22b2133c65e81c6a2b317ac868c433253d189e2f590d1214209d4139818504ce15ec330869b0c4e0d22868d0d1046e09244be85eb22b231be2cb865718dd45664be914188561102868c31b065e0cb44be85eb0b3e1664219857f04ca434489dc39500ca0a02868d01512f9401684486c092fb17ac868929f0b3e165c2be8651044a46543308c8320be40144be513189c225ea88bc5b90cb943660b6816b050525f64be8fb723010f560f483d4a1a343441248772a1a319842f585990ca21964325894d008e012c0e350c3a416029a832c0c70505417e6288cb1144b28944b74a2d886628b2824c1c70386036c6885047809604a2802cadb00452ba65748afe9ff302ac24d4fcb88ce01c27d7c4e508153e6e011819724f13dee6838e1e9edf0b44169831705513d0614682b4986f154461b4e6d9e8239b41588f6e9e7f417c70390651bad3bf6253926e812b0f7c04a82e293df27bc2e589b89deb0ab41f04ec1885612ac26b4e938cea46c273fc5eb0b3131b60f483b08d870f7c03886c307811eee0cc87ba85430bac150497d92fa31b2705c0a9093536fe24d8d2da09e18ba676d04f093531b65d0907d177502568248095055e0f4a61dc34306c52fbe0ef80e102852fb60f081a8976b070c0e38b7f01b643e40258071151f10040114a7d94fa29fc27e8a8e94fb13e453e4b87970e3a4c6ee814d1cfd2eb619382d292fb25f45bc4b87970a37cc0a98ec0970b051c0a48e0a8d87411c3614b7f80420074836837586ea01c2512d2870a0628925bbc49119792dc617e861496ab3bf41ee8ef489c313844ba4ae995660eec5374adb896e06644814a25942e286c27c8a2495ab0bb42df4ad187fe29b253ec50314f913865fb828d1565136e26d84e1042d2b362cc865906c12b1e2cc86590afa15fc1b38ac38212008a55bc92909f2249a536c345068e008a516c42b1459291e498895b09ee25120c4c39d031128f651e88010a0e2c3251ec50109f2200a51cc05321b128b608f89dc93e74a4c93f91d1170d27767da8367068a008a4e9c191020606fa4ddcfb90046042c269494f929e265e928929092fb2d3420b8ba092f72acc88b89fa92e7))) (q (ReplayFast.packedGroup 6 0x18bc1b888891b0d38060b18d709bff198433187369bef1a5434c8df9184a3f4c0578df18c160c6c3174bb78cc2198c0318c25092a10d24fbc49701da19843318491086a30940f18aa918be07fe24886950cbe15b4677855103663ff445b81ff1b31078e34a86990ada071c0f184f10aea0c6c0ba862f04ee37da29ac0ed0cbe198c3328b17136e12fc07c88b11656071c248806f08ee2c22299c4f501da197c3328535163614cc4db80f9116227dc59541e3815e078c0e04b2b8cbe198c4a749f78cbe1a542b681c10a8a15440be901b164114ce29a8b1b097613d407686610d2a197c33284f70a6627a45e080f911b615b40e085450aa205f480d8ba68a672c6c07686950cbe19942e789f7179e03e4473856d038215142a8817d0a662eda58dc6610cbe198c6ff45358cc2198c29a8e010ba2174c5c6453589ea03b433086630cca12ec27e84f916562c948a78df10a8a15440e0853516352cae07686950cca45cc2e680f9115e2cac2b681c10a8a15440be8533163d380e28485d1103d38063308663161e173458a4dff971e2e742e78b169bfb197c33287cf09fe26da45fc65f0cc619944e7882701e622fa6fdc8bf01ee21c26fcc13f02e537de17b82cc9be7182c3174df18cc21a542b68b249bdf3d6c77183711f1d31ce1c08c72980f0e3c6034deb87763ecc1f08287244d37a603d82d29a5f0eec1f04cf1860244c2660c543228614f265cc22b1fc931b614e83b48ebf00643af4c6b84564252622c5f3049a428257ac243118717cc2cc4765885a134239dc1e318d91c7e010801924690c2e185898a8e2703340e68c6a8aeb00ec8ad450d808a32f220ac375080201c215ccd750a2206a602584d0814317cc65c4013857202840d440078566004c003870921ae1a1c03c822f0aea10542c5447f8be2167a160c0db01be14fa15cc1b30351096e172825a85131a7c28e900e83ff239422888c4836306c466081b3188906c60d881ad189106a672d81ad1cad02860d88ef080eb1a9c1ed855b0cc601bc8e182b91aea133c2b688c3035232d46f3850d023e070c34d847f00ea1cec05083e90e3e1d0a050d1c31aea133c46181a9196a198c353916680eb1a9c3708de7009602d41ed855b07d209a43a18765055617bc160807503fe02840e686ff0512009c38942899bd237c41448df68dff0bf4308407585820aac3a180b50df2435c37f807505ae0b640138e148ecb165424187648dff1bfc35e8743016a434a286d1c31aea133c46181a91bce32d415c83db0ab6198c57a82ab1fae17d4678850d0e7533c605a803100ea1b2c36890e50d1607fc0e480a1039e072c0e6923301b604b41cb8cf11a5e056476a83ab1dcd34be6f78d2f1bd1379e8358159029a3b8257acaf50352230c3538d75099e470c3318de695eb06a44618d75099e0ae48e183db0ab61d0c57a86a707f2470c6ba84cf118606a465a814500961a9c331835f024600748e885950d351d0e3a18159029a3b6a3a1c7431bd5379e65a8eb495eb1c7c39dc73b02b23b2238fc0b503f61c7c36880a10d1607fa3a1c14f1c391cee709814f1bcd1b6e00e81228a1b012c1af85952171080e17c827e835306a405a82b907b6156c10180270e7506a63538d75099e15b42a885551fa60ffc7f68dfd07b6156c15c80b504061be486b86fb0db6429c46184cd238601bc33184b90352070c3a1850d15ea032c08380dd22260dbc32e857b1bea17443d44af580de070c1ff8fed009602d40118af5039a37ca57ac3ff0096008c7f6836f232a085c6f38eb515e937ce099800301aa01d487b9195042e37ec1588df88e8737cc70081cd0e8506a602580db124206a26fec8c31aea133c8e1915f101d378e496812291871a9c6ba84cf0ada230c06c815f1225230e35383f50d4e133c2b681e711852bd601881fb216a01d2461c6a707f20bbc2ee447f88fe14e423146f7804e1dfa15ccd75247e470c0d581af21ee0ae435383db0cc6133c2b681e91d6a3adc81983cb07f21bdc06d90fc8def14ac0f480b50ab6378c9198051039a080437d86f721ba230c2418dfd17fa48343088dff15ea380a185d11b06153ade35384cf0ada06ac33191c3035e43dc91f804b0d36120c0f483d9015612742f587389bc73adc6f184491d7148ce9198e01029a3ada91fc6a70cc6470c0d581af21ee459e75a83f6a17310e400f90b8a1ef069414a4eb58d36120c93142b98d4e48fc15c86a71aea133c2b681e9247e043408c81ab238612e487e81af0ab643dc1ed916724820e0475a5241816a053c92a523f8d4e35d4267804b035e02d48e183db0ab612e4928923f24ae0fdc1fc852b24ca378c75b923924821b12932c6a724ae0fe46ba804b0356036c85c5257a4ae120c349866324c718ac92cc0c9093948fe0d58145132248fa928cd75099e012c0d591c307b6156c25c812f24a2036c8af8122a4a30734097804b035e02d491f916724a2080292bc6a71aea133c2b681af0356470c331903322860a5434d5255a16e494637d86db0a154906355850aa47f06bc0d58145024603649199166a473009c02c523382b2053c6f15167816a380475b8027039a05348b38200a45b02a424e4e79802e48b26eac1e303411c6e73c871b1ba9470e06391c2a463422437c41f184120ab40f8472d9c7a38dc3968e3aa45b007c21c472b8042) (q (ReplayFast.packedGroup 6 0x438a302c0af1a060b5417c82ef1c7638e471e820b0e2a0c3405d87110da618142ef90b91c89116e1fe845a8f1709c471f41398f1604e28f1c44107fe390a38ac5a5030f061c726425d83b201441b88715217625a4875800f04b91c56005800d0e294736035820b20a5470e72680ab091e12347248e4509be391c26f8ffb18fe154424f8529129d46ee100912f828a05340a18e30879f0b5c156830b079e44ba8d2c1591c69465671f82691c6d28f62d28e4a8e1b1c243868bab0d0e3fc409c813306e2000c06a8d011c7e390413b81e11a0638dc0578e3b05de28f471e5173a16e38da8b3c00f0619456e0e782db0dad455603582e1217540de16c82df1c7a40dc71d5133801e095288dce3d222709e471f50fd855a0c3a877c1650301431603590c4a1ab38ec62a8e32a1a711e49064ef18b4a258477850b98b4a340c71d820b17621d5484382ad0d7e38dc8fe84791c862ac46e290b784ee38fa789ce3109e239224b0c001001a25826cbce310a1e365a6cdc2691c7d28f610482ad045a440c89749f38bda3f7240ec9f3147a4a7428485031039353642587e71a9a1f7a0ffc5ef064607fa009c0131b352bce1ee8f1294c72bcc55383bb14c52a8e52e8aed07762a8a85ac4e509ba1972835c4eb09de086a4a0c7e112821ff2763d12b05093af67908e0702a23af273bc15102ae056473b4e5381724352727ce4f05620ab47294e4f9c9e0abc763503f95ae228407c89a2a04b21cc41450019a2a017463a4ff389ce05246544fe5809604aa778c2e71fe53b9e02e8bfe9dc311f48fe4edb808e37fa76ac3b503c20eba764c7ab117603dc4364873a376478c4394eb981ce068275bca3f152a0eec56c4365959e0d9275ac4a710f93a6e2f582471599395e90990a09c3b0eec6a34e19848e4af231ac0f30c69384e2f990249c230a349504e0f85620abc74d4dfd864618ba6fcc69d1b61372e78d814d1dbd37260a48ea29b8f37246fc8dc7055a372a6fcc2af056238426f8ce370b12390a6eac1af03f937266e48e0f056638625dbc6730a9926ce87382d2926f08fc4b941778bde330a09ec107027a14540bb48bf885a43bc05b479f803e12d41cdc5431baa14f2060c0c101150cf62bf823b016d07fe11f82cc81df0cf4077835483c744cc1cd40618cc2199403089af0b8626c2030c6610cca17442e589e280bb01840ff805d097e078c07b91eb0cbe19844208ff510951aae23e80c30939078e6fe866509fa14043e0406180ba198c414806100ba03b40aa8157176d018602e86630cbe01840f186ab01f24552355c1e30cca197c800879e83c7197c332850101ee03d4438406180ba198c33288bf03c6018449b41e3917e198c3d385091149018602e88bf0cc607fc0798d8b0fad017602e80611bfe0174030806303c605140ff84f51c2609e413b81631b46359c67e8d1b197602f406690750dce429c2d1849d21ae1cd437d855b08da01e43a790b718d206ac04480630c7e1a64322827902c6359c1668cfd09e60f746c981e91a0501764d98df903fe0174285c4451b4501764d98df903c637c40a281ff0cc2197c33186990cca017436286ab1b4612fc58b89a9161e142c2ad8fe51972127c112892701920f0a70ac20705b20c326fcc1e31be2198c3308435090a03b40e384f502e611e423681450d2a19142788df90ada14f424f91cd016206c402b86c10d8a435c3458077189245ac6324e1383fe35fa6f8c1ff1be10836242820c9be300a461a4b2b8cc2197c33289e901f2236a4d9c1ff186914ce927867c83c714cc59584f50d2a22b405781e30ad922b634a85550ad9078e2998df103fe2cac27a80ed0cbe384c30581e3115a23a432f86630cca27ec07c8ba083c715442aa81c1207e12440f18172915b198433188ad136649845c849b38cc2198c33284bf09fa03e48a78ff5136522b633086630cca385425f84fd229e3fd44564e158cc62302709c69506361a643174df189ea37c42998b2b0c8e1a5434c83af1c26155405790672349384e34a856c9c07065429e4df189ea14cc6f8869503d215b26f8c53309ea1a542b68b2b0d2a1a6444485a70c5d14ce0ff86630cbe2cac27a80ed08aa33f44a88df10c7e1a5434c8645015e14cc09f8d670c5e13cc1ee88891b2537c634a86990636359c31783dd1be138068878cba9be30bf46c94b2b892e2caa4fbc6650cbe198c6288661148e08ac5c791b3178107fe0ff8b2a8a6b2c3c2e18b108a6704fc6fc827902e907fe29a853309ea07fc22189f683ff14d40ff853309ea198434a86630d3227dc25f8b0f0b862c442b685551be22ff24fbc6610cc6124421a8d71071a185c07686950d3215b467784f102e632bc13c90750c5e356437687290d7a1bc46c3453583fe198c29a8a3d03fe14d407686630cca27dc25f8801135205540ab80f3114a2ede0e390e7181127de29986610cc6124421a89f702aa33ba4fbc1ff0cc619842998491086a14d427a80ed0d2a197c33287c1100203e407d915512de309402e86bf213215b467784f120ea32ba4b7d0e7038d14d6330866309fa380a0ffc53309ea198432f86630a6a1124221896f13e6124421a8c2521ce317c07681c703fd25be27a89f7176e25ba6fbc0410e6d25be27a80ed0c7e1a5432f86630d3219146fb80611bfe38042798175195e09c413c896f1a56) (ReplayFast.packedGroup 6 0x1c9209bc0e51c62183c00f8017000a11042d081371b8a1b4c0638e3500ca07341318145027238e209bc39d1c7a007c259844101ca38c4065813709be39240ed813b1fe247ac30085a101ca38c43078c3f187a3db471c85bd0b76039c7268e33091e3c1a09bc39d1c7a180400f84b31fda039472384f30a1e04dc7f886c50eb2392a09bc0e51c62032c26f850f026d0ede4b08706873b039471880cb003e0e7417682ef05d638e47208e3b088216844e390631f390e7600285dc83ab438c71c418f86e20952072c60f0196007c0708e3300d203940ea818f1c9a0bc417e82f705f638f47208e3b1c7218041ce805309e2392469f8e45209a122c83f418f81ca185471e82eb05da38ec71c818f0e120edc2d08bb0876f039430a8e3d05da38e40708e3305de39041758e3b073a038c1db8e4b0b4a2a9a0c7c0e11c66039430a8e3d05de39041758e3b073a0bb471c820b03aa183c065801f1756422414b818f0bbe1cfa30ac6151c72039400f82630881185630081d501c238cc03484f11c92123c30a8dc5147a180484191728c2b075430a8e4b09ce1bd62248e468c2b427c72541d581c2185471940e59c6a0394726871501c238cc0e5870f1c72014c0708e3300d2183c00280af0162063437a89691c8a075472080cb003e227c1ec496981ca39342468005015e02c40ea8e410e1e38e402980e11c6601a4071860f01963ffc1ec8e49072e075c83f904c81cb075472080e501c630fc61e85b716e118560e58e3483cf079c6e241d583aa03940718c3f187a16dc30a473f8a4e11ac72246158c2a07521e2c0050789075600283c503aa1c4600f844083ab168472680e11c6607541dc870f1c72038c307801d0e2238ec862871581c603842478fff1c911c461d882a88e1f0394071801d187e30f413285bd8b6a16f432e46d3818e02ba307c6d30c1e393416e87148c1f1b4c16a801d000a02bc38782a91c760b5c71e85bb065e183a387c2d50da6007c00b801d187e30f482c84b304ca1c362d991168da738e4366c005206d184e17880ae8b6302e40ac805886170dc48a6825a845f006c0324219858a127a002c2191c7a00148898dc4843300146e28e4b061608bc2d886191c9a1b3410c8e3905b238fc10c8e39015a09dc71b8207061a168430946cd828a086471c82d9039202a471f81630e1a38c2117c0a9043238e416c8e4b000a3714056818100ca1d246f880190036009471b8207227e0c343848687045e0aac15682a31c750c2e0028dc5043238e416c8e4b0152185c85b8e370616081c2d8818100ca37c495d801b100a1b3439090eb227e0c32366ce35017a086471c82d90de20c4c72081ed03c206fc45445b1843238e40028dc5216e38dc103830104fa38d405e82d900a60724054814502c638c42d887210de239040f081e91c66392403490bb0e1a122c1868e450b4233222d8c2191c720b6485390eb04aa0dc472081e10e7d0c2e30b8301000a371410c827d061616c495e8fd28617392c6f8830a8b630604020816f07fe4582185c2191c7238dc103830104fa00146e28e35017a0b6472580a91c8600e42218e4702de019400d84410b420c34384871121d61a1c366872104621754189834f0cee0f6c1ca42df9fe21b92002ce4b000a079e05c8e3480b718a424f4005843238e40f38e4919ce072402d8e4500da00148d282df1c8234e4875923305ca0dc412a800f12d10b7e0f28e35029a38c2002c05b1c8a01b410c8e3903ce392467381c9187e30f43698e4d2256391c18591831316015c7218e37004a00141ff8fd30cea13742d085b10cba1c3c829905905be38f415d8e3a861701b410c8e3900a6072405486bf0d8a437484c809f1a761a2c69c82df05b2390471e81e503c20c2c3148e351c6238cc24f8d010a5a156c0c78fb3040144ae10c8e3903ce392422490610d7e437484c8d392256390239fce331a021cfa84fc2e71de1016e20382191c72079c0568c3f187a33247f685a121a6390c016844700b61afc8438bb11c763fec69f84af033a3a9610f82a899cf02a404c81e71c92122c722840719ce111c72184791c163a9424e4ce78132079c72492130d7e122c722840720c2016c8d28025005a390c23c8ce71c15079e10c8e390392079c0f48e31213e3902909d087013e426405282191c72484c2d08bb1061a38ec102800f246a38c43728e34a46b072405681df03ce38cc724848b1c8a101c154889f88d60e5c44f5213a132026410c8e39039248d472092131c92079c718909fa13e38d291ac1e503c238d47188d010dc9484e2458cc91c89086671a9213043205348d2923389ce38c2300c0bd1c69086671f82710432180484c912b839207940f08e311a0204ca300c6bf0c02484a85cc2dd217118067258715015a02ec830898b089238dc723912b0b76393427386011c610c2e0f281e11c6a0c2c71851a5a34a391a906c48f09be3922300d20d1c6a18040a692138f163712906c78b1b8a08648f5c14d1c69086610c8e348e2b438c71e46018f1607a4724848f03c238cc6e280b90e2a3c1a10cd0e304310c2e3008e32843302b471e8dc51c820f7416d80b91b3638dc18582ab055a38ec10c82a2a1c709b471f50b98c320c4a38acdc5012e0ba416e8e411c7a07940f08e351c6234040a68267214a38da369c04f05ce169438786d7000a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19641b34397885e135a190c32104fd0dce2fa82d285eb13f434042f3803e006c09140a5814a399c73082ad1cc90bb633382ed1cf6055c6f642ed82a2052c6eb42df8bde17d424e42938192127a12ecde71d79096e25387648497145463f42118be616720f8c6a51ab5079e169841112490776125812106cd075634b8187a116122209dc68f182d04de05e81f081cb0dc41b9906304b502960528f6b05623cea052c2b3055e3ce204cc1e1037d023e17886290665003623e91691979002e59a8b3d167e2d22002c047151d000e24090ca8003000471c90e3000638f2000c6cd0001000e00082d71c760b7472682d91f7e38e2000c001011e002c7228e35030e38c46e280051c72000c35f9099210e33242d091670dc9002e0c38e31011e12342458098800738d40028e39030e38c40478dc5029a02940588057001a000c7218fd30b420b7c7b64005a32a061c718808f1b8a05340728e3d014a02c4055800513161afc36390e50d7a04dc71d915d0016390209bc6c70d7a039471e80a501623efc7268e4b0c3242e437883db026d039606480a4813302647264001830e38c40478dc523d60002012c34306cd002e10483ce8003002c0008e39004a01ac0348e3b1c660eac8914001830e38c40478dc523d6061c71880a50162023c6e2804f01ca0f6c00086bf0d8a1a2c71a81cd1ca61b5c03481b880030294058808f1b8a015c0ee800103a9039600581871c62039409d81d483bb061c09d8e3083ab075471e81871c62023c51c8dc483ab002c71f83e9004a0396035806921a900960c38e31014a38d40e680b1011e371402790ce80170294058808f1b8a013c0c38e311c82076400590bb21d6429c0128e3906e2063c00789c6804b061c7188e4103b2023c6e2804f014a02c400586d70d7e003472181d5004a00ac71b821101ca0ffc01141d5830e38c472081d9011e371402780a50162002c072800503ce2162006c08f1b8a00b40ea400b9c82061c7188001001a002c71b81d50d7e421c0c78d9b1c71075605280b1011e3714072800503ce015a005ce35011e371400581871c620294058814d2149061e05280c909ce391c0478dc5030e1124725418789ce023c6e28e3d078a1bec2788e4909ce391c71e808f1b8a02940588e3502b207442ae820107b60f7409bc9011c81029605281d5052638e416c808f1b8a18040278005026e392c05782f71c7601ac0c390bb218a43742d08ab123c5061e09b8005015e0bf40c341379c9604dc7228e4d014a07541498e3905b2023c6e28601009e001430c85a50c0a331c0c3ce4103b2077478941379992168414981d51c9a04dc72080a51c720b640478dc50c02097471884e709e2391c72481dd1c9611247784137814a023c6e280050c0a392a052c1d5052638e416c808f1b8a180400280a5026e0e5c2878e411a0638ec0c382ed1c9a3f4c721802d00ae1afc72590870b4a2ec2176c005030e470c0574187830e39240ea82931c720b64300808f1b8a029409b8397111239020c3c1d5052638e416c8601011e37140528137072e3904002848f030d04de0528e3103aa023c6e28005241a393405781371c69029607280050286028c0478dc503aa18040a284e709e2391c724848f1c9a392c2248855078a390437d80a51c69026604c8e4885270bd41798e3b05f639340ea8601011e371472586191b3638dc14982ed0bbe1c8472290dd21a62ac472142f5800a02ba176c2d721f907560ea8e3c82ff12740bf849e83ab075472541e7a25e38d20eac1d503ce00142d286131c99079e17a8e4d011e3714002839d1c720b9c83380af1c76079c177806b1762390487590870d7e13ac830814505da38c428781d906e248341db44eb811e37142248e4709be483469c8e48873b001422642f5800a2a320f8c2dd2175023e88d90b7011e39340638005015e38dc1ce8e4b0c320b543008e350b4a081c186875521d60ab43908e3b0de20bd4720408f818e00140578601060238d407282fb05ee0bf471c8e3b1c820f7485b8e3704fa1cb40f8808f06e238c40b1814289672bf41f843c58c02039400290dd20c205140a1850e872f38c40ec8d9685db039400281428273074469d40a58aba0f741004099800a2a3471e8e351b8a026471c8137187e30f42dd906b04c9026609b814d0132028c05280e5000a43a4720872907b20f6c1cb81391a0238cc176855b17fa46ec3a9868b0b423db2176c0a32072149c89486e4827300140578c3f187a0ea427585b7209d04de17d82fd1c7243a472040e985da0992072c0e51c6201443078c3f187a1c442d08139026e38e42dd8e4d1c9603a4719806903a60f1457786b721c638f430c8606878b1c4409b8e3904c60f12074c0e701d216f209bc0e51c6204dc09dc1cd1c6904de0728e31026e0dc4720860f0e22168409c84b3000a04ec2ee8e3c82770394718813b1b8a1c442d0860f0196180471a814d0e823db2259c2ef05ea38f471d8601218904ee09b80e51c6212cc0028711027203947188e35039a1b4c2d082ef04c60bd471e8e391c7618048e641398272371409b80e51c6204ec259ce4106e20e763c58e38827704e46e28711000a031c05782fd238504e60728e3123d604e404c80a30e2216840728e310c1e032c83081331fe23db471c85bb1c9a392c90686f48273028c0728e310196) (ReplayFast.packedGroup 6 0x134818512f823e30ea829c34320a544ae6278a1a9e2f1cac21c47438e863c5a828c26120a12e1608984d719422e140238438a2530a0488b827ca2370a0413e8041222f0314032511383c248b424381c2998f07840e04537998e044c28f856d0a6e0702881c74106cd3596592914f1ac92cde2638b370b1d43f685f82208fff107c3ff50eb810a0b42874c343070e336a871cd7d01da32821d0cbd907150d061a083a0a1ab362c51250cfa1aa433a625c41f189644e2543c5010d0129f653e8a86a1ab46cc59250cf9f762872865c665079d43261158968a18b0e0418f83f88ea31d4488150b98cca3f0a678c5f5010e0b4230eccf10c3942de625867c87430cfc1dd866b22763eec1bd850107411d662f787589d0f0244743804309ad2cde11280ed0049124e58b8493166d200e0f98802a15b145465550a5820a1e6a84fc42709a12b0e08d8ac2959b09342f98acc87070e0c63b50978be22cd2841c5ed182d418e35383f89edf418c1b34c23823e3dbc61141f18bda07c283fc14d028e2ffa83bc11f09ad41be3518cfe8a3b0a2428e864d09a541ae293818aa0c7196c26b50618be6305a829c23f18453bd61dd8ef51f65413607b918a82e714540b95037810e0dca812c11f09ae196c1b1501d8bd63f6230dc5fb0c354016025929699b3145466c4fff965a173c5e74f9d8e123e9266cc11919b23dbe32d84d29ed7198c49684cd1bcd3cbe89182ca9e131a6434a862e97e7448c1664aaf9e5e3c240d68eae91032abc2e78a86853322045ef829917e53cee34a83f89e3310ec21b8eff8be24282733cf191cce06bc77f4f399f72135a76bce4309a9282676f83dd1dad12de25b84b5004507d61b881f505b628243904f219c6e40144d64dc99b92387a789cfe906913ae60f083a91d712ac605d906f1561228e054849e9127228c4494c43832a310a494c4fd09f224a2783c4af09e5383e70780009dfb0f44778d05919a93b1602c8ec50d7d2716722879f14d926b601480b902a6015a4d4c06b05ae42ea3e3c65b095612b45678c228f8b0bcc8ba40b78eca195c05b47c18f8226a44d689c48f831f043e384f70f8926a628284fb135101e603c90ad21913b2610f82ca9d8f02844c04ec5a13241d26e7c24306464aec4c7c20d05a523060a78dce90e721cc81288c101e627424c6c98f09fa263275ec01f003604aa73dc2332311228e73d88a29bf7236c2e788e6939f129c7ea84d08f9f1f3c6fd80f501e6273a3e7c8270f5e03e43e74e4b8a22392a75ac65906910c2e1dd875683b307641854e7b8776221a732c41709ee131c2b281b308ed398619c8d94933b3a5c8ab8ec290d7276443581f31339394e73c84d69ca3270407988b69c9f2f3c8cf88e69c9b23644f38b8d23fe2f8a725c5510ad9392632786470caa196c75243a18eae0e843a290631761391e32c864f0caa196c10f912300be16fa722c0e7034d390e0838117004537560e58dd48f17072c3c5418f85ca063a720c6631d691e7e230879e9c7f17ac8e3438b8b0e0e2a110c5870441016e064805a9c7b1a9c2b646678d4a199a582c393160938ee0b58704811f03240474095a10a025249bc387126d22b628c88ac9c7302cc91c4775864e1dd271bc1ad22d92eb62f78bac8573129c15c4e358d1a3fec37f8070841b030c1064e338cc63bf2397c0cd0e5d38c62f78f6e9bfb147c1474b858226071a0a5c14b17091b0e34786c29be33b1c1414ded894e405429e81a29bcf012480e4dd5816a37526ebc16922f5282685390eb2266282260fc0410302483c24290cd048610e421a8403183d37360f08d0287db0fb434d4dcb8a7211aa6e2cffd186e126a6d0c11d02161f726cdc1190495365e2e18b3a9abb144c4c54d3f87a23e3a69dc5ef182d34e65ec80a69a0317c42168dbf20f2195c2bf84d71306467267fc6611b41339e28e84d2998f147c60f4c838bea305a3a8c0ed0ea130fe2bd80b68c43173c3104c3d8ce2403a291c523072617825ecc5f520652eae330907696e317bc7eb4b598cc6320a5a4c41119d52cfe2f9831f23f12cf651c8fb1075d1c265f88bf90bf62fda0fdcdcb1c3d03be033804f0166425a003c20700a60acc01880670e12001c86b86870ca607ec077822c966b1a9c6ad47538ea6393c7284aefa1a62812553c51b0a9928f67878ecd029a385a51cc2f904c927ce0f083d6938f14742f0498b894e31fc268897380961ce24b4cb590b19258620d84c6924b0c748d8489f961e140440245cd8b9e17345a64897829a053c6e64859839a07f23e5c1550e9d1e2e0a991808ed703cc07b88968eb31a746fe4755809647bc21d475380de393c76282b31da11d0600c801d02491cfe00e8021255245fc21d472d823604243ee472980961f92392c35f1a211c56764871501ea03e43e54715904203cc4e447118d4e40ca387c3bb15811c1e0678cfe88b3122c22c46f58386010c0e046d781be4792369c3870d9b04641b2c4d30cb612ac25683648d6f0bfc5b883ae843b1a7410e46678bde47da30cc719049a084230ac0db0345184e021921c8c1f010c04546078cd6289a302d2031e41002e0058bd90c0a17442e58bd68c0b2f645f1858717b21daa300c021054d177e0b5917a8a1f1a746ae44eb8bde27ca240c38712e50f3e2f68c82878b17bc12091da876f046c012439d8b36)) (q (ReplayFast.packedGroup 6 0x174452e88bd0a061ad44ec47c589521f142a149438a0614242e89015106122f67dd88258ba229722e6c5cd014226144128b18914b207433f48258b9a261445285d3139a091c51d866b128622f424091ed104922f62e98247214217c45a8857b1326104467588bc939b261445285d31476273491485cd114a26142e98943133e428420885f116a233ac45e90cb13ff0ffc6374985930a17341238c67130a17344cf84111dfe4a942808387101d1f8e53f87e313fd3bfe77f85cca2ff03d40004fcd968626fc952844b08a2474c5028b1e98cf26142e682470b9a13f46334eff933e0d841b4804b15a1386631383d89aab091c77f4985930a26e42e689851aaa289c19b8cb106aa089407690cb133d35564dc86fd044a267c2089201116526166aa88a50ba613f44c24d5589fa17347db822518cd1bf637e8cb110ed319e493899e914b22942e692bd21c201344cb84910ee522962e692bd048e173495e88a5044a4942452c5cd1c32173495e822521c2013433b818918ce2294248843707fe4382452c4fd0cee229437e8c5098cf1734870892788224a9242fc66518ce044424086551aa9173633b8fcd22fe217c8ce850109fa465493d85cc90bf45fc3328fcd124e08fc42f8b390ba62f942f7832303fe0b4c873827f04c2448c8968343004a010c36b85bca4ff17442e98be4a4f7199411f90e9070e07fc7238360a2ff249c8ce919f232a45fc9248a5ca2ff17449248a26924f3f3433b919d124e253c27e85cd00ea17bc19186a30d1e18bc3058497217e22b40574fcda2fe46748ca850123c217447e68a26a4e32b3c012524b8156098c3c9517fa2fe19dc91f80750ba229749218b90a47f0e1c332868f0686117c61d8235048a04143ee887ca2ff46748cf892703f313f459c8b4703f224ca493c85f23c1227e40f889e90af285c91d892713ca215a40fc50909fa207a552c7dd0b7d285e4bb8877143a285c92588fc950b2a942e58a84934326642e989a0a2a319842c9923e925f172c2e3892e90174544405493f924e172c49f47f788521fda7bac92d02493da60228049038d2bce7ba8af31ed127b62f8917e936b26d42e3927a936b26d42e589ec873b091c1ce459b8b36134425584ad24c149be25b853ca4db0c7c83152658be63f5a930c249046e008a92bd0a1123e0924011488b9f722f721fac3f5111615b22cdc59b0cae13421cec59b073a15f42bf918097bb390c5ee486791de269c6758866a36736fc33085970cae194432591b2a3d747ac038525589e607a447152519f6e274290acb2711562c4490a89b0a48313f494d523f89921972915d22b059d3b5e6df85970cae15fc76b52398b3e16642198718a46f1a9467f507980461c642149078a2ff167c214917ea46b36fc2168c9d0b2e15fc72152338a2a096a29bc6630d46044c28f853709b24894865d0cd038d2f5634790ca956b48dc55a844b140a2c721c8c669236e18f41aa84f509420e42448c5d111212e965d28bd4a43b169c13f5213802e0232907c6a507f1483659c91f98b962f6a6f9c4a919810c76352831d1be602ba8f9c047038d47ae8588094a3cb06a401151e3853a0b328edc6570b0247362699181824246028e3d1c709a613442138e42a38f12ac7dc8e43085e13628b7c6570b0206a48b751c38572470a0d4c1a909a5470e21c8918a377060413f51b39bce135a8d2c04d254d467e4dc85d113d5467658c85d11721465642185d1101d2efe2548bbea313036c0d35181821a008a8bac6570b7d2efe331868d24d21d32592cb250ba62efa8b9c511131521f636b887c896312c45625085848a1ba461d8dfd81b604926cac081087131ce1c6852492270e34147488f871a418a3abc3430702336a389c38d1bf90e0e0a38712861717bc60b8093205e0c2484286f500ca22240438467001106d603a8b4c8307144448c4075944e19ac8b3830b06822a241c18075165e19fc2838455101d01d64598a890a2235d40c1891901da06d403a81b8870719ac4478b19067e22cc59c89130a02203c3ab83b9070636444dc491391662c6448983b918e626e48d3841f09222c2a489c7571165229e2a88f068eaf060c3ab430b86821c3c5138a8911662b041859013165d0c2e560830b1165229645388a486170c2c0c1c17d030630dc59143418682365448987cc996b286c2839172922745d4597488f929e19fa1a0c34122ce3654352853716722d1c40786a50bd226e46ba85111232042c71e84110302244c4478cb51a7624ca8b6c5111c7936561a0916722da2a2458c8455101e0cfc2f48d95137145b61a0916713fe11548b685e912ed35560e390bf079e14321a0ca271aaa0d023f1cfc90fc535566aa8b2f1f7645d628391f29aab2a246908d751aaa26e21a0ca2715122ce458c8341158145ce80a87d2a2db285c73087d2a2d31a9c1fb4d5581da35528b3cb4d126f17343034325870224dc72c823f063e431408d82850d2e0c9403245cd967217345a546078c0e19f2387d161141645843878a70a2c32a241dd8a268f8b1f14232515d843e0a9a611c66321fa13d4611514f936248ec495514d9a76029a369c51f0da544f620880ed227944fe2538ac481d703ac1cb80229ccf0c1c733513b8156127289cc3151b5d44ce05582fb00ca09fa895cbed07ed40c689587d29847047c61184d909a6) (q (ReplayFast.packedGroup 6 0x209419b8b410b8e2d0c1f19299163d07e63b48679014e1734347820b0d4633fc29a87690d1e19e405386a319fe07e43f146fd943e453c5984679841627bc2e6820b0cf2219c41289e5115d19e62e687e30cf22c6437e8a1710ae279445447e38b9a082c3f191b713611f8e2e6820b12ca1da4347820b0fc6029c11086a319fe48323f1c5cd041646dc50f8b1113ca22aa2e6c769041617442e985cb0b9a13f42218503171624fc5ca8b810cc217ac24890c3169e33ac45d45cd8b96082c2e692468f6f326c4ed45cd841617342e985cb0edb3eec53045cd8b9617443b4868f041617343518cff0ed917362e58769041617347dd8a368b9b3eec05385cc8ed3082c3f187b71026233c4fa89b5136223bc4c68491051a269c3b4844b08a228144d548cf89ea082c33b89a110ce254441285011016244c4e485c7125e2d0c4678abc93932cec49588cf157122be45585c7115d268633c867700ea062458c86fd8dfa089495d8e7f082215bc8c584bb06a218f24b2cfbb10cd204e3db881292a32a142e38a8290cf287c2e38a228f6f082c2e985cb0f6e13f428489c9127e2a4451b8b9517262084467845515a51f8e10586770fc6219c55b8c51144a29f440e8b13119e254422a882523a613e42e38b26919f0cdc70e48678fc6204e7dd8812904b2c442e38b149027082c8db8a1e8fc7082c2e592410f6f172c10587b7248e172c2e9820b1f7628dc5308fb7254a089420892ba8f6f172c2e8876d9f76295a2e6d1ff10fd082e3db876d0b9a082c33b8c4500ea0d0c0ee868f047e1f367da831c8f6f1db405087b68483090424d47b78b9a082c3b68a270cee24dc03a87cd0f6e25923e6c20b0eda19dc49b85ef0b9a01d43478b5910261ede11288248edb082c2e686770eda24dc3db87cd048e28b23e6c5cd04161db43e6886713ba19dc49b8a7f106a1c3a3e6c20b0eda219c3db80a70b9a129c80a87e30f9a49ac4fa88ef21b626823e6ca0b196a40c23dbc7cd04161db433b85cd126e205c3db866b0cfe13d410586770eda24dc2e68a9b119d277610589dd13712a6e347857b0cea129c720900718020d2c219842b004529fe47e8a230d92282a516ca2d133d219e105876d14fe19ac43385cd0cee24dc40b857b0cfe13d42cd8433085612744dd8a7904c20d2253fc20b144d28ee228847290cf173410586770eda24dc4ac87cd84161db42e687cd0cd619dc49b867f09ea166c105876d0b9a19dc49b88170822219c4eec6b50b9925de21590068f9b173410586770eda24dc40b87b7944223f443b8a1500e611cc675844b08a2104450c8ca50952150c076817d03711db63b692bd048e19dc3b681890416173440b92bd044a438420887b7196226e23dbc8fd10ee33ac50a476d8f6e17343b684f5092245bc105867700ea1a3c3e683431c811f361058b390b9a082c3e68a1d12ee23f24e6cd7505e6470a4bbcc2712ed1ede105867700ea1a3c2e6876d09ea1edc59c89cd13b30d0c720858323b5273610587cd926648ec8cf47b78cee01d450e88fd1436141c25387d32022302c4bb476d8f9a082e10585cd0ba2174c3db876d09ea14245f288510b3610ac40b857b1aea390c130834914f21272467c57b048e0e74219842b13ba29b48c0826104463f141a448358af619d4253851105722464215928e902f15ec40b47b78f6e02843db85cd0af6205c10585d30eda110c2848503119e20d24c5c247145a0e72240c247090125661ce8c8b205210ac1a291808edb082c2e9876d0cfd233e4ac8b5f202a33ac46747b78416174459285d323262962105c5cd0f6e082c35185ef064618bc3058497015e26162aa8c2a84171edc050820a8483030c167420b8f6e082c11f87b7041617347da82410d1e0d0c0ee831d8cc644fa120c7b7041617bc19181ff24f60b4c89190e704fd082e18e87b70416173433a8965048208cc253868f0646198c33b843f1cf641648dc824b072a261421c8e0b09ae036c66a4985892a16d43c94965864617bc33b82cd05a60a744b2851507a6262a4b2c39521ce0a12412ccb1233d0c762e887b704160c8c2f785cd0cee0c7411291e10a06276484a8a9a87a714548e3424b9c86092a18ec2cd224609f413f8395061705bc0b48c7e84171edc35285cd0cc648943db85cd10260c9c35286670ba2129c21f846b041634ec5c2807106162ea2105c7b718b244443058269064e1a942e683db0bde08cc13b824105520b3c061808b063a420c1e983c707be082c1cf870a90271dd45d680c3093647ec042912323511ede2e688250f6e204c87084330bd636fc95e857b0cea129c6ba8f6b251e0f4420a48138b9a1edc41285eb257a19dc0c486630e22347433185eb0e221a8c8708dbf257a15ec33a8d751856392c8ef8f6b231215543058655226e10523dbc82521c210442e6857b102e19dc0c48965130a142428187b7102633ac46949859f7620942e690e1082215ec40b8677031226124b2c96510492616519888719d6243a4b2c5cd257a129c28a84d30bd636fc0839260904b173441288bd09ea12444a1c43f2385209641285cd11bb250c45e48258b9a20944b285d10da623724b2c8250ba225944e688bc92cb366c2e648dd917a110c284849112ca1ea2412c985104a17442488fbb088623744b2c5d112ca33ac5b549cd8a12140c41849858b9a) (ReplayFast.packedGroup 6 0xd040fc85f306d62b3457a8fd9070e19642be84111016328c0769181104a140426341f984160bfc1a080610cee002c0fc84811016262c412850112c907e617f8341041622bc0fc85c7125e0bfc1a0820b00c20e7458380731686219c33b800b048e101455e90db12a2117c012838701da202c0f681ba880b0d04030820b0cee0bfc005902912b219644128b5d1f990e7633b800b048e0e462f881990b3107e60fc834184160bfc33b800b00c2174c2e58a6106822b341c3839c8683082c17f85d30b962984030867700160d04240839c8683174c17f85cb0416259c5308677001601844708391178a0d045ca86d3073b347c42243418ba60bfc2e5820b00c219dc005834116da13f495943918ba6172c1a08b6d1cca33ac5ca841107390d062e985cb14c2091c23f842d24862e5217fc0610cca082c33b83e305fe0e442028341031201d442f85c30d1e19dc0c48b31100e308c110850116210d061c882ff041601841f18677014e1ad41a044058cee17b4861818906810e46105806105fe0e4429b85eb123e091c73f86570afa196420284730cd23f6431a9181160118d62be865918de0d9a239ca1f100e3eec28084f5239a2c421c8c49100c214dc31a82ff041619dc1c88669048e39fc32c84728723287c1c88b268a6f0bfc105806107c614dc33c86b70ed21a8c2e1867700ea0d0c598892b16062ad45888fbb09ea24646ba898515de1d7c30a8fe68ed319e433b80750b862cc45938b030ae63f2440390111622107c27c8b368d6f018417f867700ea082c33c84910d6e170e2e1920c8d6f2c9c7e4880720220e466a88b1085ff082c03083e305fe0e4435ac5eb048e2b1c73f865904a10e462e8820b0b9601841f18a5705fe0e4442f86b687c717bc0ff823f06463ec4169827f04fa0e1c87342ff87c6018435a82ff0bd636fc48f91811ae91ad61f180610722091c2f58fb5247118d62f6842d193a4aec08691b287c7172c030820b07c617ac1238fd91cfe104432c84050d6a18d237ec07322fd1ad627e8509104118d633f92a525150f8e31a83e30b9617441058b8b11aa257c5b2841716ca26fc2258a05174918d610583e30c6a01841238e7f0cb219dc202881d0b963eec51b887f1456399452646358b9617445c588d516ca399444843e389220f8c33585ed0722018433b8431123e41e41a38473880a22921f1c5ed0722172c030820b0cee289451b89271fb10e462e585d1041618d2030c06107c60e4410588670d6a26d21c8c391041627ba1c8c3e300c2082c33b8473031214dc33c8337168215dc1c84679943a170c50f447388e617341f1820b1682166e2e18b388a6f082c6cb8b3288e711cc2cd820b1962066442d447387c611cc030859b0bd636fc29b86690cc6288447e8877142a456448f80730122008c7dc86790d462f743e980f30002036c3e28a1908d21144630869a8cf317ac48f83e3142a28840308dbf143619fc27a85070fa6390c8568ed70cf22862239c59b0a6e19a4239459b8a6e170c1f180611666287419b8dc3094249aa29bc3e300c2082c50f8b3b125622ac19b86fd0bd614dc581859b09ea0d5407680f31956201c58e8ed70cf3114420889be8b370f8c1058fbb143d14de10583e30dfa287c335847287c7082c33b85d10b960f8c4da89e3031217442e589e30b9a172c43688f50a6e26f4039859b088611da2cdc5cb248d14de2e589810cd612443db43e38b96174c030820b07c6298433585370cfe142480a88448a6f082c2e585d307c629842e88bd700c214dc57a865724d514de10585cb0ba60f8c47085d117ae01844b3853709ea110c2cd8ceb085a2db229bc5d30b960f8c105876c87c70f8c33b818907c6018433c85370b9617441058a570d6f347c41d467980c20f8c10588dd0bd636fc8688d010cf213d448f89ba8cf343446df85cb123e008c0858adb1e7210447dd8a5f14562d9c52143e380c20f8c2e685cb0ba2082c35a8a568c6b295c8c9889087c7018410582ff0bd60f8c248863521a236fc2e584430a12247c7dc8bdd0f56205467587b88c6b082c03082ff07c63eec2f590d11b7e172c43f891f1f722f743ed85090c690f8e17f85cb00c2082c1f1866b08e619e42218503119625546758b5a8cf3018417f820b1f760f8a239c85d00c10f8e2f58dbf0b9621fc5268a5f120e140c8ac891f0c6a008c3ed8107246a28ac0398ceb08e610442288ca514850bfe2e585d10416257c52b88d50cd6326c44888bd088612446758b6480c30f8c03081f90b8e2d2a0fcc20b168101861f18061041619dc0fc867905fe2c442e18189161d19e62f7820b0cee1a8c0c4807524160c8c32386b70c5d0bfe33b8189041619dc92782ff0b86433a17fcc8f164d07e603083e3041607e458885c30b9a2c3a0fcc06105fe07e22e6c5ef1b9d0bfe35185ef04160c8c248862f209e0bfc29ad22b059907e603085ef07c6082c90a85c3064607e46b243e38416174c2e583e3172a13f43b643e380c2082c33b85cd07c614d22e6c5ef0b96174433c85cd1b9e2e2a33cc5ef0b9617446e789e28b9b17bc6e784fd0b9617448ff88d48a6b17bc2e585d117160c8c121903705a602044be43e3831213f445e41f9a36a090c4c7406184161da42e68679014e07e403089b51362482c2e185eb135d07e63b48679014e173410581f910ce)))) (q (q (ReplayFast.packedGroup 6 0x130431b858a901719c4967433d917e10b42f88ec11f8e011479c833d21151f6e25488e10802150a175d03719e20bac75246d39fde19ea108c7db0fae0844194c0610d0228fc27e8a2681170ca40458e308423084446e86d30fae01841088989223e4712202c6771225084610887d70809084646e821124661f5c46e80610f8a1adc5258ff5082223fa35bc503144d08463eb8211080b10143e2421190161f5c46e8061202a1adc08c82110d0213d443d46b780c223743eb90150d6e1a0427a892510ca03b443dccab09b21044493892b10f624145208451137d21968e2897f12f2219454088ea8d6f018446e87d7101640543e289290d6e249e514850314291ade27a8cab0cfa249c31984d9082224ac43d8a4108a21ada495c50316ce2862494c0ed124f19f48e286691d8d249650685031415202e3eb80610d02289c281880b133628a2489ca250d01241e80a88dc92072bbc0c148ff8a2a246247ecc331bd202ba108c1190421233e7cd88cf004523d62168ca4842309341088ca31d8210cc53648f180420c8c73d85ef23c523be1cb836291c312a448148dd8fae1f843e287d70a12289a3f7c57b1c811dae8c7876b0fdd235608e810b0e31233e0cb8cc71df90ca62f780ab0652392416648cb848e39fc2be85eb1fb22f546378024919314444a142518bd6094456347c78f8e41da30cc225223508467da8619042219640ee486f90de46ac4f88ade872f196c1cb476d86861db245ec677126d22ee347914c80eb19dc03a48af8a22273a455c6471c8d22a63508c06914b007c56d47f78afa1fda44dc4ab12a50c1618290bc91231a3c8dc454b809e33da0ebc1d70a951cfe20b84708e0f006439f415782ae1c1a43fc4af198121de05e915a90cf219c523486f91361ea40fb88c890db1a8c9124867956e24a4281893c90b7012c43a48338be21662418c5ef16b111ce131831504f500e62398039070e396408a8844904317d403f9196903f14947f447e582420c72326c1090e5a1a3c43e864d158900e601c87e48f9b3b5465f403988e608fc01c802502421a3c1a187cc8fa717d411f8e5919b60d143b48875010a1d5e169875705a11da667890370eaf0c54154451788ca37ca01cc4730eae1da4239823f0cca207c01c8e5919b6391c4188cf1003621d201cc0a1047e216c21f88210cee01d4155834f0b4201841e887d30a2e3d847d18f451f4e081c1728039045a449c18647d3847e1f4c42d843f0bea20c41b3886703f2149441982a901560c5471d853690cf08fc81b872d10bb0c543088348906708fc2fa8665041e09e441948318bea199472390eb14d920862fa86650876021402582d11c8e0d9a408c41b0832204240fc47301421da433b807500c2207c340476988e61da43abc7570d2e43123b4c4730ed2208472c8cdb024210fc536482190b608fc3e98fb50cca20c47b7812106b61f7425388211589216e11f912304da083a419c28b140120c611f8fb5084e10bc53680230fba098471988219c6a0d223e9c5ef064626cc29b476988e620843b48cdb0cb61f4c268476988e608fc41083d11f6a19943b481dd094e10fc1ba8ac4904311cc0508677082201d403091730f8a140c28488331fea20c23b4c0610cb60d6c89084d488e711cc2bd8247132642842f88769070e47544ff83688ed31f94239857b132610cc215824721421a4c5368e4088e711cc91f84730ed220843698519092210d433b807500c2216c33d8fa70cd6478420c8a3290b719dc03a84fd0fae28fa412c2451a6520864108677104a01d242bc67721a920866cd84738ed217a423987e4903f0184478881f09fa14242b9925f10211f96030872991da1a02239c4730e521a3c1a187d98cca129c6ba82b9021a2b12394c4730ed21a8c3328e4b0a220f447fd843f00e20f3c8e143858cca1ca41c287e488e711cc3e284f50fb2205634789d88fb319dc3eb80750a12140c3ec47698cee24dc40a882110ae01848f087691f763fdc534485789fa1da6369923f152a2e6c4a38a3f051a3ecc56c8769108b10fc3d54821902a19dc49b884500c2145c41048458cea14442538d7505721344086843f108a215c1e884150cca2b4456248578cca2482422c38115a21e6a40ac677126e20546cd882580c2265c410c67b0cd621bc51f8ff714b9205633b89370f8a204e28185091071202e6c58a4a900f46045678368872f0d148c0839714d91f8e842845e8fb70184437867c8f570e1c53687aa8faf01846c5447380c21f146c584728fa713d43e244ad8702196c25684ab0f351f1603086808f7323fc0e347b784c221f23d5d1cb003a1e6a3abc3810cca08fc18f875719b6391c166476d870e429461d4769848a34d235bd2231f8113e63268fb888e711cc27c85070fad1ad65548d128cf30c7c447464d853a414223fcdcb08fd18d6396887c8b973c0c7c48e1f1f1a3c6c751852d1e410f1604083c48b8f06742e185410cb61cea2e1c19d0a8514de5f9827e8903006411990f088ff1cec66a44738fb2140451a43e7833e0f9a1ceceb903c204b41b1436b873a091411a836a868347f41a0440594aa13e451f439d86c20da408d8a6c86d72b0c5368362868314f4326917485ff02ac05483d91249082e1a1845f041627cc374420b8686117c60983ae83f30d1488140618cee082c03082ff0016) (q (ReplayFast.packedGroup 6 0x26e0448cdb0caa08fc32d83430c9e250c1a28e59024246041a2843f1011022604d808906861f8a044c09b011209941b1864f007215341604265a2f600e4132872305832074302426580720f44108866504ca09744a082a50522153c2ed82c1048a04942c2867312590b0643a801b08810a966a687bc8113026c160836906c6069c1228a6d068e00e415289c50996022435880ab05c51f9e43d8d691045132e3f384cb1e7d1f9e1e889411a961ec2265c93f0737050c056892505c710fc6f842c18bbe026c1cd82452116199401c893f0a4a153c24c8125003e10ec33982e31eea161440586971f8e137c160439b927e2562152c93f0931099601c88bf20d20d7410ec9250509026e01c8211013608741a1845f18761ba410580ed0f4605f4055892704ca1c8c12e87af106e3fac3fd426580720d0c105845f0156249c18d823504ca2cf4141421d843a0d9404d821d0e4600e41e88211021a04841cd90fb011243d40558143054a09744a087bd0f5e1f9c41b87fb10960a340f98f1087370484086809b043a1c8c01c917b05c60e6c11a8acf1f72427c40384ca873745ec1cd48079c16050c12e44cb84221f9c3ef833f1005087601c809b099608d412288e1003e08741b1889b066a193c80f88031c16050c0d38f3e900708444a087bd0fce351c425421d8996091404d821d01221254044421d89960d7411a824511c2091c04d80390cca45ec171862b100e259400f83d104220874258880303f6214a403c01f028612c40568df085c70f4414890f707320b8c0d788929007250449783248997026c0d3836107cb19541cdc66512f1026e01c809b041602ac24f42658d1e19d4265409b8136069e06382ba8137099411a824511c2026c11a82451f72200a04dc265046a0914470801f1f72091c01c88070136226c79f8091034e3294547839a813700e41328247046a0914403809b0cea0f9204dc26506ba00e41238235048a201c7dc809b07cb144c1f2800b0649026e33288eb0135201e470801f1146050a401c3ff09a10f964a082110f7a1ebc42788370ff607cc1f2426586c20d147da880706d204844ac82bb068a10fc13247eb90061faa132c0ab04ca44a24bec0ab04c9259628981b492b30a4c14249438cca0aec87380c501560a8249fcdf90a4924be53185c51545249605680a906651eb60d18cd48f472fbc8a283b0834f25041e881a70f7e352c3d187a50f5a18843d4480992fa44a232ec79f00450e8e5dd83a3174117a60ac8f2287472e0c474439d8bf62f6a1c0c5b513190c967118f23029a3b8a04dc1850cb900e604d80390702249415d83198a320a3a15dc74900ca00f41b442a19d4a0b2a04dc5e90b4600e61c0809b20c600e432a836104ce428c85840398072026c1c08c7720c619947eb862b22260e0404d906318ee0bbc49280ae8137026c192803883e310fc306409b8702026c9078039014e0e0404d894283ab372476f409b865a0a4a01cc38103aa1a9c01c865506c2256404d90a300730e040ea9063065a0a8411f81d50d4e0e041fc803903aa07c428c92b883e30e040ea836306320a841a38acf18ee36a4123843f001630ec15d8d75044a24fc59a823d08f62a640f28f3f1f2e202201cc1d507021a9c01c851907e900e60f8831900720f342ee403983aa0e0415081f107460124092801f0632091c18082251b520aec0da893f166a11ec11e8627088200e45fb8f9707e63d0425642a183aa0e04831831f03aa0e0418c81f1054214648af813f12fd0a861c081d503e20e8c18c836908be0d841a282a10cb2193c3328f7500360e7484b893e873b07541c0845f073a30dc1dc8361066a36a40da899b007224bc2358bf71f2e0fcc477cd47095b258c2e7897087e7220455043a38cca1444256926283e30e0463b81d5870206140ea409b80e2113c04a8267013507561c08db9133a07c40ea436f8746299a0eac8ef133a0a4c4b28cc907020dbc123823f046a091439b81d507e525961c0843f12ca0da41b18347159d259614983810cca0a14024835d046a26342da828291df26742538cd90702199425688ef09ca43b4086899312ca379c1ae840a92cb0e041b0834512ca0c644cb4993887e264a4cec5e90931266e1c0899786c20a041a28264932723ac7208347068a201a1b7c38105090a560e581cd052a412c1b749319402126237ec8b116122c5c40686fd1261263e4ce8153029a3a024c6ce930962008a484c9091313251427f87bc9303007c21d497f88be0f624bec0e90509225e72a88971cbd25e6315828492cf455c6fa4965850628e41f8495f909e173c42049598d620fe2470ca6d11c1255645e880c8f4f1eb43d487af235e1e9a424cf331c5a0534776483d809610ea404c84b1092202441191af1079250e4a183f08747239455583a31765254e00f801b02492546815849c9287228c815849e885317c42148cac927f0bbc91683d8927b1c243068fac926f25147fb8962925f0bf470c492b8052009c0004929a2a62d2a1f9c28314720fca100c0b90401249e3a4806502420da2492c6a7204523be267842711dd12b625684d109a6109c0868913872e1e6a482c42d0931132e33283431876132c475c6590b02160c470d18106c523768608966917f0d841b180491fc5132e265865c849b415c126885b90b60da243dc41b10cb) (ReplayFast.packedGroup 6 0xc41b580390062022c0608189036a084410e8411087e2f9c7e88bf08183407c060864f1295087601c821107a2409480e80c1036a2ba45f3843f1742106c5f885c51f410306391901f043a24fa045c3ff0182126401882ed087e00e41e887f701162f941508f9081174094010827b0c0200e41e8833f1252022c20d8fa11ee617142e788dd17d10cfe01c83d11f210bb6018902509321fdc21f80390e1e2a8c75b8a63083624bc7de42a1873a2f8213dc23f0ed108763278cdc83e3170430e40c180720f44018821d00e209ec1b580c103e109ee018836b087e33b210ec40706d503062f686251ab502262638fe10981018e54f8ae507762952018c03106861a3c33280890eda102c2048063003e43a401c820b015a1eb4277853c81232d042cd8b4c81172e7c5568b9a80c7018c01880890eda007c87483430072118410580ad0f59018e031808900621db41a1868f0cca102c04580910d4613bc2b64091811200c403183430eda101c00f821c8117022428c806381160224031849a811700c4044876d00420d0c24c923f167a00e487482830636082a018c09119b6196457a80890122336c3278aa70122336c32a803907a219940458031079e084457480c1045b1c24306800b1f4903060448825108900c6048823f00620c8c2f792108063024472c80ed011208fc8ea803907a210d40da811504220414018800b0e1218347d5403199b60d1432786550cb608fc41281450cca0d3c2d080c100623d0a060d211018209ec15040c181560b7a018c2ab062a03041548e6f1ee600c4104822d0e021a1c84386c11762231c7af826f1c4909ee55482848117024472c8089047e336c1a2864f0cb6209404582ed067e0c8c0ff9123055209ec056816b02ba238a19fc09119b6195404580390d5242e2152c00b1f3904565518eb706c62582045c089012208fc66d8345104a022c24c410587360f945c74091811204140488ce51d360244082849100720224082833f05c610d40da803904222ba40448825020a0cfc1e8839b0f5600841538f7304221382048c089104a024408a824708521eaa08ac1050112339401c8089042204145748115067e084457481b5054a08945fb8d69235a173c5cf42a586d20d840768335054a106c26286370b160a64477888081230224082833f00720f44048854f048e0da41b0834504220a9c57484730c1a1c242708f7688e727fc4cf436f9b162972048c1050112339401c809105c72a8c108811481230224082833f00720b8c04885e104222fdc5d0800b1a9e2de21b1cae909fa3ada048c2e3011220940488105067e00e42ed821115d20f440da8435073639bc1b1822506cb164468c829886c73624332836906c23d0c076865b066a193c8ae82a51ee613141588637095a162a19fc51f0d990b8e0448519020b04141718bb681d30a14074828085c7041428d808883df08445f841159542296c5ef833f06c504160828245048e08d4112803903de02240da82c115d2045417182ed8f3e472a171c36f17ce46b45d0411583de04141128247036a0b0408a8245046a022421f91ca822b2f9c1cd8ce31a322faa082c2ed06c20d1432c833501120da408a810501da00e40f783d105c639fc0da82c115d20a9c15283650cba0dbc1b1894f12c10d9621a809107ca3d0c7378f9f06ca3dca1f2c41708362da21cdc41908362d4a1b2c2b110cd0d8e5508d4712c50a96152894485db0d84044836902d60f94171c2e309323554214844085c707bc1b082c100722ba419a81b517f22fdc5f385cf126e3fdc15242c1807208420f7cd9b0111069e0f781ed15c5048641b81f30ff502260d3808881370b8c4af408981120d0c61d87a308be0914347803901360484092895301b6335439d82c0843b00e49168a050f59026e04483431876117c1228cdb0136049406d86e883f70a0c9258b3c8113022409081fb043a336c11f8e591af2254c176873d0aaa11042398daf05090bb643a804312a6216c5f79069186e02a416f8fc7093908760fd8089043a0d8c32782ed0d3e14ba176c21d06d2091412381210e6e00e410e836906c6091453683350caa07ec09080890cca0d941e7839b05da200a1cdc363068e0f445f78a03042247f457485ca86cb00e412381b5044a0f441b282ed12821e9c327843f114e002c7228aaf1c5211141264365868e00e41cd42c18cca1cf47f4879b1d261102152cb991a8e2a4a126cf9f1c4e111c7d141fb82420a940448da91cb2336c32a824d1af200e4044856b217213d40da82c107a20d940fd922d20d10d9626583651081132e26585d112bd132e1b2887b104d0d761088ae8854b02246d4821d0072139c1b183351e7e200a10ec21d1b52022210ec12100720f4410e824710ea216c6b5899f0c1a0844132cae90e123e4210ec039036a04841e880890cca099410e821115d20a440fd884b104e21041e7895f1fed087601c88bf20d20d74248821c84cb00e409083d104ca084457481fb05490d9634082e38ba6174441f42c19546338457442658cca22fc834865506ba25e4916412184ca336c72c865b0242026c56884d084cb026c1b2810d0136022401c8da90306104413282c104ba08443de87af19d62062160d069130a1a8c9164265884e244a04dc5110113022411f809b19b6195432d83430c9e250c6bc87d30931))) (q (ReplayFast.packedGroup 6 0xe24060800b070e00e4108860d01d21c241a181fb1c5e439c13c827704e239d47c280251e8e3d943d1803d040e001c7778065031e240415241fb80720304018838901d20d0c3478211169a1c24306800b0cca07ec7e98faa83f711141a28faf088103d66648441140a0e6a060c031070e0304873827101ea071c01e806514f2046e396834881eb00c4060827704f20e1c87380f5004a046c0fd8e5c823700e40188389070e030413c827704e2084407a802515d20f445a690e706ce0d1c75a862714ea050c6a5820b1bf63aac77481471e5503d60188dd7018303d433280c10236093411f8223004a0d9c32d86550c9e0bac4648434849b03d40608d210446046c0608031071200e4108836315d20f44148824d0cea0e12126c0c10236088c21a808315a1088e08d80c1023e10fc41e411b818200c41c38389007219943e3824d047e046c012836707a206d432d86550c9e08441758ae9020a11cc132411b849a08fc0608031071200e4332835b0236084416083d115d20a44396887d04c2088c8c38348858300c4060824d047e046c1ad86650c99093606087c701ea00c41c383890072199410882c106c60f440da8ae905220e74190833f04990d8e01c86650d1e0d0c0128235048a1ba4467819709610cfe50081c7090e17da160c0c1007208443e38031070e0e24332835b0236042416083d1036a2ba4148839d0642093426e8ac48583030408d803106b60d7c01c86650d1e1cb416087b704fd0b06064896b1b1e0cca0fdc8ab06cd03060fd82c1018203d40188389007235d425382b906b6043419f83d115d20a443ec433f87fe19947f6892085bf098413f42998ea605246e3420b813613120fdc0f5030603061608031070e0e2401c81fb041610d41068483018208fc38387568183459c1ce841101820b7c1b1420b841600e40fd83d100620e241c382c122ce030414880f50cca099421f8fed0852093426e84e70ad611cc1718105088e0a641f990b91bb20a448ae84ad051a0d92190c98909fe2e3c5ce862115ad0b7e19f84ac84cb026c1f28fa0841700e40fd83d100620e241c382c122ce030414880f50cca0d7c1ad826504160e74214824d140242d416f85b506410e7604d84528417199401c803107120e1c07a82c103f6459c1e880c104ca0a4410584f5140217dc1d188528417459c1e880c1049a459c5f3820b0852114a0fdc2c100620e1c1c4803906860e74012823f048a09cc374873717de459c265916705c607ec5f3433f867e2f8c3648aea873b0d0c01c803107120e1c16080f50cca0d7c4a982650cea102c23d856b17b20e7491684650762281430a447b8cea1e8c3a089530d1e229c235847b076237f430a8043151648b223dc901073a0b7c545856900863fa443e440b8e821a3c7f380db081628042fb847b140a1eb405681e12435102e6fe804301b61e8c1329167114e1eb4492840b09970f9442787fb0f7a0c1c04d8f7e881710a420544c58f5e213c3fd8e670f790cfe2e7833e88e73aa471281531e4d0e8e108847b10fe0e8a229c84b10820f947fa442989fe2e82205cf0d112e1d0c159897487cb210420d8826873b240424e40f580620e2401c80f5073a09dc1b480e8873b00c41c480f5007203a401883890cca00e4354839d1a7212621cec031071203d401c80e9007200c41c3838901ea002c1a183e5004a08fc10886e917de0e721f2c34300161e8c108839d8c1a1c2479a8e2f1dde0534090c1210f5d0d16108893c81eb00c41c380f5068a439c6eb81c6868b00e40188389070e03d413b8369073a3ed46eb83670cb60d1421f80230082135a1cec1b507a2207429280c11e523e8c437927f07390da66eb802486cb3b4c0a48e1a85c7263c4b38de081eb00e4018838901ea0d9410882e306b606d45f390af03f60da21cec5cf1c9d0b8e01c83d100620e241088ae9052206d4720856f0b0616048c08367044a08fc171820b0b190d9607a836520a6029a1b2c3430d1e03d4018838900720e1c1ce84f51c82160c2c082112302009411283e5215e10441b243e590de15945e0439d902a03d21b5d18124e103d6018838900720e1c1b583d1036a08445f38ae917f2173c07a436b80620e241c3803906860dac1af823f044a149440e82110dd22fbc8b38b8701361f9c420439b803e1eb21b5c031071200e43548387103a149424c86651a720d0c229802512a61e8c14988a304fe33547f685bd01b6068c53d8f0686d31044108836397ce3fd45fb433f91ce22e457d42ed8a421c8a15dc4970e9109ee40087ff100909964a9883c843b08444ba821117ee2acc57f90db14dd03a6306821107a203a208acbef09c64522060c8931d6e030408a420b8ba207ee2e78bf881eb149440e8fa281d32ba415240c181ea2502045c1b30f5d00c601c86650062022c10e80c110da082c1a1845f063602ac11a885f057607ea060c08b043a124401c808b1b52030412381b5006208445748d2107a210d40828f86818300c4045821d10be0d841a2836902360304074421d843a09941a1845f187600c466e87a30072022c123822519b644bc108820b01560aec6d4800b064a09ea132c08b1b520874306803904220f4413240e981d244a44be82ba85431bfc91e427b909e21044138d2912a9087601880c1887e0daa045c08b068600c466d80a68117) (q (ReplayFast.packedGroup 6 0x8421b4c22b056908fe91d891a84730184003823f06d6362c202823f06d2362c11c436986d2362c43c8679150e1e821c3c23f1b160e1a1b4c369047d08e651f8239144d0e1e65c890e87030f6c108436ba16e1a0489e91c4854b084403082a500e60dba152c0610f8a0a941c0836b054a1f140398387165e10641c4cff517990e1e28188bc870b001c4dc436b8f8a0a941b58c59071a0e142838d8b0fc10e164698a551b0a20e21c0cb630a062c2a1b5c00724fa27821b3c9e113a2312c4e1427b902209ea160c51113990a9600382c100e60a941b386771192002a1b3c2c100e60a941b3838106d62e3446c89e514b10e064f3836b8ba622f21b3c2a5058201cc2e888bc854b01cc29988c900e60dbc0398367054a19e41b4ccb9238a251c07c8862854b19e400389eb054a23ea1b3c367000e21cc8e24367800e0d963e88a8713a10c8665c8320858301841968533058217bc5d686792222439c24b860b015e45a41e68536858314cc003807308aa232416040918cee02442e891f8858301cc0938873058210d474e8eaf064208ac15089c285db0e4c17643638956427a177c68d1ff601c481c869109be1a3c17783d507d20fd2075c89b01d50bc6178913286c3001c3a6435b871a0fc21a3c1c701b62fb211cc4fd04710d165e68c4b17350cfe57e81c2865332e4194433d8d4a22ea194c95d1276312c4a343218f7e243c4a3850125010b0652e889f25010a9633e8cb923090a8620f8419163109367ee85ab04990996547926e821f043c8f941c5838a39fa128c65711aa135a126cbed24261ee48fa4073848e018403987d7202a1a0451385090fc1091e3eb8328848b0c7c18440c5818a0b4a039c21100e617cc54b8b3f01420c7c35a40738f8a01cc030860709fa362c51f423fa30a19f211cc0f90da501ce1088e3f0f8a08e403987d714a2140c5114073800e08e43e284f50422018412880731b1628ba039cd8b14ca220c4858a4500e628ea11cc7c500c2093411f80070f8a13d4030824d0cc208e434684a9195633440d480ed08561f6c28b819f20b209146be8a69158a186c123424593ea2b1430d8244849b09346c58a3284a312a46558cd10352335c3ed8df3033e1c4c091424d9b16221c4878b49030508fe11f85031b16285211fcd8b145108e6030823900c208fc2288ef3048e36ac4cf42479b1629342818a1e848b26c428189da847f362c5208503143108e66c588cd149d078e0f188c6846b19d444842238d46331210ec82d08a22062105c5ef11f907fe5a98451173107760ee8361047223820fdc8f5067907e65e088db03e62baa0d3c0c90935046e08284928213129c72940f58b8a2f1a074c0230dae036427940c18e363a2470281491d7500c67078e98804b01941454007807200c41c480250422001c12280c1050e07fc27040c195663ecc537408b834e022c0fb88d081332bdc4728feb1795009604c8007004a0f8a04cc343000e0264060824704a1030604c80a71a4200e40188389000e026405386650d1e030487e8387042217fc5d040c184222f9a04cc0250686001c018809901d2091c2f5891f018103a60188099004a00e41a180e9021208d40c780f48213001c5ea8025068600c41c380c103f21d7c0c140e980620e2401c8211070e2d34108885315fe47045e940c1967a063c90e409984ee0da2045c7fb034e2282012c3430d1e001c332808b013208fc1e2824d0c6a009204cc08b000e19948618623000e00e41a180c10116029c5ea803101d20d7c21f809881d3046c012408b800e0d0c3478031070e199404580e9047e0c8c2f782d3004a439c021827f0b721c342d984f91ee903a601c8343000e022c30587cd00620e1c3478c130546403472081f88117001c018838706861a3c332808b047e0c8c2f7824d004a0b4c8738043070209fa045c3430d1e04243ec8031071200e4108800702122f544658343018203a41c386650cea0d2450286570b06350c04584f5031e18543d68025002e2ddc11286fd020a08445d0808920fa2e9a0c7c0ad05463b52045c3430cca19d4003803901820d2432b8d4302fa04240748a0500620e24465821117aa10d41c3818f1e26151439d86150f5a009400b8b7704ee1bf4082808b174210a480d882c81172e1c7388f2d01163ab2084c10900620e2401c834301820844347843f0692129c3f7856f0b064604012822509ae10442c78be6821300e401883870712001c1a180c1031e14941a186650cea10fc1a48f130cae160c39d8d430b4e15640cf8acf0046009401e827e81d3001c01c8031070e0d0c0c7838923fa3fec1a4840717aa160c23f881f24120daa003c031071200e41088bf9007200c41c4821101d2001c123821d0be607ea074c0e9048a00e41088031071204243848bf117ee2d34111897504160a1c94142238b924b2a084c007048e0094084898b076e0d0c34786650446267a074c24500620e1c1c480390422214c47481ed17ee03a43848bf10aee442c4ba92c10415093614e820a81d3001c1a180390af6028406080e90691091601c821100620e2457f422389623c62105c23f004a0d0c01c87cd076a02ac18a820f059606f430741fb95662bfc6f58a6e813300941228235068600e45678f9b032e240466a808d0131063e5f7895681d30a8430840c184c640243e640078062) (ReplayFast.packedGroup 6 0x6ac09486d100ee11b4211c46f23fa3d52094c1ab01ae156c0a7868b10b23c3a088c4f11eb1040e06c803d02ba04a206bcf0f0b56188471d8e1702063d4c2de8621029e0444211803909d6146c06b44eb8fd61e92211c1110c42035c210851b024d044606b86210b56349c2ef8e170172044424f84eb198504460818f530c42177c70b802d0356053c0de8e63022201dc3678161a1ba460c7ad41118b5618da06bc62109ea040c7a98421029e3494693852502d605847878e171d9a02e401686350b96016421186bf21321b943a280d71dee044432681ab037a18ac7318f4d0c021bba326c239162e26dc44688b08223044401c8239157e2cb48be88b08b971884210852502d6385c08185ca884700b405c814f0b56016435f86c121321a243728011084618de236849a8c6b16ac24f462181da10845db8f57000e31446be8a2486ff15741bf85b08207012c2108d251a4e1cdc081843701ba3f4c2bd8e92886f001c7f241038842012c39b83ff1a4a349c21b81030b263fb449641038b56040c3828280886f108402584370e6d1816025873701b610de1ff84370be2495c2204421884216ac24d44219a4e181421089190906305a30ec2b303c5186e0ae81808c2b1d1477b442188da1082302c46d0c0a10862108f0e8c0b181447f83630c0a041c08b86150b463f4c7f68625154918562d58d251a4e424a302c46d0b5634946938f0f084224640c09092884312e42ef84cf1c2e3d4c2de80b9005a053c02c86bf0d82426434484210022139c3728ecc829f053c787460185560abc1598f49095a3cda0aac511024d053e0aa8ecd028e3a7c3008e170b56053c71d8f5682ab181474f81550bfd18160a286011c2e16ac382460180aa056451e85ff89ce3d5a2fbc007024d179623682a48253001c094412b800e04aa2f0c1b3122241d22e5cf530b7b111c7ad45b988923d6a2d5c0c920c9166e26f8f588997326464b869a848b459426588a90c1a09122c5d1870b7d16160a481e2873305140f14295852a0e62121c9fd1942036c12189ec8b03124c0bb456f8d1e423c813456b889611c22b1c29d0715153e8f88ca08a9b3f2c34d453785360b3a297c4791f9e12643af84351cf2410c665452b8f920ca43e7451796f62d5c20b8b208a0f06040ba80470302121410690cd0206044c21a871915e9132624d90bf24590fce4d1856310e10a66264843a80630a641f980308a03006436d44f9819e138629681d687eb0fd447c44dda28223da265c38f18b113162bd883300e50dae1c9836a849f26e484a8a888477093c11d80228263033409844b1838e070c06d920682a3053c0a88e0c895b12c43518d1d0d1e33fc7b484ac8963029c68e44ad8426001c12944ab8c8e0ed2249c65115e907c62fd81f088ff129c2158433251d096e115825a86af0f44038425b800e261a07acc7f01da001c4ef825b11a203d4112835684b7124c25384d10822096c5e08363000e277c255847f1ffe3fd45e540f5835603d21abc357066e294a07ac4a7000e277c268841104b62f0407a84ab92b608ac68c8bca81eb129c0d48007092631fc091836300461344208825b178217d45e58ff51ffe03d4191838704c214dc0b4827c8927001c4ef8c7f020e042c41b88d11b0a294a23fc3231cf640da23dc3a919f5052e5c38e7708f6052c0aa8de488f739dc4608dd288e72ce41508b0a88a7005c4c0418f831e068c7f34431803a005c12944298d4204ea20fc51f11163ee44bb441d97ee13842f28bf0881717ac48f84310fee008a202c25323a246f2086c10d0fc90fd64a280f910c10fce0008e0f05663a821f2c86101e61ef21f1c2f311350f566768c94878b047480284d6876f0d8c4dd842f023a13621d1c5c510f50e76499822b13710e6e5bc841f17410e1e478802286d714842ed40f581ea2cb2126c22b04990d9e024825286cb0a7438f43459ad227d21a0c62d0509020e21d883d01050ca61088025800e0184012424da0061632012c24d0cc608e401283290682120c2428bb51fad0d061268183065104ee18f813a849b0934194c6810cfa19ac1b542c3a3de411c7e3424d8472009412680870bea19e48248a96849b09342c38681117a13f44e88cb9128d0936248802482770e341fc40758ea21ae2012c02500ea1a0442b82390b0e22f480a881280eb08e4126831f0cf21a9c012832900ea04ec1a0836503860b0c1a24365863e45a433c83ab068b08e48b483cb0b0e22f483183210ace45c42d5807b03060b2c20882251a4621442848848868345b41944075804a01d48b44329849a19e439443218a5644d40e0424d804a161c2fb86a7049a305c09d91f700ea3f2a126c02524b2223c190836480eb48b44a8402580ea08e43528455004a0cf41c386671a76119c038910907b2331c8bd828a804b08e422a832d00ea1a948b4824d1a760f148178024849b0cb48b4834100ea08e419691690d4a0bfc7ee81e11c96093203ac3290bde0c9c03a91110bf244c41a28b7280eb161c194832722d210d403a8341879a0f2c5fe407584720c9c8b4855b078a11542c381ab00ea0bfc03291110516215485f8cbb19fa368c61a841d0efd0ca6194823908aa0cb48b488ed04420bfc7ee81e1049a02bc17e82f906ce15441a04367a49e0e6a194c32906cd0e6e476867a86d71adc52a42398472))))) (q (q (q (ReplayFast.packedGroup 6 0x25c0678ef703be016204bc0771d9a025c7a682d5013a3d741748f5103ca177204ec0d51eaa037c24580271d3e2a3402d81df0ab63bdc0d684e0812f16ac16d82dd1ea221547ae4077813a0b5406a8f5500523d4c1fe80271d3e00dc06f81d100da053c06690750ef2025c70b81111cc6028c7a682d700ee3d2413e82bf095a43ea051c20504ea3cdc1048f49057a0a8a03bc0d51eaa16ac16d82d705ba3d447a48f5d00ee156c24f40979fe21b1406b402980523b340138e9f20ea429c37d80a3029e038404b88590ab616ac0888e63090a126a070c0df00523b340138e9f019a03547aa848b03a201b40a78d251a4e33cc88a80b501723d347318e170076121486685070e8e0c8c49840598b5604ba014c02900b2385c7ad84490bfd016605180d51eaa037c24580271d3e06040b28f570aba016427c8ef680b3060402080df0a8a03546928d2703be03841ff8fed004637b42768e210e0d00a60948f5702063bdc08981df005243bc70b402981aa3d5406f80271d3e053c2d5804f005202e402c86bf027204be16a80ae8227009c74f814f1d9a044c70b802901723b12089c1291eae16ac02081810226398c10684850a2a0b1428d84350257062424c410382523d5c06f80d51eaa009c74f852d0f1638dc70b86f30302429c0b281028253349c09585ab1a4a12140138e9f01be0744051855d0252385c86684c909ea307c89c827c8257398c051812a825300a42d890df04d5028e0138e9f035606cc05140df804e3a7c7ac859b1eae04bc06f8e17005216c435f909909e2040a06fcf590b36009c06f8f5309e2009c74f8f57097e03547aa814f1d9a05d406690e70252398a097cf57004e16e470b80df024a3d4a094c46f0f2d037e094818081bb1bc443b871c81ab03542cd8f0f03a204cc73180271d3e02d406a814f0b56139c0198ecd0dce178486b855b01be126a06ac0d51dc2398a06acf57004e3a7c037802f1e1e02d40d9812f1eb2035477b85391f9e3d4c25f80dd1d9a0e0c2ad908c81bb071c88e40d59e1e009c74f81b31eae033c0e580dd0db21f2c06a8f530df23f3c844906a825f009c74f802f1eae053c2d58d25016a07440d9855d0fe211b42038ffd025e1272099c5ab1a4a11f47fe84070d5604be24d907b044504ae0378027038e22ca094c4f102e900ce0138e9f029e139c01941139d9a04460e680271d3e02d40a785ab20ea1784373855b21ae18dc8804103a0ea3b3206bc027135a3a7a06ac0271d3e06b4067814f1eae03543a78e1701ae3d4a06fc0271d3e11b423e91011cc503760138e9f019e072c379818b0a4e3fea06bc4010082443206ac0d522d6044206ac1cb004e3a7c0678ecd01aa385c05c872f02ae1bcc7a9818b0a4e3f3a06ac02709ea05d47668e9f019e053c0c08f530e9e1df436f40778b5622247ac80271d3e053c7878dcd017a074477b81ad0a5a07f49188e36806745e4766402780ee3b3406c80d5004e035c6928d2700663fb40c184ed22960372019c0d50066009c20484d1020503766f3828080ef16ac06b80330226037c013812901ba007c00b801d025e349469384411fda01dc6d4898d0b6e3d6c2798e631dc201845a2857b1d0a155481a860f047a0a6c0da412981aa3d4c0198f57024b110c7ad411381aa3d4c0198f57004e035c08984450249044e09780d5004e035c0948ef7022604960958e1682273c3c06a8f5300663d5c01380d70ab6053c2d58055022605e4362868b1baa398c02190350c1e04940918363072e0772094c1291eb2076c0198f5701aa3d4c01380d70ab6053c787812b1c2e00b4089837f0d8a1a2c1c08200825700f40c1812a825304bc06a8033004e29ec8a184d1025205e401e812a8253049c092804908bd044e01685b08207001c75e40d58206385c02585ab00ca057406a8027086e035c6928d27022622bc24185688207040c73180d5009600cc013814f1a4a349c02a8fd30cea10dc266811308da1d940f182ab06c20a02089c04b01ae16ac693873920de1272081c02704190356013807701470834731407781b23b3406d8ef703a6032c06b855b029e04cc85386fb020500ce06b8567004e146427388af0bed009e0198f53004e398c78781bd1dee072c06b81ab0ab6053c03b8e17017204a203bc0271cc606f477b80430356035c2d58d251a4e01940ae8ecd00ee023485f849c80ef03542ad8d251a4e11f42438f550ad23d64296848b03ad00ce0138e630086035c2d5848500ed009e78780a31c2e00cc7a9804b01ae16ac6928d27004e3d5c500848300ed009e0d585ab004e01de6d4873903121272013c02701663494693846d090601dc2b486d11eb21a2c8b540a381ae00cc7a980a30356156c0a7861b03023b340898f0f10b21bec85386050c2900ce01980a3816a3c3a019c0d70b5600cc7ab81611d9a38ec0d5855b029e385c78780a310b105860198f5701ae06ac2ad814f0b56138c7ac8e3b1c2e3c3c0e8812983fa028e0b086fa8067104406b81291d9a00cc21180a31c2d108e77b80d70ab6053c2228e390d8a1a2c081cdd51e1d028e0c1810280673c3c0948ecd006606ac06b855b029e028c23680770da21a2c0fe81d10221028e78780330356035c2ad814f0b56108c03b86cb0da21b5434581fd014607440e78f591ea240f46e688891eaa3a1422d41298066) (q (ReplayFast.packedGroup 6 0x11dc40c428f816e3c8c045c08b047221ba135cc8317563572132d14705a500ce1e8803284bf02dc10880f501163c7a12dc02320b231b2129c6a51a7509066c08277051506be6ca84d6820706bc081412187e21aa2062d0e7018a0192045c08b0241083e04d880e82a321240a8820e84470d94053421d990a321c34d4219a40a27ea109ca7b03522644269420f9bea05647614201886a10ec023837283ff038c74941df867e0b2a0eec2cb224609fa0ebc00713f1074e35c8a9e82933afc70481491d1d072e0268360836b001c4cc413783a2123c09b40b7800e0e52039c0b700e500f601e8464835b1a342b7419d88060a620c6c57b1185062e0f0847a830f221440e4179862e14da0b0cafb179e45f4473415d843e0b420abc3270481044e089890c829f1a9460b403d807a11aa0a5ccb10fa104ce3388288824b1a3c8f380a6822f1cac93a40df83021d242cf40d78b3e165c2be926080ff17ac03f8661044501fe35d807e81333cc47158e730dee3baa042c7c319621f5203fc189010a1a8c03f8c2a810b01fc04c80df022e124407a8007024e1f3c04280d7020604945c181fe824b275428b91a716f5035e06b8e7702b2473c74a852d1d05021604c80df000e1f3c0938491022e03d4042807f1bbe04946ee814b01ae473c2968dd0824b049c3e7836d0bd6198450041178bd6124420780df000e0264042807f0d46045c61581270f9e376a08bc5eb0922103c06f8007013201fc35181171856049c3e78e90822f1a8c248807f0132001c06f81170bd6103c0928153029a056461581271d62139c73e4125901a212c40c882d088e2d9a08bc085051641ba081c8e5118a114445b40f5843a212a06fc211010a19842f5806105163f5a06bc82d16f613fc59040998a321a8c03f856c810b01fc24885eb0cc21a8c04280990b324aec32886590c960104594894c81331a8c03f856d0d4617ac13a82770922198450090ab0a99021615d8181257501fe2f584910cc21a8c03f862f092e22242a6407f8aaa169a022c3cd07ed00f601e80850d3a001c03f86a50d46029c04c85ed0422037c06b85c7091218b435690fb008a09fc80482f902060eba06bc0850d46037c03f80f5007a001c053840b0d46065400d8dcb0d3a1a9410880191fce0cd42258bd3022e0ee41d9828704222f9c5fa80d6822f0844474901315fd037e00380de807b001c0428099194a1a9434e80df022e00f493483950681037e04286a3013201fc05385ed01be061a04cc125095202143518427085a10bc00380df0a8605f482c8c430e7601fc35280a701ea008c208869d0d2a1a3431686ad04be026413f827d061646ea04cc2110a8a089426d8098824b021434e80070d4a1a8c34a868d21a6171c09280190c561ab48d2826304222cf4081c65b020615147014125810a1a8c03f80f508161a74352843b004208440ae40f5803a0f9a06fc0850d4a06542ab84611b963bc2042c07f0bda021406f868d03361a6c32386e881bf053c07a808500fe1a342f68d5b024a025c6e580df0426475a07ac14f0a8a01fc09280850d1a17b46ad8097044a1244099866323f612a49348187177e10142a1841102fa136c3398211013331fc07a80ed01320fcc68c8570829f021403f868d0bda356c0928097032a310c099c5ed24a6410424441258d1a33fa070c69b0c8e0eba042c0e1010a0c6c2e386ac810b01fc2f68085024a038424881330c5e053c0ab8d570d5a067c17d827d04fe375c87d8489008246ec1c9816f042232ac383815d820615141324157833a49142e1414f892a222417e8541033a1ab2099c5ed213a171c32383af07961ab2092c19b0956430a089c25b14b504461b191e482072f4c4a7855e81c3021434685ed1ab6065429c80df89561a6a06bc8e513ea36445cc40858bda021406b868d0a721a6c332819481af01fc2f680d723ae0a7c2ab86ac81af1a3446b40858bda1a3434d86450b86125483387850bda18ba03fc1030bda1a34042869b0b8e035c07083230c8e17b416783af00fe222431740858206171c34a80df010a04440cf81131866083c09287f70475049634a810301be035c0438085022229ec0cf868d024a2b14097c43f20b1049600381130d2a040c06f85c71866083c0428111033e1a3492e8e7b010e30cc107823302521a943518225024904a61e983e2824b417c1088bf117ce2e841d18b4c8227040c34a80df0b8e01fc14d80ae8223150c32d8c6d096d040e06b85ed0d1a14e408881030d350446323873b07620ed424a8d0282070c8c08184610bda39ec16991dd010a0a74011410381ae14e41a5873b076a038614d86ac81af035c904853d0c8a12d406f8085070d037e2e385ed0d1a18ac29b86ac81af001c0ca40d595fa0b3a067d0e7096102e633092648147010c06d81bd0245027604381c3071a0c7c2598ece812f008400d825280ef185c24c4059892648da01dc969068900ce5748f1a804f009c7874029875642a2013c07700523d4c06f80d51eaa009c74f803b1cc611bc88086cf214e00ca01dc07700b203547aa80291ea60ff40138e9f006e037c24581d100da053c2d584e700663b347f88051019a0634342911501723d3470b80a300760c6c10c407780523d4c0138e9f1eae12fc26c812501be3d5c2ae8b0d1b520a3c1088b1680b301dc76680271d3e) (ReplayFast.packedGroup 6 0x4660d989ad0d8a1a2c8b586bf213241d408c8fbf09ce3b2a08ccfbf1e9d045e0b38bee822b019c0e881b3135a00bc12c90dd009e123c09b811701dd01560e881b31a0e00bc12c80550606045408bc2e907c104561558303022a0f8417282e1004e40247b3411586060f6c155808f07c20b94170802720123dc202ac1b3016a26b4362868b0d82435c880846d22d61afc02780ed027201548fe8f9480ab01542738171101d044622080c7045d04262b889e8820745b40eb8e3d173a040c07b851910a5040e01c89f91afa29aa07acc6b0fd103560c485cc809303541af85010092049c7dc891505e6133c21680f50c921a34234925500e103d61af81270b26035402481230cc624b42ca842d0cea02dc1ea890481ab01fc13b80d50b2a040c07a40d586be049c28080491f720354268410384d201a207ac35f024e198c7eb80b681ab0d7c0aa406b9906049c043904880d31924328828b1c6a01842df870908b9019e033806900ce19ac3bb406980c219f4033c06901aa03d43c18c050f220d3c033806b02061d9c8f340d580d61d8a034c0070ee1019e08480f50f0201ac3b0806900ce06e40db8c0501da07b43c7875b1d1a0352084c06b0ec203d43c0806900ce1e34602878f037203b462e8d750f1103563c48c1b01a901ae3ce80f50d7601aa036c0f7171101ae03680a70ef601a403583a50f061dec1dd877680db0424121806d00d61e545fa87988213303c3c34103834a42ca07ad0730f390356003876e8133174417a408b8cc6149440e8d768103074c4f0401f803e060c0508fd2803f004c2488013030611e400f8013090a060a00fc053002617d433185690422007a029c68f06ad007e01989030572060c28888af0ada458c8e7869100260d8c2fa84a70cc6044412d83d115d208b433a821702b9004e00980ed003e02dc08c82110431007e0098973003e004c02980330306022c28a810719a202047fe809903f203d470581a301a903d645b8acb03e62d8206ac4191f2639ac0818f04813304640c180ed006608e4152919910d5020659c8239165a22c40f98abe803f014c00982ab22e6126c24c80c91202031c30b85ef1e2a0b4c78d8e0705b6012439c8f1d15623c8a009c0331aea31fc27a8515016e022c0098115194a060479f85651071004e0198d7518fe145405b808b1d16014c72d80811e3e007c0098f1d016e382c0c081431e7e097a009ce5b08de382c0d1801316d608e445b401f811602dc00e8017003e39e44708f1d08de2dac11c8e51103102060198c7f0102129c23184d6810335d428a808b016e13d408a8ca502121d7c54791a300820a9479f8565106d014e01986131aea030c24d403380a6070408f80f5202a014c25383c501aa020404c80b70422214c1e88ae91f16387c0ac80328133045c02980990cc622640bf411f894e03d4268810b00a60f1408f4117894e03d4268901500a60f1406a80990216020412980b704222d3408b811f87fe096a08bc3d115d23e2c70f84491f1d03d602989fd0a22070c03d849a81ab019405f81c28133014c80a84a70132144426788990d1a3fec805849a81331a343248ffb00e240bc8a2870509e60bbc44490c68103020434883a6810323dc38b84a70ce60ffc085901700a60f14331802304b6379c10f8cf1022e063426e4053894e198c040811d021606f4029867311ee2ed41ff826b0046379c34b815c80a7020408f81bd0216047480a84a70cc6026407a86750fba035488b81851c8204ac1a68215043e0bac16885f31e2e014a06ac081037a026408e810b01ea1f7406a8211024204bc3478ae91add04be040811d02161f7433a811f037a129c3318e4102560d3410a8ec8825704740974121a1f20f441d48e4081ab0fc496280d481eb3f4c029c1830132014c040810b1146126414990271d9e320c57e81208133014c04081bd0216047480a8bef0356198c05b831f1c2604ac2ad85110306240c3539169176a434c0c58fc322f60c74005809902a2210c01280f48257405405b831f00a604ac76784988257405405b8081037a0c7c029810b0cc62bf41fb86970d222a5c1328e7b02560eb424c84272016411408584a709321394088412b8cc60aa4055817e80a70c8c040810b025617bc08f81bd02fa0b3c62a81ad0d461a74029908d032a06ba029c0810bde06f40858265059e04ac62a81ad0556405434e80b70d461a4462a811d0216008c08f81bd17de05f433181af075a152459e842100a6413c3c94053842202dc30b805303aa3b947928371039907561088bf1016e169479180b71bde073650887df03ee294a029c0531dbe39a47c48f791e363e440e68067016a0b64246903a835f0844143897a835b305c0d680708257198c33386a5064e468489540819aea0754040801f0256199c3528327067a44aa095c081113635d424c4081894e135c38b8d75194202040958438810307540d7831f094e135c0409267008207720d7cca1032e1a3c0ea8d75094e198c0e38081035e008c2f9823b053a088c1f682cc83ab129c80a8bef05320754347829f194206bc0e341d584221c5c80a80b707a22ba46b7829f1942075214fc7171aea41840c486a883ab0f4438b9015016e129c26b81ab055610e40d780411cd207547bd42998e2e084480a80b7094e135c2088bef1136071c03790e71e7e))) (q (ReplayFast.packedGroup 6 0x4584912839c818b04dc03b8b4b01ce2ce44dc8a27066e03141a98225022a0e72062c13701ce2ce434e89b90cbe4084544854f027101de4dc8a27066e0d4c00289b9018a22cc03b80f31672289c871839c81e7289c19b800502aa395a062ca27066e04dc6c88d7d163203cc1b5880e800b2d040928137000a03144078245026e197c0aa86a1198a01cc01c89b923ce305c0ae8b2e818b10a409b4005824a289c3368151168e15dc2d081371582001c4dc80c502e20014121925d167205645a54005866e055409b865f1afa44941a980ed094208949668deb16322a2425184bd097601cc8e490330336327c49a88a50ce6146c30689291a8a00147d44171958204dc34783d122c20e4c6b740c5958204940a88155101e05c434783d122c235bc1488277060a03120b8c125144e001c4dc833715822d1c0aa813723ce2cbc0b8869d16964a0c1a98287044a489c95b4171826e05548f38b2f0cbe331460b807302bb358458c41519166289c0a88b3902b22d2c09b8007137236144f2880f05da2c620accb47024a05540f84151870a2d1c09b80e7144e19b44598577066e35f431e8d9101da128458c81fb19ce1262092c13702b2039c5a5815112660c1c0aa8007144e26e40bf88b3024a34bc5444159967205741c2415182a22b0200ac209002905561c28155158204dc34981591672333c5a58697175624cc5a38a2702fe22cc0b890db151105fe09b863b1b0a2cbc291880e82e3056459c81370d2e1a4c5d580a70a46203c09b8d7d249203b428e8b1882b305640aecac9126505662c385f516161a5c09b8d5d0dd6203c58c82a12099055609b838f0d2e36c409b4151a0e604da09cc39d049d04de5a680610c0d03fe27e80fe826702dc6bf40158d5e0052098c34703850486929820081cf039c090812f8fee1102073c0e709be14a2090c69d00fe17ac24d81a71a59039e2f580e70d3a36c48838651199d039e34e85eb01ce031c37580de81cf198443485eb0d3a247c3178d0f04fe04843fb84410af616047ed90cd08f247ac85a8283071e182c2738249081608d435680e707a207aa095c56513c1048612485eb0d3a18bc03f849b0242438482741218a261dca08fcc4f17110466050819915e9017e29a848100bd04562f783230786126a080c5971ed6166205cc493017103fe2818b8881bb198c10b81cb06ce1352033c06701b903f6033837881af019c88a40d380ce194a068c0672175005603380148197019c18840b580ce1c0a02ac0551aed026679f817110a501ce59180b500e6026205ac0b5177601ce03992be816b20bc3398fdf15ba1aec5d181f70aca01ce039882f0a1214145dd86bb174501ce0398099a5b62eea039c099175213d427e850316fa2e8c03982b9046e107a04cc587013220bc2a985090a0a2df45dd8ba30266060c6ae84270881026605a84f50726176c2878baf1772170405a84f50726176c04c8baf16fa3ef42088918816b0ca45dd4099816a2eec04c8b22816b02d400389d6816b29246be80f725b620ba04fc09f05620acc69e409f9a0a0abc684405580ba3212017c69507ee1d2a008c72506be0ada007c153001e032c08a81d1036602d44d686c50d1607f42ad86c121ae4404236916b1a0e00bc12c80ef06060f8404f873300aa156c008400f935a1b0486b81d1036602d4362868b03fa4404683802f04b2003c06581150ab611b48b587350d7e4264027848b0a8e41d439f8f2102020464008804f0366341c0e8802f04b226b435f86c10e6a435c88080b50d8a1a2c0fe800f09161cfc0808119019604542ad846d00ab069c7be4011834e03fa007c11503a206cc4d686c50d161b0486b910122d61b1c35986870e6a1afc8438d07005e096402a80fd0202004400780cd01a603442608da70c3e11bc11880d707c20abc18185e7023e0dec1bb866d0619047e8438255023d035e0e882590c3e421c39390e514260ad406b83bb051a180c08fc11f024219fc2ec85ae824318c433485d90b59047e2eb85790d0219bc31e40d785c20a5c1e48dc30bc60c34318837c80ab07440d980b5135a1b1434580550196045436090d7220245ac39a86890d7e1c9c683802f04b2013c08c83e1013e1ccc08f80d705620b8484a8cb10791035e1b482b5044e035a08fc47102720b9407f8d0b023e09b47b1411f822e09b477c40ff9e023e0c08b8edc81af035c00880f10849035e03380d701fd046603380b5036600bc1598303023e0d4c09c80f1067611c406bc4130c11032e03381d1036602d44d686c50d1607f436090d7220211b439a86bf1a0e00bc12c804f02320acc1818139023e1cfc2388413019603f42a5833b06a5032e25c855b0196104424c84730c46035a08fc0ff020203441a9411983a206cc4d686c50d1645ac683802f04b20f6c15583e107721ccc08c808f1292139c5044119805e06cc0e882591a0e0f841ed82ab011e027c0e881b3016a26b4362868b0d82435c880846d22d61afc84c802f04b2437408c812b091641d408f8eb309ce2d5208fc121022e047a095c3b92132013c0779155077e2bcc77d8131022e3b4204fc06703a206cc05a89ad0d8a1a2c0fe86bf013e00bc12c82571c6e0ef42a39190823306cc4d686c121ae440423686c50d1645ac05a86bf009e046417291050272047c2738121a3fa3e0208fd1fd1db1) (q (ReplayFast.packedGroup 6 0x198c2238d9f1db60ffc21a8cf918ca494c236814d013502ce05984e7000a022433086950cbe198c6bb856d088a022c6b880f302f502ce00280890166111c6bf40b38112009c33086950cc61a646548d531ae23b6c1ff843524a6316c41e846d1a1a087404fc2b30b09026e30e8d16811318fc322808909e6022461880110cc2197c331809b092210d4612811b00c230d204dcc030cbe198c2928c1d028a076c0288027183205b46048bff017a443c37690a70d7a41540138c190022185c34a86990c5e026c2d0860b0b76304416c8e1517620c3c6068c150556304a04dc011004e1a6434a862f1832110466480211852343c2458c1105b20342044c0890136139c616409b804e306432f86630d32199402e8bff01b2206c6888bfb05a6303415989090009022660e816702be3b9c61640778cc2197c3318b2b171d00ae330865f0cca0224575401180ee00ac0088027000a09fc04f80e10166121404d40e18886111c61640b3984a11246ce409f80560044013827f000a1274061809b8d32009c04f40778056004401386610cbe198c3328005050a139c05980e1013614943a580770ace03b403081090b9e040a070c16d071a02d605a80c3223102d627a81c70a32198c330865f000a199405a83290ba6393205ac0050cc2197c33281611636173c595810881670044013802b0cc209fc00286630d3210d4242809f85a6018480480e1005f009c04f8c57189a0ab4629402b816600bc0158c350022009c6b38d1b19fa370427382dd091e02d465d402f802200ba070c6610cbe198c4b68971128a466c4b1402f804e36f413f402b805600bc0158011004e080a017c02f1b76197c33181e90ace31cc1eb402f804e3cec3da8d7a805730d407080b30022009c14280271ace364c01584f50d2a197c33186990cca0fdc67e802f039e0f740a2816d04b2132c0d58681207d03860088d1a81b7001433180ff13ed02ce61a8db5012f1a5434c800500aa37fc025809180ba132a047c027017602cc62b40898456268a008c08f011200140488011186a015401a822504d234dc01680271ace19942738cbb00d633f40a6814b0dc501ae0138d6701761a5434c814521b2015c265873119f900460488089000a009c330865f088e002c221809704d216846168c1109ce300c00890d9071a2ffc60480e518420bf428c88a307ad004600280890cc2190434a865f0cc6199404d80770e4a0044093806b01b6031644c849c812302240488c24812f1984321863f0cbe002c13485be81230014330865f1b4601540058d9d04d216842738caf0122026c0a68cee8123009c6ac8d2b05b2001402a8d9d0176051486c8f6d191a33bc7f89074811302246b8808f809a37fa044cc1d1afe020e223800480ab112428540359b3a111c6da4027806a009c330866300aa0cac047809104da30746bf844d087e0a4c002922d0632111c04480831ae1024601a853b004e01543218627069101de048844700ed02460a48c2502a63232047c0350656015413c853b011e1c144b78088811f0c6445140898cc21a5432f86630d321994093809080ab0cb401ac0270c86015401a826d011100d6108802700aa0c8c197831b015e023c6868301018a197c332803511e5023e01380550c86099c044c629069100d632f85a10cc2198c04780e1012e0514456813f000a32a41f0841b129e0764044918b0982130c01a811304520d4431984a501f9025e32f809710a5038632f866311bd025e00286610d2a198c34c866501ee106c10e87551ae1023e32f866513f5015602a8027124a190c31f80c9151a2b5419940558cc21a5432f86630d32199402a809703c2079407080b7026633a4654820f245a051c4fe808e81c3015404b88ad0525025e18a83d680ab0154013864304da217202ac0271ada0aac32386410d2a197c34c821115d20ec407082bd18b6025c062805501de307432f8499011611b41cc40ef8c8618fc137858a818b198432f8be6812f197c3318ba080ab198434a865f0cc61a643328005083635c421a8453012e3f9402a821d0a321f3a04bc315032608f2047c1270439009e04b8027011e197c30687091b81025e299808f804e198432f800a804f025c13c808f004d0246295821c811f35fc3308090804f031404b8279065a197c5f88323004e35fc2d2808f1b05025e062865f012e0cb4077885306461d2c33086950cc61a643328281183a10c468880551fe60872077c0ef00c2346c1398d7e81df0cb404b80c5044a1d2c1404097865a18a406283230636025c1398005028a049469b8c351b82346c17380ef1b4611146da84df09ce36ec65d8cfd091e02d2077c6610cc610d423c84850d5a36b463481c9091a03ba092c005026e3f4c09241378cc2197c2218447181a304461c85890b4a295c7dd8bf0824b197c6d28d2b0b4a07ba04bc6610cca0a0404b844081e7012c39b40c584de09b40028c1d1afe111c7e98d7080ef300c83f8c08800b001435d8136800b04dc0029165000a04dc5828077018a2254505880f1b0a06d2062c077000a04dc3388155000e26640628ad901e62ce47ed90a10af6089484a847f14e103ce03b80c515b2001c4cc8a0b006608fa062c077000e26645058005026e4924582880e80ef001c5138b2f026e197c4dc833700ee2d2c073869d16720314459901306a6) (ReplayFast.packedGroup 6 0x48645d040d3800e27ea04ec09d11d102d68d2827f033a02d202bc057209100060008f1681a300040ff40cd8002132205fc00116e102f60008548816b00041b040b380020e82051c001217d027e0008de68137000469c409780020f3a048c0010e21023e00091a08117000449640898002350a03cc001244901de000892080d700041f7406780023f5a030c00104350176000862a80af0004164405180021a6a01fcab30d7227ea016c03f005a014201fc057005a00949198498805b00b40128237004a00b402e803f083e00b402e827504ee1d2410880010d4e4b141f8903320590176030805d00a301443e2406183060004016805d00c2090410886a7004a092448380070b2635d461584ef1bc50176012923304220094016805d08560e3409e926080bb060c02b84988087010c0519278805b00b401240578422009403f845500a238fc112800700ae3edc62340579c7e089403f8aba80a3204c002404f8002499c1b04025804a084201bc0010d4e17d40078ca11f86021c4fe8b7f21f21b843ab4025804a01841b740358b920012017c505000900b603084c50a6500ae115843c8053106400240278b9e0012008c41b0009003e0008bd8801709442be857f086649ca000c0110052000400786610c8618fc32f80270056002a013c029001e375c01386950d320242015c2710b7d00a60028027006a35c42218d7e804f000401386950d3218bc01484e70002003c33086430c7e197c01540298002003c33086430c7e197c0148011005736d400585bf04e235da008c001002100a60148001001e009c34a86990c5e031c2b3849e805300040078643005600a41388349022100a60158001004e003c0a2816f005236dc6af8cb31b6633d406682dd091e035a015c02d0056009c79d81750002009c34c86950c5e02d46bf402d8002009c34c86950c5e003c330865f1aee35fc65485df041e08740a38ce88057003c0b58d768053003c0b78036800300a400786950d320014016816f02d2000464884cb088600d46464001805a00a4007802b0d32009c00082d304e202fc155816302de051431f864500ba33d46af8cb31a6207d46c6888909e500ae13b800e8003003c014802d02d205bc002804f0cc2197c33180010056258c4a2841b005e017476d8d9c805f3b6c646402b801e00a40168169000243ec0e0838d009e009c0178c75190231c401582ad07ba31f462a8c88805f003c014802d02d2000487d81c1071a05bc0279001005601740138d5f00a20ab462a8d488003003c014802d02d205bc02781c700ae00bc000806700ba3452033c00f005200b40b481c7009e01dc0b780570cbe1994115838d10e2268c0d88c5500ba0142000c02718ea3204159800080af001400786610cbe198c3328963128a0fd420d8df7191900b60278029001e009c32f86630cca09dc87380cf0f9e00b413891bb0d32009c16986610d2a197c2658c751902323400085890566258a02ac0f702b501460138d8d1abe0f7467a404f80c2013c02e8029001e01440b78db480a3003c3318665019e21ca027c029001e1a5434c804f02d20184265404f800a003c01386950cc61a6433290e704ee033c2f2802d1902000463a8271099631e42e982d900f100de0b48c90805b003c331866502d2049a014cd7f005a197c0458005004e354c00786950d3200d46b884431aee177c26f8165018e168c10e8d7b19d232a424d8617006e02f40e88051019a41d423686e70dda429c84d90d70d7a440462d847d1ae61bc41fe848b1ada034c22c89a9040a33340148d40806b00d4007402d801e00b46b88035808237fa016c65f005a19846bf800b001e031c0028027088635dc2dd85190f2500b6330865f0cc612440028d7f086a35c403081048023009c784400f801e00140088449012d0046002800f09ea004461280e11869004600786610cc601740798bfe801f003c0168c2c801f003c01386610cc600440168d5f1b3a10d476d83ff09e211b4631883d24a632cc648809f1a2900b626f800e80230014223800f09be36d2007c02d000a022400886610cc6003c24884350069003e0448005005a003c01ac0550069003e016809b0112009c3308663086a12141ff883d24a6048480080db18c632440078cf4805b198c330802d0166191432f8011086a12441ff9253090a11e439b8019004e0484229853d0c8e42040e3818f054e00bc044892b0a4a0514273808f08da026c02781d100ae078c35f8c4100024264887404f83c63122016c0b3013600140448011009e111c0338cfd0cc6198432f8005092204142ad8447005a139c65d814d0efe06ac152826900d602ee13d884280cf001404480110166026c027844719fa02cc32f86630a4a05b400280890022026c02784470d2a1a64265809b03a2197c3318525028a02cc2738005011200440278447135a1afc84c8e00809f009c32f86631ab233bc05d804f09221494273814502da32bc8488c8c809f33bc32f8663009e149424d816d018632340078c5e809f013c24591fd1b31013e67784e7195e053424b80271ab2001402786170cc2197c32280d11b4a368c0338d8705fa02bc0f0853f19a637146cc852d1e4232340b688530ba220aa068c0270d2a1a6453b409b8112026c65b80d109ce36ca068c005011211246dd409b9b76009c6b180050cc2)))) (q (q (ReplayFast.packedGroup 6 0x3bc07c81108097447c099401781da071c06180170382012c03384870939012e82e809300e1005e07681c1004a071c5bb800d002e012c02e906d00e1012e07681c7004a12442ba850d092e07048b481e1040602ba023d1fd00a5008e7e980010ce20a2401180e71209008e00080310046129c7e98671008e0a2439c8513185e0e9c80b8033076e0a4c34880dd05bd00c600085130096008c0008fd30ce20a2429488a3093214bc0cb84270236129c38b80310259012e0008fd30ce20a242898bb7094e30bc38b8fd5114629ca023c1810083148457c403182fe01da011c00100961c5a000c023057200c421680011fa644ec916842b0046010406480c7009a222c023883507b1011e0118047019245a2026c23705bd011e01180b700c101060008031085a1272018c031080211e421c4031805a009c018800100461044081807b029900c6000800713f200b40118fd3084e00c40b480410302011c7dc8638808f00b42c1826100d242540b190591c81010600389f90a3e31fc07691e9022500c62428483004600c41198a97003d00c60118485090600b40188091003d00c620881031a3208943ab4023800224140168027027500060038001086600b4020804d085e011c7e984110572069c8d28285004616d4009805f0d1e39048698030802701640094031894e010400d8019031e06a41258eb9022e46c405a4023885e0ae42538433005a434c00b8e0b0342013410680070822069c8d28f2f00be063a000c0071fa6008c33a803100b619442bd800080b7008c39c8fd3004600c433a86170b42161c03f842b257a02840ae8e0b1ff2126c0d392611a3a1b741ec80b1018e1c8420a8f6b01a202641348173013205c405b80c107b60c4c91082d905b63d2a018cfd30cea129c39c842b0af64a3a011cfd308f210b42418427008e0834003867500b6098c13086ad0496008c0a08171030202d43528037065a32548eb84310d8616cc045803101e502d60b880b704ba133c04c405b9fa619d4216802d08f2040c2b9842700b62a9431280b500a6420a05acfd30cea011c2168427005a040c2b9805b154a18a42538007006e02d41c6851506b609f485580dc816b11e4216820d000e060409191eb016a31fa02dc02d000e0074125805b006e0cb421891ba80b7104405b86190b1d011e02d8047023a071a02dcfd300b6098413181290066433421f843900461ab40858191037d016e25381291fa60ffc7f687390066405423c8491090a06048f5804f04fe016c2d383491d6a2a942c18da102820644075405f820615cc2c78b6700bd01be084816700dd01862888060819f3464081407b96ce033c0c5807a813f05bc07f802c80c306040c289c702e20ffc7f68d750572129c12e84f101b203a404f80612235054e4e381710302388c0a985e91f31054e0c08e231e46271c267817102a63a9a0aac15121920552002c4ff0009066e2218004833313dc00241978a4e15620cac52708cd01ce29f8072831f150c039418d88c201ca0c5c55100e505fe0cf807282f7066c0394179896a01ca0bac4af00e5055e34680728253039c0c441258bde05e208dcd570ab1033605480cc81bf001c0a840d5800e03ba05fc0c701bd023e19c8337024901be0848d7d0235017e0a8822b02a9014609992ab027101167fa8102806f17bc01b8025064e1a948888491243e125c17b80af008a017a01bc6a50bde01bc01b805080df00e422a8059103a149435285ef02c2049c649805080b302fc3338039064e17bc02c8831011e19e4037902f0612124402f406f80e2119c1f1837480b33164037828700b200b488885f92542040a037d1bf0cce01cc05f83270d4a17bc3ba82cf04ee055c23e903919060694004403d81aa00cc081802d00de05d401e8021804204a2037d1fb00de083447f90af240603b40dd811082eb1a3c2f7848900ba079a016c02d17cd0276016809c807f00b401f4099805a02620b8c02d10a505be0168bf082db00b420e416b805a0e6a0b4c02d1395059e01683e482cb00b47ff4163805a22020b0c02d0f9d057e016870882bb00b42ea415b805a2d4a0acc02d14610556016893882a300b44e0414d805a2dd20a5c02d11cd05260168994828f00b44a24145805a25c209fc02d12b504f60168922827700b45fc4139805a2de209bc02d156504d60168bd2826700b45d04131805a245a092c02d140d04860168a92823700b44864113805a29aa088c02d11d1042601688f8820b00b44384103805a2fda07fc5c5000903f60168a6e81e700b44ba40ef805a27ea072c7bb00e5038681b88210646127a067c4a900e500b601682468197150403940bf806e094a05cc19703360b0a03dc53d00e5015e20b8004806f009434986910d1a01cc01b831f206e0b3402b83f707f22bf481c8467038205a40044057863e015c34883f70bfa45ec6634057806e1a4c18f82cd225a1a441ed83df07820f1c10383f7073e43cc38585a8806f1a4409d8691006e09d413b83f8806f061401b8691063e0fda01bc68d0d1e0aac1ed813107d209a4190829500f6021c15f83df026a43fc879839f1112115c37f861708ce032c245844e804b02e4019926d0cf20c7c8b4838f0d4e001c01b8025086a033c08d83fb017e015c0ef807b0939036e77a909481af493400240d3a0b601ca04ec0d3013a) (q (ReplayFast.packedGroup 6 0x3dc0334019800e003c00c80210007001c077813b001e00dc001804a80430e340b0401d802e003a00cc13b18b2003a009c199001b0044006400f801e04cc00480d50222476409b400f801e007c001400f86ba04dc03a80d480130024001400b8d72001c005400d804e2192004c007001200040994009803e03bc08880f900b5000e06a80fd0002002405381030032000c2f88697001a05c49248132801b000428c8133027215b42a285310315002600480d500020d3c005c04d0265002602d80d4800300c400480ef007e14540188013004200048fd80b70d1e0074005809f0686043461d4001804200c401f85150a2200040198059240602dc1e8835d1e3500060048013004217b4018801d005a000401c8109029248bc7088102800300c401f8515003a002c04f8675005a129c05b83d106ba35bc0278f3d0b1200047c340098042004c018803f0a2a05c4288801d0016027c33a802d094e003c01980191306002405b83d106ba35bc0278f3d045604fc80c813c801317b40a782ff02ae01941968c952362024c04a8889001a0022007c34f004200c401f8515003a00b42538023001e302c01b8042804700c41a78021002600fc28a8511003a00b42538c0b007a010a010c031003a0084253802d0016009c0038022804300fc0058031003a00b40138113000e27e428a81710066011a009c031007e14540b88511003a00b400580270026001c0a68029007600cc010403b807600b2009c031003a002c00980408087001c03740418082001c079802d0206346411580ee808300b4014858902b2001c6588150807f00c400584a70002134201dc169019d008e0348144804300c400e802d0016009c00981650092052a005c031003a002c1128040801f00c405b835d07a235bc01080970045002e0038071001600c405b800f00e500869018f1a801f002c01880b7003a008401f806b001e054c0c1400f816e00b43549203001e01847854021806200fc005806b003a1244038828e801701c401f806b001617d424181830075002e018806b007e008425380450306134485780ed0bbe002c4519069007603bc025803102e2003c18f82d300860fac192403b803a00c401680610075002e85780ed030600c40c3801d02e200b401b91fb001609344f08a9d0209011600b803f00d61214208801d00622a5c01680610b2100fe018801d005a00fc2088044807f007401890af01da006401f407386ba34fa035c073093200c400e8013005a01ac014815480e700c4077801d030610446ba80ed0062329c0164071803a23fc208803100d70114016406182e201bc11589e1020a01260178a9c808300b46b4810280470b0400ec0411aea327424c8041094e135c2f580310082012428a8171003a008c05f82e2803b018401880490a2a17ac0c48041193a35d425384e90286007407180711cfe001c32885cd1d0e01bc7fc8023054639b4052806b016d01c68a88001048101860208c9d1aea382a024cc7f008300c403080710082062403f80730092316490180011e4501ce2f58dbf13a501060208817025d01c647f842b020e4984030c1c5008230fc1c840479b0a052a020c041066a00c4076835501a901060208499030610ac22080470fdd010600b849880631c5c03088f712e6129c28981a906c613443398041000e1a0c0308cdf006213cc8b1914520d2048c05680a9006626ec19980651fa60dd402782de8063144c1b184a7035219cc020868300c211048078691006200cc4dd8da1009e09841a482f10c2100c6289836300e201042a284a70352134400380ed00c2337c109803103d23bf2018d279010200c44a08893005e1582018d20300623caa038c67305110106339804080c313743398513187a15ec21f86970d22040438b400b81da042435c81308007000c00581330946006408180fd000e03bc6588337044a370c038400b80320184112801f0b3219640054061800e01840774069981627e2033c45502e1006e01389688033006400f838b0059006600f806702f6006432d818f08ca006c034401982f63f9c00c8069997a070a033c06901be019c00f802d044201a411584f506b210f407684bf18fe056a034c103005a007c110806708a22fd403482b1005211d2034c5730b1a066c68c4067803e03ca030ccb101f9000e0bd801f0006195c32c864b0111000e0288003031601a2001c0510d1e019c00f800300e60cc40e186f500c20ed403b9059015606340464061a2ee01f40c68d0324f1000e00f865b02f20ed43748fe708ca158c03e802d0386000c2ce4051814e007e081807b00c200940458c5502f6064c0be87f91d9e007c028408b80c2009400f808b075e0a6c030807b02f6023c081819302fa3f0411e8138811701ec0bd808b011f128c099408b868603bc03d83ad066a05ec0be810306a63f041128cf1027101ee4fe80610d1e028c062406180c204e408c802d00f6022c0ba8033031e05ac2b5408b80c2040c09c8451023200b409c8471006605aa03dc17b02fa0184081803300a10186043809b00c21aa400389fd038e00cc04385f5013a02e203bc7b5076501c6850816e80d305ec0654061810e0494356819313f9017e27d918c80bb408c046405780ae4132025c08f06a9005e206804b002e016e6be80fc8097103406a4017881a005c003804b009b) (ReplayFast.packedGroup 5 0xdc02080170086047a00dc0530002007c00d80170039007e00180191085006e001801f002e313c00d405f800228fa028d2d5005f000401780190fa2005c4f081f70f821592018d07d0029000e001800a802b055c028400b8032002a006c0010025002e00b800b10a200040058007001a00c402f82ab0eba20a43e885870fc231ec05083370822211c426918b2506370c07d80f1094a0054658405f8fa21f8400087bf1052036c4f287e9014e1ec2018c00b0061003600b8001001620a4421883903320032015c02b0045002e003800100be01a400b800b0002017c07b803703ee0104021856480d3005c4f0806b09f601a2035c00113a101a6003812b13c207dc0174043800213d400e80430089017e003805f00d2005c00089e1003a313a034c05f005d019e0f6805480bf00046be8017147e017c52a406581063a5a031c001002200da006c8510002003441440618022413202ec08720920382029c0ff00223ef2001c0e70005003e007805280b7003c3b54059801e21ba028c1770005013e3758002809b1d64001404ba4ba000a024c5290005011e3418002808b403c00140438d3e000a020c673000500fe3388002807b1a74001403b801e2b8201cc00f113900de0078ad8806b003c3f64033801e1fca018c00f0ff900be00789a4805b003c3fa4029801e2b9a013c00f15e100960078a0e8047003c3d94021801e247200fc00f15d90076002802f1711006e001801b0d3a039c5e1801d01fe2f24338800716de20e40008b890022007a00ec0010006007400d80e71786001c4f0869d14aa48ec03c895c803f2e240058005098d007600780030036039c5e18b890022001c03183d11f1e3e841c987551072002c755401b800e000400e8bd11712007c00d841124ee090c2f8895d1fb62f2401a800f17a22b9496585fb1799006e0018b8913c2413400d401f97122f445e18011004e0e2200ec9e111a60004009800301f24634002801ba5b620e200cd2db0005005e35d80028027000c96d800713a221cc6be8a3e801f41cc001400b80da2782004c083098d000e00080d50006002409b40038016004c00f81370026153c00980030c2e003c01284988027003c00b8133026a004c028834f003615ec00c8e6102e2003c0cc855f0a8a4634076801d049208dc0108597082241f40ab80e524c20d3405e4021871a1a5c2f8805d038d00761c690a1133e17c496281c7021e0b1a00dc0030c2e057c0b6401980a204da009c0130006006c0164013801e005c016822b0006051c009813e8007003c09d8037003a006402880d50006051c0909095044a08ac71f802c80070354001813b001e))) (q (ReplayFast.packedGroup 4 0x140178009002600449004009800a00343d88011209a00ba002c001001200bc0098019000a22d402b87a8800b002c0008019024e1f240048013005e006c00e80051076485c02440058002004c0178005234d0076000801d005e02ec00281ed00ca019a004c0190002008c00f80170016006c017801300421f243d4812700b201540048e968047000400f8013005e03e400d800b231a008627a8199009212445de401f8016000400f801300220064000801b002600bc38a918a803f0034008804909ea41f40ab804a803b00040158029006e006c0178021003e009c01c80f900820074016401f805e007c000801900b600fc02284f50059008600f8025007e011427a801f0016008401480b3005e00640198031005e03d4011403380020064248805c8063000401b80f7005b000401b8063098d00960008037003600bc00c802d24920092015c6170015008600b800b000200a401b8011003600ac01d804909ea00c40008037005e008426391a720fa03b463588d301a62a7a015c001005200dc008802b0002007c01b802f009e413401a402b8056005400080d7006d00ae0008029006e004400c8001006e00bc826802a805300a400c80328053002c000801b005200dc01f801d00a1007e01e800a803b13d4023401b8002006400d88290002) (q (ReplayFast.packedGroup 2 0x65400780cd24b6082c112907101090026006800b009213d40028221000200bc0088019098e03dc07a87be80030014017800b0012005c02f8337196235f4944822501da00046508114801b004c00d800c80270064017801b17b60184423400580320012000c001128d00360008b96801300045c840058002) (ReplayFast.packedGroup 1 0x38003005e0034000800b009213d4002801925aa210a002c00d0016012427a8001000a00bc0088009002a006402680330c16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39451 : (runProg 6 (evenMask 217) (s39451,get4 s39451 0) p39451).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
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
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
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
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h80 h84 h91 h94 h99 h100 h104 h107 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u103 := (R u104 (R u99 (R u71 Z2010 71) 99) 104)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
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
  have good : Claims4 f s39451 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4839 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z783,(R Z5423 u91 91),Z783,Z783⟩,⟨(R u65 Z1692 65),Z5960,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2831,Z6775,Z2831,Z2831⟩⟩,⟨⟨Z290,(R (R Z4962 u91 91) u117 117),Z290,Z290⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5526 u100 100),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1957,Z6126,Z1957,Z1957⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7051 u116 116),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z466,(R Z5212 u91 91),Z466,Z466⟩,⟨Z1182,(R Z5656 u100 100),Z1182,Z1182⟩,⟨Z2258,(R Z6348 u80 80),Z2258,Z2258⟩,⟨Z3488,Z7352,Z3488,Z3488⟩⟩,⟨⟨Z606,(R Z5322 u91 91),Z606,Z606⟩,⟨(R u84 Z1431 84),Z5769,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2547 121),(R (R Z6564 u28 28) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4463,Z7719,Z4463,Z4463⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4863,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5450 u91 91) u100 100) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1734,Z5994,Z1734,Z1734⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z6844 u28 28),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z314 7),Z4989,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1070 u69 69),Z5575,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2083,Z6180,Z2083,Z2083⟩,⟨(R u126 Z3303 126),Z7107,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z486,(R Z5243 u117 117),Z486,Z486⟩,⟨(R u84 Z1220 84),(R Z5685 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2284,Z6404,Z2284,Z2284⟩,⟨Z3547,(R (R Z7449 u28 28) u80 80),Z3547,Z3547⟩⟩,⟨⟨(R Z646 u69 69),Z5349,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5788 u63 63) u127 127),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2613,Z6620,Z2613,Z2613⟩,⟨(R Z4736 u91 91),(R Z7774 u116 116),(R Z4736 u91 91),(R Z4736 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4892,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z902 84),(R Z5481 u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R u99 (R Z1814 u67 67) 99) u100 100) u103 103),Z6034,(R (R (R u99 (R Z1814 u67 67) 99) u100 100) u103 103),(R (R (R u99 (R Z1814 u67 67) 99) u100 100) u103 103)⟩,⟨(R u121 Z2950 121),Z6892,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5020 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1109,(R (R (R Z5597 u63 63) u100 100) u127 127),Z1109,Z1109⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6234 u80 80),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3352,(R Z7198 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u107 Z532 107),(R Z5273 u117 117),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u57 Z1254 57),(R (R (R Z5701 u63 63) u100 100) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2345 u110 110),(R Z6454 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3756,(R (R Z7529 u28 28) u116 116),Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5371,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1564,Z5841,Z1564,Z1564⟩,⟨Z2667,(R Z6710 u116 116),Z2667,Z2667⟩,(R Z4787 u100 100)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4935,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z947 84),(R Z5500 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1902,Z6080,Z1902,Z1902⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6957 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z5048,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1143 7),Z5633,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2221 107),(R Z6296 u80 80),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3413,(R Z7253 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z576,(R Z5299 u117 117),Z576,Z576⟩,⟨(R Z1336 u94 94),Z5736,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6520,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z4115,(R Z7628 u116 116),Z4115,Z4115⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5402 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z5859 u63 63) u117 117) u127 127),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2738,(R Z6746 u116 116),Z2738,Z2738⟩,(R (R (R Z4812 u63 63) u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4845 u100 100) u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z817 1),(R (R (R Z5430 u63 63) u91 91) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5970 u80 80),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2851 u63 63),(R Z6785 u80 80),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z294 u69 69),Z4966,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1025,(R (R (R Z5531 u63 63) u100 100) u127 127),Z1025,Z1025⟩,⟨(R Z1975 u110 110),Z6134,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3121 u116 116),(R Z7071 u80 80),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z472,(R (R Z5218 u91 91) u117 117),Z472,Z472⟩,⟨Z1198,(R Z5661 u100 100),Z1198,Z1198⟩,⟨Z2262,Z6358,Z2262,Z2262⟩,⟨Z3500,(R Z7375 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z620,(R (R (R Z5326 u63 63) u91 91) u127 127),Z620,Z620⟩,⟨(R u84 Z1435 84),(R (R Z5773 u63 63) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2576,Z6572,Z2576,Z2576⟩,⟨Z4583,(R Z7735 u28 28),Z4583,Z4583⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4867 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z873,(R Z5457 u91 91),Z873,Z873⟩,⟨Z1744,Z6006,Z1744,Z1744⟩,⟨(R u104 Z2914 104),(R Z6854 u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4996 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5581 u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u121 Z2115 121),(R Z6194 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3315 u127 127),Z7137,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z490,(R Z5251 u100 100),Z490,Z490⟩,⟨Z1224,(R (R Z5689 u100 100) u117 117),Z1224,Z1224⟩,⟨Z2306,Z6416,Z2306,Z2306⟩,⟨Z3609,(R Z7457 u80 80),Z3609,Z3609⟩⟩,⟨⟨(R Z651 u69 69),(R Z5353 u100 100),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1485,(R (R Z5827 u63 63) u127 127),Z1485,Z1485⟩,⟨Z2626,Z6660,Z2626,Z2626⟩,⟨Z4745,Z7814,Z4745,Z4745⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4898 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z906 84),(R (R (R Z5487 u63 63) u91 91) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1838,(R Z6042 u80 80),Z1838,Z1838⟩,⟨(R u121 Z2954 121),Z6898,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5036,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1121,Z5605,Z1121,Z1121⟩,⟨Z2164,Z6248,Z2164,Z2164⟩,⟨Z3359,Z7211,Z3359,Z3359⟩⟩,⟨⟨Z548,Z5285,Z548,Z548⟩,⟨(R u121 Z1279 121),(R Z5705 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2405,Z6478,Z2405,Z2405⟩,⟨Z3800,(R Z7568 u28 28),Z3800,Z3800⟩⟩,⟨⟨Z705,Z5377,Z705,Z705⟩,⟨(R Z1579 u63 63),(R (R Z5846 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2672,Z6719,Z2672,Z2672⟩,Z4793⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4945,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z998 84),(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6094 u116 116),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u57 Z3020 57),(R Z6992 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5056 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1149 7),(R Z5639 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2225 107),(R (R Z6310 u28 28) u80 80),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3425,(R Z7263 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z586,(R (R Z5306 u63 63) u127 127),Z586,Z586⟩,⟨(R Z1340 u94 94),Z5741,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u104 Z2488 104),(R Z6528 u116 116),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z4271,Z7639,Z4271,Z4271⟩⟩,⟨⟨(R u71 Z751 71),Z5406,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1637,(R Z5863 u117 117),Z1637,Z1637⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6752,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R (R Z4825 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4849,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R Z5441 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z5978,Z1712,Z1712⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z6795,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4975 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1044,Z5546,Z1044,Z1044⟩,⟨(R u104 Z2070 104),Z6154,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u126 Z3195 126),(R Z7076 u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z478,Z5222,Z478,Z478⟩,⟨Z1206,(R Z5667 u100 100),Z1206,Z1206⟩,⟨(R u107 Z2269 107),Z6368,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3506,(R Z7425 u80 80),Z3506,Z3506⟩⟩,⟨⟨Z626,Z5333,Z626,Z626⟩,⟨Z1439,(R (R Z5778 u63 63) u127 127),Z1439,Z1439⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6592,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4671 u63 63) u127 127),(R Z7740 u28 28),(R (R Z4671 u63 63) u127 127),(R (R Z4671 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4883,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z888 u20 20),(R Z5462 u91 91),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1757,Z6018,Z1757,Z1757⟩,⟨(R u57 Z2939 57),Z6884,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,(R Z5000 u100 100),Z334,Z334⟩,⟨Z1082,(R (R Z5585 u63 63) u127 127),Z1082,Z1082⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6212,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3320,Z7159,Z3320,Z3320⟩⟩,⟨⟨Z514,(R Z5256 u100 100),Z514,Z514⟩,⟨Z1228,(R Z5693 u100 100),Z1228,Z1228⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6434,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3661,(R (R Z7477 u80 80) u116 116),Z3661,Z3661⟩⟩,⟨⟨Z657,(R Z5358 u100 100),Z657,Z657⟩,⟨(R Z1496 u94 94),(R Z5832 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u99 Z2651 99),Z6672,(R u99 Z2651 99),(R u99 Z2651 99)⟩,(R (R Z4750 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4902 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z910,(R Z5491 u91 91),Z910,Z910⟩,⟨Z1879,Z6052,Z1879,Z1879⟩,⟨(R u121 Z2958 121),Z6905,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z395 1),Z5040,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1127 u94 94),Z5610,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2183 u110 110),Z6260,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3376,Z7227,Z3376,Z3376⟩⟩,⟨⟨Z555,(R (R Z5291 u63 63) u127 127),Z555,Z555⟩,⟨Z1296,Z5714,Z1296,Z1296⟩,⟨(R u107 Z2428 107),Z6492,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3825,(R Z7588 u28 28),Z3825,Z3825⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5381 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5851 u63 63) u127 127),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2680,Z6732,Z2680,Z2680⟩,(R (R Z4798 u63 63) u127 127)⟩⟩,⟨⟨⟨Z259,Z4950,Z259,Z259⟩,⟨(R u84 Z1004 84),(R Z5509 u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z6110 u80 80),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3046 121),Z7012,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z450,Z5200,Z450,Z450⟩,⟨(R u71 Z1165 71),Z5644,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 (R u99 Z2233 99) 107),(R Z6320 u80 80),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3443,(R (R Z7297 u28 28) u80 80),Z3443,Z3443⟩⟩,⟨⟨(R Z593 u80 80),Z5310,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1358,(R Z5748 u117 117),Z1358,Z1358⟩,⟨(R u57 Z2509 57),(R Z6538 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R (R Z4311 u63 63) u127 127),(R Z7651 u28 28),(R (R Z4311 u63 63) u127 127),(R (R Z4311 u63 63) u127 127)⟩⟩,⟨⟨Z772,(R Z5412 u117 117),Z772,Z772⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5868 u63 63) u127 127),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u126 Z2815 126),Z6758,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4857,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R (R Z5446 u91 91) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1724,Z5986,Z1724,Z1724⟩,⟨Z2885,Z6818,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z306 7),Z4983,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1050,(R (R Z5565 u63 63) u127 127),Z1050,Z1050⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R Z6164 u116 116),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u126 Z3204 126),Z7083,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z482,(R (R Z5234 u63 63) u127 127),Z482,Z482⟩,⟨(R u84 Z1213 84),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u107 Z2275 107),Z6392,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3522,(R (R Z7442 u80 80) u116 116),Z3522,Z3522⟩⟩,⟨⟨Z632,(R Z5340 u100 100),Z632,Z632⟩,⟨Z1458,(R Z5784 u117 117),Z1458,Z1458⟩,⟨(R Z2608 u116 116),Z6606,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨(R (R (R Z4719 u63 63) u117 117) u127 127),(R (R Z7764 u28 28) u116 116),(R (R (R Z4719 u63 63) u117 117) u127 127),(R (R (R Z4719 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4888 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z895,(R (R Z5469 u91 91) u117 117),Z895,Z895⟩,⟨(R Z1761 u100 100),Z6026,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2946 57),Z6888,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z339 7),Z5015,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5593 u100 100),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2136,Z6224,Z2136,Z2136⟩,⟨Z3324,(R Z7186 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R Z518 u43 43),Z5266,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u57 Z1242 57),(R (R (R Z5697 u63 63) u100 100) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2336,(R Z6444 u116 116),Z2336,Z2336⟩,⟨Z3729,(R Z7510 u116 116),Z3729,Z3729⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z5362 u63 63) u100 100) u127 127),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1553,(R (R Z5836 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2657,Z6700,Z2657,Z2657⟩,Z4779⟩⟩,⟨⟨⟨Z163,Z4929,Z163,Z163⟩,⟨(R Z941 u20 20),(R Z5496 u91 91),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1893,Z6060,Z1893,Z1893⟩,⟨(R u121 Z2962 121),Z6923,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z415 65),Z5044,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1135 7),(R (R Z5616 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2188 u110 110),Z6280,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3385,Z7242,Z3385,Z3385⟩⟩,⟨⟨Z564,Z5295,Z564,Z564⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5732,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2451 u103 103) u127 127),Z6502,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3868,(R Z7594 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u7 Z722 7),Z5397,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5855,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R Z2692 u20 20),Z6739,(R Z2692 u20 20),(R Z2692 u20 20)⟩,(R Z4806 u91 91)⟩⟩,⟨⟨⟨Z270,(R Z4956 u91 91),Z270,Z270⟩,⟨(R u84 Z1013 84),(R Z5517 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 Z1951 104),Z6118,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3079,Z7042,Z3079,Z3079⟩⟩,⟨⟨Z459,Z5206,Z459,Z459⟩,⟨(R u71 Z1172 71),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2254,(R Z6338 u80 80),Z2254,Z2254⟩,⟨Z3470,Z7331,Z3470,Z3470⟩⟩,⟨⟨(R Z597 u80 80),(R Z5316 u91 91),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z5752 u63 63) u127 127),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2530,(R Z6556 u28 28),Z2530,Z2530⟩,⟨Z4369,(R Z7688 u28 28),Z4369,Z4369⟩⟩,⟨⟨Z778,(R (R Z5416 u63 63) u127 127),Z778,Z778⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5872 u63 63) u127 127),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2825,Z6765,Z2825,Z2825⟩,Z4835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4842 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z784,(R Z5426 u91 91),Z784,Z784⟩,⟨(R u65 Z1694 65),Z5962,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2837,Z6778,Z2837,Z2837⟩⟩,⟨⟨Z291,(R Z4963 u91 91),Z291,Z291⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5527 u100 100),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 Z1962 104),Z6128,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z3118 u116 116),(R Z7053 u80 80),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z467,(R Z5214 u91 91),Z467,Z467⟩,⟨Z1184,(R Z5658 u100 100),Z1184,Z1184⟩,⟨Z2259,Z6352,Z2259,Z2259⟩,⟨Z3489,(R Z7353 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z609,(R (R Z5323 u91 91) u117 117),Z609,Z609⟩,⟨Z1432,(R Z5770 u117 117),Z1432,Z1432⟩,⟨(R u121 Z2548 121),(R Z6566 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R (R Z4467 u63 63) u127 127),Z7729,(R (R Z4467 u63 63) u127 127),(R (R Z4467 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4864 u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z859,(R (R Z5451 u91 91) u100 100),Z859,Z859⟩,⟨Z1735,Z5996,Z1735,Z1735⟩,⟨(R u104 Z2907 104),(R (R Z6846 u28 28) u116 116),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4990 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z5576 u63 63) u127 127),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u57 Z2089 57),Z6184,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3304 126),(R Z7128 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z487,Z5245,Z487,Z487⟩,⟨(R u84 Z1221 84),(R (R (R Z5686 u63 63) u100 100) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2287,Z6408,Z2287,Z2287⟩,⟨Z3548,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3548,Z3548⟩⟩,⟨⟨(R Z647 u69 69),Z5350,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5822 u63 63) u127 127),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2617,(R Z6622 u116 116),Z2617,Z2617⟩,⟨Z4738,(R Z7792 u116 116),Z4738,Z4738⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4893 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z903 84),(R Z5483 u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1832,Z6036,Z1832,Z1832⟩,⟨(R u121 Z2951 121),Z6893,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5032 u117 117),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1112,Z5600,Z1112,Z1112⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6236 u80 80),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3353,(R (R Z7200 u80 80) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R (R Z540 u67 67) u91 91),Z5274,(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨(R u121 Z1268 121),(R (R Z5702 u100 100) u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2346 u110 110),(R Z6456 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3765,Z7531,Z3765,Z3765⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z5372 u63 63) u127 127),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1574,(R (R Z5842 u63 63) u127 127),Z1574,Z1574⟩,⟨Z2668,(R Z6712 u116 116),Z2668,Z2668⟩,Z4788⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4936 u63 63) u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z950 84),(R (R (R Z5502 u63 63) u91 91) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6086,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6961 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5050 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1145 7),Z5636,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2222 107),(R Z6300 u80 80),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3415,(R (R Z7255 u28 28) u116 116),Z3415,Z3415⟩⟩,⟨⟨Z580,Z5301,Z580,Z580⟩,⟨(R Z1337 u94 94),(R (R Z5737 u63 63) u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6522,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R (R Z4119 u63 63) u127 127),Z7629,(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨(R u71 Z746 71),Z5403,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5860,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6748,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4814 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4846 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R (R Z5431 u91 91) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5972 u80 80),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2858,(R Z6789 u80 80),Z2858,Z2858⟩⟩,⟨⟨(R Z295 u69 69),Z4971,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1027,(R Z5538 u117 117),Z1027,Z1027⟩,⟨(R u7 Z1992 7),Z6136,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3123 u116 116),(R (R Z7072 u28 28) u80 80),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z473,(R Z5219 u91 91),Z473,Z473⟩,⟨(R Z1203 u20 20),(R (R (R Z5662 u63 63) u100 100) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2264 u43 43),Z6360,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3501,(R (R Z7401 u28 28) u80 80),Z3501,Z3501⟩⟩,⟨⟨Z621,Z5327,Z621,Z621⟩,⟨Z1436,Z5774,Z1436,Z1436⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6580,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R Z4633 u117 117),(R Z7737 u28 28),(R Z4633 u117 117),(R Z4633 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4877,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z882,(R Z5459 u91 91),Z882,Z882⟩,⟨Z1746,Z6008,Z1746,Z1746⟩,⟨(R u104 Z2920 104),(R Z6872 u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4997 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1076,(R Z5582 u117 117),Z1076,Z1076⟩,⟨(R u121 Z2117 121),(R Z6196 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,(R Z7143 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z491,(R Z5253 u100 100),Z491,Z491⟩,⟨(R u84 Z1225 84),(R Z5690 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2308,Z6418,Z2308,Z2308⟩,⟨Z3610,(R (R Z7459 u80 80) u116 116),Z3610,Z3610⟩⟩,⟨⟨Z652,(R Z5355 u100 100),Z652,Z652⟩,⟨Z1487,(R Z5828 u117 117),Z1487,Z1487⟩,⟨Z2631,Z6664,Z2631,Z2631⟩,⟨Z4746,(R Z7817 u116 116),Z4746,Z4746⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4899 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z907,(R Z5488 u91 91),Z907,Z907⟩,⟨Z1871,(R Z6044 u80 80),Z1871,Z1871⟩,⟨(R u121 Z2955 121),(R Z6899 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z387,Z5037,Z387,Z387⟩,⟨(R Z1123 u94 94),Z5606,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2166,Z6252,Z2166,Z2166⟩,⟨Z3372,Z7216,Z3372,Z3372⟩⟩,⟨⟨Z550,Z5286,Z550,Z550⟩,⟨(R u121 Z1280 121),(R (R (R Z5706 u63 63) u100 100) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2423 u43 43),Z6480,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3821,Z7569,Z3821,Z3821⟩⟩,⟨⟨(R u7 Z707 7),(R Z5378 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1581,(R Z5848 u117 117),Z1581,Z1581⟩,⟨Z2674,Z6720,Z2674,Z2674⟩,Z4794⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4946,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z999 84),(R Z5506 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6100,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3022 57),(R Z6993 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z436,(R Z5193 u91 91),Z436,Z436⟩,⟨(R u71 Z1158 71),Z5641,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 (R u99 Z2226 99) 107),(R (R Z6312 u28 28) u80 80),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3427,(R Z7281 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z587,(R Z5307 u117 117),Z587,Z587⟩,⟨Z1352,(R (R Z5742 u63 63) u127 127),Z1352,Z1352⟩,⟨(R u104 Z2497 104),Z6532,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z4291,(R Z7641 u116 116),Z4291,Z4291⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5407 u63 63) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1639,(R Z5864 u117 117),Z1639,Z1639⟩,⟨(R u126 Z2809 126),Z6753,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4826 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4852,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5442 u63 63) u91 91) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1717,Z5980,Z1717,Z1717⟩,⟨(R (R Z2876 u103 103) u127 127),Z6802,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4978 u63 63) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1046,Z5549,Z1046,Z1046⟩,⟨(R u104 Z2071 104),Z6156,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 Z3197 126),(R Z7078 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z479,Z5227,Z479,Z479⟩,⟨(R Z1207 u20 20),(R (R Z5668 u100 100) u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 Z2271 107),Z6380,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3517,(R Z7430 u80 80),Z3517,Z3517⟩⟩,⟨⟨Z628,Z5334,Z628,Z628⟩,⟨(R u84 Z1440 84),(R Z5779 u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2596,(R Z6594 u116 116),Z2596,Z2596⟩,⟨(R (R Z4689 u63 63) u127 127),(R Z7742 u28 28),(R (R Z4689 u63 63) u127 127),(R (R Z4689 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4885 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z891 84),(R (R (R Z5463 u63 63) u91 91) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1758,Z6020,Z1758,Z1758⟩,⟨(R u57 Z2940 57),Z6885,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5001 u63 63) u100 100) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1088,(R (R Z5586 u63 63) u127 127),Z1088,Z1088⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6218,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3321,Z7177,Z3321,Z3321⟩⟩,⟨⟨(R Z515 u43 43),(R (R (R Z5257 u63 63) u100 100) u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1232,(R (R Z5694 u100 100) u117 117),Z1232,Z1232⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6436,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3663,(R (R Z7484 u80 80) u116 116),Z3663,Z3663⟩⟩,⟨⟨Z663,(R (R Z5359 u100 100) u117 117),Z663,Z663⟩,⟨(R Z1497 u94 94),(R Z5833 u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2652,Z6690,Z2652,Z2652⟩,Z4771⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4903 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z915,(R Z5492 u91 91),Z915,Z915⟩,⟨Z1883,Z6054,Z1883,Z1883⟩,⟨(R u121 Z2959 121),Z6906,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5041 u63 63) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1128 u94 94),Z5612,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2185 u110 110),Z6262,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3378,Z7229,Z3378,Z3378⟩⟩,⟨⟨Z557,Z5292,Z557,Z557⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5715,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2431,(R Z6494 u28 28),Z2431,Z2431⟩,⟨Z3850,(R Z7589 u28 28),Z3850,Z3850⟩⟩,⟨⟨(R u7 Z716 7),Z5390,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5852 u63 63) u127 127),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2683,(R Z6733 u80 80),Z2683,Z2683⟩,(R (R Z4801 u91 91) u100 100)⟩⟩,⟨⟨⟨Z267,(R (R Z4951 u63 63) u127 127),Z267,Z267⟩,⟨(R u84 Z1007 84),Z5510,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z6112 u80 80),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7025 u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z452,Z5201,Z452,Z452⟩,⟨(R u71 Z1167 71),(R (R Z5646 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2238 107),(R Z6328 u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3445,(R Z7298 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R Z594 u80 80),(R (R Z5311 u63 63) u127 127),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1359,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1359,Z1359⟩,⟨(R u57 Z2512 57),(R Z6546 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R Z4313 u91 91),Z7652,(R Z4313 u91 91),(R Z4313 u91 91)⟩⟩,⟨⟨Z774,(R Z5413 u117 117),Z774,Z774⟩,⟨(R Z1654 u94 94),(R Z5869 u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2816 126),Z6760,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4858 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R (R Z5447 u91 91) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1726,Z5988,Z1726,Z1726⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z6820,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z309 7),Z4985,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1051,Z5566,Z1051,Z1051⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),Z6168,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7084,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z483,(R Z5235 u100 100),Z483,Z483⟩,⟨(R u84 Z1215 84),(R Z5681 u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2278 107),(R Z6394 u116 116),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3524,(R (R Z7444 u28 28) u80 80),Z3524,Z3524⟩⟩,⟨⟨Z635,Z5341,Z635,Z635⟩,⟨Z1459,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1459,Z1459⟩,⟨(R Z2610 u116 116),Z6608,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨(R (R Z4729 u63 63) u127 127),(R Z7765 u28 28),(R (R Z4729 u63 63) u127 127),(R (R Z4729 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4889,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z897,(R Z5470 u91 91),Z897,Z897⟩,⟨(R Z1762 u100 100),Z6028,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2947 57),Z6889,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z340 7),Z5016,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1103,(R (R Z5594 u100 100) u117 117),Z1103,Z1103⟩,⟨Z2140,(R Z6226 u116 116),Z2140,Z2140⟩,⟨Z3325,(R Z7191 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z5267 u63 63) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u57 Z1244 57),(R (R Z5698 u100 100) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2339,Z6448,Z2339,Z2339⟩,⟨Z3732,(R Z7520 u116 116),Z3732,Z3732⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5366,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1554,(R (R Z5837 u63 63) u127 127),Z1554,Z1554⟩,⟨(R u99 Z2658 99),(R Z6702 u116 116),(R u99 Z2658 99),(R u99 Z2658 99)⟩,(R Z4780 u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4930,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z942 u20 20),(R Z5497 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1894,(R Z6062 u28 28),Z1894,Z1894⟩,⟨(R u121 Z2963 121),(R (R Z6936 u28 28) u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z418 65),Z5045,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1137 7),(R Z5628 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2216 107),Z6284,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3386,Z7244,Z3386,Z3386⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z5296,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨Z1317,Z5733,Z1317,Z1317⟩,⟨Z2454,Z6504,Z2454,Z2454⟩,⟨Z4043,(R (R Z7595 u28 28) u116 116),Z4043,Z4043⟩⟩,⟨⟨(R u7 Z723 7),Z5398,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1606,(R (R Z5856 u63 63) u127 127),Z1606,Z1606⟩,⟨Z2731,Z6742,Z2731,Z2731⟩,(R Z4808 u91 91)⟩⟩,⟨⟨⟨Z287,(R Z4959 u91 91),Z287,Z287⟩,⟨(R u84 Z1017 84),(R (R Z5520 u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 Z1953 104),Z6120,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7043 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z460,(R (R Z5207 u63 63) u127 127),Z460,Z460⟩,⟨(R u71 Z1174 71),Z5650,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2255,(R Z6340 u80 80),Z2255,Z2255⟩,⟨Z3471,Z7332,Z3471,Z3471⟩⟩,⟨⟨(R Z598 u80 80),(R Z5317 u91 91),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5766,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u121 Z2535 121),(R Z6558 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R (R Z4419 u63 63) u127 127),(R Z7693 u28 28),(R (R Z4419 u63 63) u127 127),(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨Z779,(R (R Z5417 u63 63) u127 127),Z779,Z779⟩,⟨Z1659,Z5954,Z1659,Z1659⟩,⟨Z2826,Z6767,Z2826,Z2826⟩,Z4836⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4843 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,(R (R Z5427 u91 91) u117 117),Z811,Z811⟩,⟨(R u65 Z1695 65),Z5964,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2848,(R Z6782 u80 80),Z2848,Z2848⟩⟩,⟨⟨Z292,(R Z4964 u91 91),Z292,Z292⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5529 u100 100),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 Z1963 104),(R Z6130 u28 28),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z3119 u116 116),(R Z7058 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z469,(R Z5215 u91 91),Z469,Z469⟩,⟨Z1196,(R (R Z5659 u100 100) u117 117),Z1196,Z1196⟩,⟨Z2260,Z6354,Z2260,Z2260⟩,⟨Z3495,(R Z7354 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z615,(R Z5324 u91 91),Z615,Z615⟩,⟨Z1433,Z5771,Z1433,Z1433⟩,⟨(R Z2556 u117 117),(R Z6568 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨(R Z4539 u117 117),(R Z7732 u116 116),(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨Z35,Z4865,Z35,Z35⟩,⟨Z864,(R (R Z5452 u91 91) u100 100),Z864,Z864⟩,⟨Z1736,Z5998,Z1736,Z1736⟩,⟨(R u104 Z2912 104),Z6848,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4992 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5578,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u57 Z2091 57),Z6188,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3305 126),(R Z7133 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z488,(R (R Z5246 u63 63) u127 127),Z488,Z488⟩,⟨Z1222,(R Z5687 u100 100),Z1222,Z1222⟩,⟨(R Z2294 u100 100),(R Z6410 u28 28),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3550,(R (R Z7452 u28 28) u80 80),Z3550,Z3550⟩⟩,⟨⟨(R Z649 u69 69),(R (R Z5351 u63 63) u127 127),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5823,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2620,Z6626,Z2620,Z2620⟩,⟨(R Z4739 u100 100),(R Z7796 u116 116),(R Z4739 u100 100),(R Z4739 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4895,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z904 84),(R Z5485 u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1833,Z6038,Z1833,Z1833⟩,⟨(R u121 Z2952 121),Z6895,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z366 71),Z5034,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1114,Z5602,Z1114,Z1114⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6240,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3355,Z7203,Z3355,Z3355⟩⟩,⟨⟨Z546,Z5275,Z546,Z546⟩,⟨(R u121 Z1270 121),(R (R Z5703 u100 100) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2401,Z6460,Z2401,Z2401⟩,⟨Z3795,(R Z7562 u116 116),Z3795,Z3795⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5375,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1577 u63 63),Z5844,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2669,Z6713,Z2669,Z2669⟩,Z4789⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R Z4937 u91 91),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R (R Z969 u67 67) u91 91),(R (R Z5503 u91 91) u117 117),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6090,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6980 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5052 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1146 7),(R (R Z5637 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 (R u99 Z2223 99) 107),(R Z6304 u80 80),(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,⟨Z3422,(R Z7256 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z581,(R (R Z5302 u63 63) u127 127),Z581,Z581⟩,⟨Z1338,Z5738,Z1338,Z1338⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6524,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z4221,(R Z7632 u116 116),Z4221,Z4221⟩⟩,⟨⟨(R u71 Z748 71),(R Z5404 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z5861 u63 63) u127 127),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6749 u80 80),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4847 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z825 1),(R Z5436 u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1703 65),Z5974,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R Z6791 u80 80) u116 116),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R Z296 u69 69),Z4972,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1032,(R (R Z5541 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u7 Z1993 7),Z6138,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7073 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z476,(R Z5220 u91 91),Z476,Z476⟩,⟨(R Z1204 u20 20),(R Z5665 u100 100),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R Z2265 u43 43),(R Z6362 u28 28),(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3503,(R Z7407 u80 80),Z3503,Z3503⟩⟩,⟨⟨Z623,(R Z5328 u100 100),Z623,Z623⟩,⟨(R u84 Z1437 84),Z5776,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6586,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4643,(R Z7738 u28 28),Z4643,Z4643⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4881,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z885 u20 20),(R (R Z5460 u91 91) u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1755,Z6014,Z1755,Z1755⟩,⟨(R u104 Z2924 104),(R Z6879 u116 116),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4998 u100 100) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1077,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1077,Z1077⟩,⟨(R u121 Z2119 121),Z6200,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,Z7148,Z3318,Z3318⟩⟩,⟨⟨Z492,(R (R Z5254 u100 100) u117 117),Z492,Z492⟩,⟨(R u84 Z1226 84),(R Z5691 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2310,Z6420,Z2310,Z2310⟩,⟨Z3613,(R Z7464 u80 80),Z3613,Z3613⟩⟩,⟨⟨Z653,(R Z5356 u100 100),Z653,Z653⟩,⟨Z1490,Z5829,Z1490,Z1490⟩,⟨(R (R Z2636 u35 35) u179 179),(R Z6666 u116 116),(R (R Z2636 u35 35) u179 179),(R (R Z2636 u35 35) u179 179)⟩,⟨Z4748,(R Z7851 u116 116),Z4748,Z4748⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z908,(R Z5489 u91 91),Z908,Z908⟩,⟨Z1873,Z6046,Z1873,Z1873⟩,⟨(R u121 Z2956 121),Z6900,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5038 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1124 u94 94),(R (R Z5607 u63 63) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2171,(R Z6254 u28 28),Z2171,Z2171⟩,⟨Z3373,(R Z7217 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z551,(R Z5288 u117 117),Z551,Z551⟩,⟨(R Z1282 u91 91),(R (R (R Z5707 u63 63) u100 100) u127 127),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2425 u63 63),Z6484,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3823,(R Z7578 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u7 Z710 7),Z5379,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1582,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1582,Z1582⟩,⟨Z2677,Z6727,Z2677,Z2677⟩,(R Z4795 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4947,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1001 84),(R (R (R Z5507 u63 63) u91 91) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1924,Z6104,Z1924,Z1924⟩,⟨(R u57 Z3033 57),(R (R Z6999 u28 28) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z440,Z5195,Z440,Z440⟩,⟨(R u71 Z1161 71),(R (R Z5642 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 (R u99 Z2230 99) 107),(R Z6316 u80 80),(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨Z3428,(R Z7288 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z588,(R Z5308 u117 117),Z588,Z588⟩,⟨Z1353,Z5744,Z1353,Z1353⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z6534 u28 28),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨(R Z4299 u117 117),(R Z7648 u28 28),(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩,⟨⟨Z770,Z5409,Z770,Z770⟩,⟨Z1641,Z5866,Z1641,Z1641⟩,⟨(R u126 Z2812 126),(R Z6754 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R (R Z5443 u91 91) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1718,Z5982,Z1718,Z1718⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6806,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4979 u100 100),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1047,(R (R Z5550 u63 63) u127 127),Z1047,Z1047⟩,⟨(R u104 Z2072 104),Z6160,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u126 Z3200 126),(R Z7079 u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z480,(R Z5231 u117 117),Z480,Z480⟩,⟨(R u84 Z1209 84),(R Z5669 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 Z2272 107),Z6386,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3519,(R (R Z7434 u28 28) u80 80),Z3519,Z3519⟩⟩,⟨⟨Z629,Z5338,Z629,Z629⟩,⟨(R Z1443 u91 91),Z5780,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨Z2605,(R Z6596 u116 116),Z2605,Z2605⟩,⟨(R (R Z4691 u63 63) u127 127),(R Z7755 u28 28),(R (R Z4691 u63 63) u127 127),(R (R Z4691 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4886,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z892 84),(R Z5466 u91 91),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1759 u100 100),(R Z6022 u116 116),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z2941 57),(R Z6886 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z336 7),Z5006,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5588 u100 100),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2126 121),Z6220,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,(R Z7178 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z516 u43 43),Z5261,(R Z516 u43 43),(R Z516 u43 43)⟩,⟨Z1235,(R Z5695 u100 100),Z1235,Z1235⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6440,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3666,(R (R Z7488 u80 80) u116 116),Z3666,Z3666⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5360 u100 100),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1498 u94 94),(R (R (R Z5834 u63 63) u117 117) u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u99 Z2655 99),(R Z6694 u116 116),(R u99 Z2655 99),(R u99 Z2655 99)⟩,(R Z4772 u100 100)⟩⟩,⟨⟨⟨Z141,Z4923,Z141,Z141⟩,⟨(R Z938 u20 20),(R (R (R Z5493 u63 63) u91 91) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1885,Z6056,Z1885,Z1885⟩,⟨(R u121 Z2960 121),Z6913,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z398 1),Z5042,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1129,(R Z5613 u117 117),Z1129,Z1129⟩,⟨Z2186,Z6264,Z2186,Z2186⟩,⟨Z3382,Z7234,Z3382,Z3382⟩⟩,⟨⟨Z559,Z5293,Z559,Z559⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5716 u63 63) u127 127),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2434 107),(R Z6496 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3854,(R Z7591 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u7 Z719 7),Z5395,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1603 u127 127),(R Z5853 u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2688 u20 20),Z6737,(R Z2688 u20 20),(R Z2688 u20 20)⟩,(R Z4802 u91 91)⟩⟩,⟨⟨⟨Z268,(R Z4952 u91 91),Z268,Z268⟩,⟨(R u84 Z1008 84),Z5513,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6114,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7036 u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z453,Z5203,Z453,Z453⟩,⟨(R u71 Z1169 71),(R Z5647 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2242,(R Z6334 u80 80),Z2242,Z2242⟩,⟨Z3446,(R Z7303 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R Z595 u80 80),(R (R Z5312 u63 63) u127 127),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1360,Z5750,Z1360,Z1360⟩,⟨(R u57 Z2515 57),(R Z6548 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨(R Z4319 u91 91),Z7656,(R Z4319 u91 91),(R Z4319 u91 91)⟩⟩,⟨⟨Z775,(R (R (R Z5414 u63 63) u117 117) u127 127),Z775,Z775⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R (R Z5870 u63 63) u117 117) u127 127),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u126 Z2818 126),(R Z6762 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),(R (R Z5448 u91 91) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1728,(R Z5990 u28 28),Z1728,Z1728⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6835,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z312 7),Z4986,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1054,(R Z5568 u117 117),Z1054,Z1054⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z6172,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R u126 Z3301 126),(R Z7093 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z484,Z5240,Z484,Z484⟩,⟨Z1217,(R Z5682 u100 100),Z1217,Z1217⟩,⟨Z2280,(R Z6396 u116 116),Z2280,Z2280⟩,⟨Z3545,(R (R Z7445 u28 28) u80 80),Z3545,Z3545⟩⟩,⟨⟨Z641,Z5346,Z641,Z641⟩,⟨Z1461,Z5786,Z1461,Z1461⟩,⟨Z2611,Z6614,Z2611,Z2611⟩,⟨(R (R Z4731 u63 63) u127 127),(R (R Z7768 u28 28) u116 116),(R (R Z4731 u63 63) u127 127),(R (R Z4731 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4890 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z899,(R Z5471 u91 91),Z899,Z899⟩,⟨(R Z1764 u100 100),Z6030,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6890,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u7 Z342 7),Z5018,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1105,(R Z5595 u100 100),Z1105,Z1105⟩,⟨Z2145,(R Z6228 u116 116),Z2145,Z2145⟩,⟨Z3326,(R (R Z7192 u28 28) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u107 Z523 107),Z5270,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u57 Z1245 57),(R Z5699 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2342 u110 110),Z6450,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3752,(R Z7522 u28 28),Z3752,Z3752⟩⟩,⟨⟨Z683,Z5368,Z683,Z683⟩,⟨Z1555,Z5838,Z1555,Z1555⟩,⟨(R u99 Z2659 99),(R Z6704 u116 116),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z4782⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4932,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z943,(R (R (R Z5498 u63 63) u91 91) u127 127),Z943,Z943⟩,⟨Z1895,Z6068,Z1895,Z1895⟩,⟨(R u121 Z2964 121),(R Z6937 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5046 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1139 7),(R (R Z5631 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 (R u99 Z2217 99) 107),(R Z6288 u116 116),(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,⟨Z3388,Z7247,Z3388,Z3388⟩⟩,⟨⟨Z574,(R (R Z5297 u63 63) u127 127),Z574,Z574⟩,⟨Z1322,(R Z5734 u117 117),Z1322,Z1322⟩,⟨Z2461,Z6512,Z2461,Z2461⟩,⟨(R (R Z4045 u63 63) u127 127),(R Z7596 u28 28),(R (R Z4045 u63 63) u127 127),(R (R Z4045 u63 63) u127 127)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5399 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1614,(R Z5857 u117 117),Z1614,Z1614⟩,⟨Z2732,Z6744,Z2732,Z2732⟩,(R (R Z4809 u91 91) u117 117)⟩⟩,⟨⟨⟨Z288,(R Z4960 u91 91),Z288,Z288⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5522 u100 100),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z1954 104),Z6122,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7047,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z461,(R (R Z5210 u91 91) u100 100),Z461,Z461⟩,⟨(R u71 Z1175 71),(R (R Z5651 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2256,(R (R Z6342 u80 80) u116 116),Z2256,Z2256⟩,⟨Z3472,Z7349,Z3472,Z3472⟩⟩,⟨⟨Z599,(R Z5319 u91 91),Z599,Z599⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z5767 u63 63) u127 127),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u121 Z2541 121),(R Z6560 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R Z4453 u117 117),(R Z7696 u28 28),(R Z4453 u117 117),(R Z4453 u117 117)⟩⟩,⟨⟨Z780,(R Z5418 u91 91),Z780,Z780⟩,⟨(R u1 Z1666 1),Z5956,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2828,Z6768,Z2828,Z2828⟩,(R (R Z4837 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4844 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R Z5429 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5968,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2850 u63 63),(R (R Z6783 u28 28) u80 80),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z293,(R (R (R Z4965 u63 63) u91 91) u127 127),Z293,Z293⟩,⟨Z1023,(R Z5530 u100 100),Z1023,Z1023⟩,⟨(R u104 Z1966 104),(R Z6132 u28 28),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3120,Z7059,Z3120,Z3120⟩⟩,⟨⟨Z470,(R Z5217 u91 91),Z470,Z470⟩,⟨Z1197,(R Z5660 u100 100),Z1197,Z1197⟩,⟨Z2261,Z6356,Z2261,Z2261⟩,⟨Z3498,(R Z7358 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z618,(R Z5325 u91 91),Z618,Z618⟩,⟨(R u84 Z1434 84),Z5772,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2560,Z6570,Z2560,Z2560⟩,⟨(R (R Z4551 u63 63) u127 127),(R Z7733 u28 28),(R (R Z4551 u63 63) u127 127),(R (R Z4551 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z869,(R (R (R (R Z5453 u63 63) u91 91) u100 100) u127 127),Z869,Z869⟩,⟨Z1743,Z6000,Z1743,Z1743⟩,⟨Z2913,Z6852,Z2913,Z2913⟩⟩,⟨⟨(R u7 Z317 7),(R Z4995 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5580 u63 63) u127 127),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6192,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3306 126),(R (R Z7135 u28 28) u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z489,(R Z5248 u100 100),Z489,Z489⟩,⟨Z1223,(R Z5688 u100 100),Z1223,Z1223⟩,⟨Z2295,(R Z6412 u28 28),Z2295,Z2295⟩,⟨Z3606,(R Z7453 u80 80),Z3606,Z3606⟩⟩,⟨⟨(R Z650 u69 69),(R Z5352 u100 100),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5826,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2622,Z6628,Z2622,Z2622⟩,⟨Z4741,(R Z7813 u116 116),Z4741,Z4741⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4897 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z905 84),(R Z5486 u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1834,Z6040,Z1834,Z1834⟩,⟨(R u121 Z2953 121),Z6897,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5035 u63 63) u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1118,(R Z5604 u117 117),Z1118,Z1118⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6244,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3357,Z7204,Z3357,Z3357⟩⟩,⟨⟨Z547,(R (R Z5276 u63 63) u127 127),Z547,Z547⟩,⟨(R u121 Z1271 121),(R (R (R (R Z5704 u63 63) u100 100) u117 117) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2403,Z6472,Z2403,Z2403⟩,⟨Z3799,(R Z7566 u116 116),Z3799,Z3799⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5376,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R Z1578 u63 63),Z5845,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2671,Z6717,Z2671,Z2671⟩,Z4792⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4940 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z997 84),(R (R Z5504 u91 91) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6092,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨Z3018,(R Z6990 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z430 65),Z5054,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1148 7),Z5638,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 (R u99 Z2224 99) 107),(R Z6308 u80 80),(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,⟨Z3424,Z7261,Z3424,Z3424⟩⟩,⟨⟨Z582,Z5304,Z582,Z582⟩,⟨(R Z1339 u94 94),(R Z5739 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u104 Z2485 104),(R Z6526 u116 116),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨(R Z4239 u117 117),(R Z7633 u28 28),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩,⟨⟨(R u71 Z749 71),Z5405,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5862 u63 63) u127 127),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6750,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4848 u63 63) u100 100) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z827 1),(R Z5438 u91 91),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1704 65),Z5976,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2874 u103 103) u117 117),Z6794,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨(R Z297 u69 69),Z4973,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1038,Z5544,Z1038,Z1038⟩,⟨(R u7 Z1997 7),Z6148,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7074 u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z477,(R (R (R Z5221 u63 63) u91 91) u127 127),Z477,Z477⟩,⟨(R Z1205 u20 20),(R Z5666 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2267 u43 43),(R Z6364 u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3505,(R (R Z7413 u28 28) u80 80),Z3505,Z3505⟩⟩,⟨⟨Z625,Z5330,Z625,Z625⟩,⟨(R u84 Z1438 84),Z5777,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6588,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4667,(R (R Z7739 u28 28) u116 116),Z4667,Z4667⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4882 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z887 u20 20),(R Z5461 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1756,Z6016,Z1756,Z1756⟩,⟨(R Z2926 u116 116),(R Z6883 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z4999 u100 100),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z1079,Z5584,Z1079,Z1079⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6202,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3319,(R Z7150 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z493,(R Z5255 u100 100),Z493,Z493⟩,⟨(R u84 Z1227 84),(R (R (R Z5692 u63 63) u100 100) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2313,Z6428,Z2313,Z2313⟩,⟨Z3633,(R (R Z7466 u80 80) u116 116),Z3633,Z3633⟩⟩,⟨⟨Z654,(R Z5357 u100 100),Z654,Z654⟩,⟨(R Z1495 u94 94),(R (R Z5831 u63 63) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2638 u35 35) u179 179),(R Z6668 u116 116),(R (R Z2638 u35 35) u179 179),(R (R Z2638 u35 35) u179 179)⟩,Z4749⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4901,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,(R (R Z5490 u91 91) u117 117),Z909,Z909⟩,⟨Z1876,Z6048,Z1876,Z1876⟩,⟨(R u121 Z2957 121),Z6903,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z392 1),Z5039,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1126 u94 94),Z5609,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2177,(R Z6256 u28 28),Z2177,Z2177⟩,⟨Z3375,Z7226,Z3375,Z3375⟩⟩,⟨⟨Z553,Z5290,Z553,Z553⟩,⟨Z1288,Z5712,Z1288,Z1288⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6488 u116 116),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3824,Z7584,Z3824,Z3824⟩⟩,⟨⟨(R u7 Z713 7),Z5380,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1600 u91 91),Z5850,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2678,Z6731,Z2678,Z2678⟩,Z4797⟩⟩,⟨⟨⟨Z247,(R Z4948 u117 117),Z247,Z247⟩,⟨(R u84 Z1002 84),(R (R (R Z5508 u63 63) u91 91) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1931,Z6108,Z1931,Z1931⟩,⟨(R (R Z3043 u43 43) u63 63),Z7001,(R (R Z3043 u43 43) u63 63),(R (R Z3043 u43 43) u63 63)⟩⟩,⟨⟨Z446,(R Z5196 u100 100),Z446,Z446⟩,⟨(R u71 Z1163 71),(R Z5643 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 (R u99 Z2232 99) 107),(R Z6318 u80 80),(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3441,(R Z7292 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z592,(R (R (R Z5309 u63 63) u117 117) u127 127),Z592,Z592⟩,⟨Z1355,(R (R Z5746 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2507,(R Z6536 u28 28),Z2507,Z2507⟩,⟨Z4307,(R (R Z7650 u28 28) u116 116),Z4307,Z4307⟩⟩,⟨⟨Z771,(R (R Z5411 u63 63) u127 127),Z771,Z771⟩,⟨Z1650,(R (R Z5867 u63 63) u127 127),Z1650,Z1650⟩,⟨(R u126 Z2813 126),Z6755,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4855 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R (R Z5444 u91 91) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1723,Z5984,Z1723,Z1723⟩,⟨Z2878,(R Z6808 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z305 7),Z4981,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1049,(R Z5562 u117 117),Z1049,Z1049⟩,⟨(R u104 Z2076 104),(R Z6162 u116 116),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u126 Z3201 126),(R (R Z7080 u80 80) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z481,Z5233,Z481,Z481⟩,⟨Z1212,(R Z5670 u100 100),Z1212,Z1212⟩,⟨(R u107 Z2274 107),Z6390,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3521,(R Z7440 u80 80),Z3521,Z3521⟩⟩,⟨⟨Z631,(R (R Z5339 u63 63) u127 127),Z631,Z631⟩,⟨Z1447,(R (R Z5782 u63 63) u127 127),Z1447,Z1447⟩,⟨(R Z2607 u116 116),Z6600,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨(R Z4709 u117 117),(R (R Z7757 u28 28) u116 116),(R Z4709 u117 117),(R Z4709 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4887,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z894 84),(R Z5468 u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1760 u100 100),(R Z6024 u116 116),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2945 57),Z6887,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z337 7),Z5010,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5591 u100 100),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2128 121),Z6222,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3323,Z7184,Z3323,Z3323⟩⟩,⟨⟨(R Z517 u43 43),(R Z5264 u117 117),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u57 Z1239 57),(R Z5696 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2334,(R Z6442 u116 116),Z2334,Z2334⟩,⟨Z3727,(R Z7491 u28 28),Z3727,Z3727⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5361 u100 100),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1499,Z5835,Z1499,Z1499⟩,⟨(R u99 Z2656 99),Z6698,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z4777⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4925 u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z940 u20 20),(R Z5494 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1888,Z6058,Z1888,Z1888⟩,⟨(R u121 Z2961 121),(R Z6922 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z5043 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1132 7),Z5615,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2187 u110 110),Z6272,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3384,(R Z7238 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z561,(R Z5294 u117 117),Z561,Z561⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5730,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u107 Z2440 107),Z6500,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3866,(R Z7593 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5396 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5854,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2689 u20 20),(R Z6738 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩,(R Z4803 u91 91)⟩⟩,⟨⟨⟨Z269,(R (R Z4954 u91 91) u100 100),Z269,Z269⟩,⟨(R u84 Z1010 84),Z5515,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6116,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3071,(R Z7038 u80 80),Z3071,Z3071⟩⟩,⟨⟨Z456,(R Z5204 u117 117),Z456,Z456⟩,⟨(R u71 Z1171 71),(R Z5648 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2253,(R Z6336 u80 80),Z2253,Z2253⟩,⟨Z3469,(R Z7322 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z596,(R (R Z5315 u91 91) u100 100),Z596,Z596⟩,⟨(R (R Z1362 u28 28) u155 155),(R (R Z5751 u63 63) u127 127),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R u57 Z2518 57),(R Z6554 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R (R (R Z4367 u63 63) u91 91) u127 127),Z7659,(R (R (R Z4367 u63 63) u91 91) u127 127),(R (R (R Z4367 u63 63) u91 91) u127 127)⟩⟩,⟨⟨Z777,Z5415,Z777,Z777⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R (R Z5871 u63 63) u117 117) u127 127),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R Z2821 u117 117),Z6763,(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4834 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4862,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R (R Z5449 u91 91) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1729,(R Z5992 u28 28),Z1729,Z1729⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z6839 u28 28),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4987 u117 117),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1060,(R (R Z5571 u63 63) u127 127),Z1060,Z1060⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R Z6176 u80 80),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R u126 Z3302 126),(R Z7097 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z485,Z5241,Z485,Z485⟩,⟨(R u84 Z1219 84),(R Z5684 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2281,Z6400,Z2281,Z2281⟩,⟨Z3546,(R (R Z7447 u28 28) u80 80),Z3546,Z3546⟩⟩,⟨⟨Z644,(R Z5348 u117 117),Z644,Z644⟩,⟨Z1464,(R (R Z5787 u63 63) u127 127),Z1464,Z1464⟩,⟨(R Z2612 u116 116),Z6618,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z4735,Z7772,Z4735,Z4735⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4891,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z901 84),(R (R (R Z5472 u63 63) u91 91) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u107 (R u99 Z1805 99) 107),Z6032,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R u121 Z2949 121),(R Z6891 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z361 71),Z5019,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1108,(R Z5596 u100 100),Z1108,Z1108⟩,⟨Z2151,Z6232,Z2151,Z2151⟩,⟨Z3351,(R Z7194 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u107 Z526 107),Z5272,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u57 Z1248 57),(R Z5700 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2344 u110 110),Z6452,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3754,(R Z7527 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5369 u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1558,Z5840,Z1558,Z1558⟩,⟨(R Z2661 u116 116),Z6708,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4783 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4933 u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z944 84),(R (R Z5499 u91 91) u117 117),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1897,Z6070,Z1897,Z1897⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6942 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5047 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1141 7),Z5632,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 (R u99 Z2220 99) 107),Z6292,(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,⟨Z3412,(R Z7248 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z575,Z5298,Z575,Z575⟩,⟨Z1328,Z5735,Z1328,Z1328⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6518,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z4069,Z7597,Z4069,Z4069⟩⟩,⟨⟨(R u71 Z742 71),Z5401,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),(R Z5858 u117 117),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨Z2735,Z6745,Z2735,Z2735⟩,(R Z4811 u91 91)⟩⟩,⟨⟨⟨Z289,(R Z4961 u91 91),Z289,Z289⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5525 u100 100),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1956,Z6124,Z1956,Z1956⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7049,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z462,(R Z5211 u91 91),Z462,Z462⟩,⟨Z1177,(R (R Z5652 u63 63) u127 127),Z1177,Z1177⟩,⟨Z2257,(R (R Z6344 u80 80) u116 116),Z2257,Z2257⟩,⟨Z3473,(R Z7351 u116 116),Z3473,Z3473⟩⟩,⟨⟨Z605,(R Z5320 u91 91),Z605,Z605⟩,⟨(R (R Z1366 u28 28) u155 155),Z5768,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R u121 Z2542 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4457,(R Z7710 u116 116),Z4457,Z4457⟩⟩,⟨⟨Z782,(R (R Z5419 u91 91) u100 100),Z782,Z782⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5958,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2829,Z6773,Z2829,Z2829⟩,(R Z4838 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39451 ok39451)
