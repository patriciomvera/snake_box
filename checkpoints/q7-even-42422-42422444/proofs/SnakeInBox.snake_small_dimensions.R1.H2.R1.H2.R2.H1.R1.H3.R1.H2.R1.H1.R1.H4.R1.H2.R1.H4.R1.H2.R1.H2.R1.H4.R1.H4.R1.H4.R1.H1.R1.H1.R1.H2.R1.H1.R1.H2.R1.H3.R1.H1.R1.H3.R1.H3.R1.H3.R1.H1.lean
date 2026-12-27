import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s35415 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060024331) (lf 90117) (lf 90117)) (node (lf 1035927981061849222) (lf 125351036928040) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966989007) (lf 1130517865746268182) (lf 14966989007) (lf 14966989007)) (node (lf 61030076833871) (lf 8191102048734865047574) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 614411) (lf 112155286831111) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 900819985864540214) (lf 11879702699) (lf 11879702699)) (node (lf 119311441748119) (lf 138002265882694) (lf 119311441748119) (lf 119311441748119)) (node (lf 1693419988130267224) (lf 91266444984358) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14161207443) (lf 1026915279751708696) (lf 14161207443) (lf 14161207443)) (node (lf 532535) (lf 1026930672914726976) (lf 532535) (lf 532535)) (node (lf 6241869853) (lf 765686708141637640) (lf 6241869853) (lf 6241869853)) (node (lf 3326231) (lf 130849266532422) (lf 3326231) (lf 3326231))) (node (node (lf 86322065875085) (lf 819740897712603164) (lf 86322065875085) (lf 86322065875085)) (node (lf 14497218761) (lf 9150621013826612281444) (lf 14497218761) (lf 14497218761)) (node (lf 61029808136231) (lf 8191048000041778364428) (lf 61029808136231) (lf 61029808136231)) (lf 3424597))) (node (node (node (lf 1335431) (lf 119855827861528) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 1117002666804314152) (lf 1400875) (lf 1400875)) (node (lf 14027399313) (lf 1130494776941264932) (lf 14027399313) (lf 14027399313)) (node (lf 16040730801) (lf 738675008263716890) (lf 16040730801) (lf 16040730801))) (node (node (lf 918828891648401540) (lf 128649974513675) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318457409680) (lf 1053942375476887606) (lf 97318457409680) (lf 97318457409680)) (node (lf 5973401625) (lf 1130534363252768862) (lf 5973401625) (lf 5973401625)) (node (lf 2056413) (lf 909820590197129258) (lf 2056413) (lf 2056413))) (node (node (lf 1237015) (lf 117653516009496) (lf 1237015) (lf 1237015)) (node (lf 14161633475) (lf 1117009263874179136) (lf 14161633475) (lf 14161633475)) (node (lf 778331) (lf 972852292208853000) (lf 778331) (lf 778331)) (lf 3260711)) (node (node (lf 204817) (lf 819740897981153308) (lf 204817) (lf 204817)) (node (lf 120410416455883) (lf 1130488177992351752) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500754985) (lf 7969786150348663422988) (lf 66527500754985) (lf 66527500754985)) (lf 3490145))) (node (node (node (lf 9463472261) (lf 3892641803) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 8412535047308448284716) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 1130517866820010022) (lf 14698569923) (lf 14698569923)) (node (lf 2023603) (lf 747687702794911780) (lf 2023603) (lf 2023603))) (node (node (lf 1695919) (lf 1117019160485757030) (lf 1695919) (lf 1695919)) (node (lf 1499191) (lf 116553870213178) (lf 1499191) (lf 1499191)) (node (lf 119311374647496) (lf 8191020976244990836744) (lf 119311374647496) (lf 119311374647496)) (node (lf 3318163) (lf 12348604484) (lf 3318163) (lf 3318163))) (node (node (lf 1677910037) (lf 954873077803057176) (lf 1677910037) (lf 1677910037)) (node (lf 47833655337027) (lf 7822338331533634011208) (lf 47833655337027) (lf 47833655337027)) (node (lf 1859683) (lf 999873891047030792) (lf 1859683) (lf 1859683)) (lf 3244337)) (node (node (lf 15235080355) (lf 954848888547180572) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 1130488178260787212) (lf 42336231399437) (lf 42336231399437)) (node (lf 13355938164705535475786) (lf 8781650055176219508748) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3457387))) (node (node (node (lf 22541666230281) (lf 100059450884107) (lf 22541666230281) (lf 22541666230281)) (node (lf 792728653582860428) (lf 1035922479140831276) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120960574963860) (lf 138000521019440) (lf 120960574963860) (lf 120960574963860)) (node (lf 974951) (lf 972867686445547556) (lf 974951) (lf 974951))) (node (node (lf 11879456905) (lf 3892641816) (lf 11879456905) (lf 11879456905)) (node (lf 4094124083) (lf 1053954470104891450) (lf 4094124083) (lf 4094124083)) (node (lf 122610379350171) (lf 738665110377365512) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162383) (lf 118753161953348) (lf 3162383) (lf 3162383))) (node (node (lf 10404368996933625331722) (lf 1053958868151468056) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 48933703852103) (lf 8634103159368411021388) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731139018789) (lf 8781316788803793485836) (lf 57731139018789) (lf 57731139018789)) (lf 3260743)) (node (node (lf 15369281669) (lf 1026915279751708712) (lf 15369281669) (lf 15369281669)) (node (lf 1062963875027697804) (lf 1130500273425743892) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7315742765) (lf 6494019607249497178132) (lf 7315742765) (lf 7315742765)) (lf 3506553)))) (node (node (node (node (lf 155659) (lf 85763786211339) (lf 155659) (lf 155659)) (node (lf 22542605918217) (lf 112155286831144) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040845519) (lf 1130493676758532122) (lf 16040845519) (lf 16040845519)) (node (lf 13503516619794991923246) (lf 101165136936982) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 81000833945388945089052676) (lf 116557292929088) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 981884780365168694) (lf 16040452267) (lf 16040452267)) (node (lf 135804653068439) (lf 16845176902) (lf 135804653068439) (lf 135804653068439)) (node (lf 140754200477880) (lf 909818391173873702) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1220629) (lf 100059853537304) (lf 1220629) (lf 1220629)) (node (lf 483375) (lf 954875276826345536) (lf 483375) (lf 483375)) (node (lf 6241820749) (lf 7674638242969750470664) (lf 6241820749) (lf 6241820749)) (node (lf 3195163) (lf 1071971067906293840) (lf 3195163) (lf 3195163))) (node (node (lf 86321998758028) (lf 954848888546983964) (lf 86321998758028) (lf 86321998758028)) (node (lf 118761216090248) (lf 137999045009434) (lf 118761216090248) (lf 118761216090248)) (node (lf 131407143526567) (lf 738667311682322444) (lf 131407143526567) (lf 131407143526567)) (lf 3359063))) (node (node (node (lf 1597603) (lf 126450682494987) (lf 1597603) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 1117004865827602472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107603027) (lf 1130514568150859812) (lf 6107603027) (lf 6107603027)) (node (lf 140753462198448) (lf 828755800259641370) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 647179) (lf 1117002667811340360) (lf 647179) (lf 647179)) (node (lf 1466515) (lf 8486421108292781178934) (lf 1466515) (lf 1466515)) (node (lf 5973385241) (lf 5682227753418909384712) (lf 5973385241) (lf 5973385241)) (node (lf 140754267504860) (lf 999892582744703018) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 10256777027746147745798) (lf 128649974464536) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 46734412128323) (lf 1053959967663112256) (lf 46734412128323) (lf 46734412128323)) (node (lf 122610245099727) (lf 936823494653034504) (lf 122610245099727) (lf 122610245099727)) (lf 3522857)) (node (node (lf 1335331) (lf 8486322014807327686684) (lf 1335331) (lf 1335331)) (node (lf 129207314784459) (lf 1130500272620437512) (lf 129207314784459) (lf 129207314784459)) (node (lf 57731139051561) (lf 76970512121868) (lf 57731139051561) (lf 57731139051561)) (lf 3424613))) (node (node (node (lf 11074117765) (lf 116553870016523) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 954857684640153644) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734814781461) (lf 1130534359494672422) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859795) (lf 7674611236765148987428) (lf 1859795) (lf 1859795))) (node (node (lf 139277) (lf 85765799510040) (lf 139277) (lf 139277)) (node (lf 101717107957927) (lf 126450682822714) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 675614715459846152) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 118759604551750) (lf 3178761) (lf 3178761))) (node (node (lf 5972893719) (lf 1035937872303685656) (lf 5972893719) (lf 5972893719)) (node (lf 56630687883331) (lf 9150539933640156676168) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504023779) (lf 6051198665889813790732) (lf 15504023779) (lf 15504023779)) (lf 3244351)) (node (node (lf 1351717) (lf 1035913683047809052) (lf 1351717) (lf 1351717)) (node (lf 51132458639373) (lf 137998105083916) (lf 51132458639373) (lf 51132458639373)) (node (lf 130307900137643) (lf 8191029990041315360788) (lf 130307900137643) (lf 130307900137643)) (lf 3309935))) (node (node (node (lf 79791760605864921497911300) (lf 1116992772206690358) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062946280693858444) (lf 8412634126500250615852) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48934106587159) (lf 138000521297968) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986798647) (lf 828759099599880230) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 116553870016536) (lf 1543675923) (lf 1543675923)) (node (lf 3959840795) (lf 1117009263874179130) (lf 3959840795) (lf 3959840795)) (node (lf 122610245066907) (lf 738665112659066888) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 114356189265988) (lf 3293455) (lf 3293455))) (node (node (lf 120407194837147) (lf 1035945568885194776) (lf 120407194837147) (lf 120407194837147)) (node (lf 48933166964745) (lf 9150639015030982262860) (lf 48933166964745) (lf 48933166964745)) (node (lf 107598678076773038304034852) (lf 7453160222693544607756) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3195211)) (node (node (lf 56627600613411) (lf 100059450884136) (lf 56627600613411) (lf 56627600613411)) (node (lf 1695823) (lf 999880488989212692) (lf 1695823) (lf 1695823)) (node (lf 1941739) (lf 972858889278619668) (lf 1941739) (lf 1941739)) (lf 3391869)))) (node (node (node (node (lf 548883) (lf 9060171800) (lf 548883) (lf 548883)) (node (lf 57727112241161) (lf 125351036977192) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436448785) (lf 138001058578458) (lf 5436448785) (lf 5436448785)) (node (lf 16040911055) (lf 999881586957139990) (lf 16040911055) (lf 16040911055))) (node (node (lf 112710479126669) (lf 119855827861568) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737416622121) (lf 1116992771199549494) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108007568621101206) (lf 1130525565817438282) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2056427) (lf 8191327237512327004198) (lf 2056427) (lf 2056427))) (node (node (lf 10537312403) (lf 981884780365135896) (lf 10537312403) (lf 10537312403)) (node (lf 532541) (lf 1035940071326974016) (lf 532541) (lf 532541)) (node (lf 14832853197) (lf 101164197117960) (lf 14832853197) (lf 14832853197)) (lf 3178785)) (node (node (lf 120956816359564) (lf 1116978477548240924) (lf 120956816359564) (lf 120956816359564)) (node (lf 58829040083011) (lf 16845283398) (lf 58829040083011) (lf 58829040083011)) (node (lf 130857387704486) (lf 8191102043237306908684) (lf 130857387704486) (lf 130857387704486)) (lf 3359067))) (node (node (node (lf 1409359877) (lf 85765799510027) (lf 1409359877) (lf 1409359877)) (node (lf 129204227498147) (lf 1035945568885194792) (lf 129204227498147) (lf 129204227498147)) (node (lf 5839151123) (lf 1130534359360454692) (lf 5839151123) (lf 5839151123)) (node (lf 140753327751344) (lf 765696606027989018) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 1302673) (lf 1117009264881107028) (lf 1302673) (lf 1302673)) (node (lf 12416606357) (lf 8412679167994082541622) (lf 12416606357) (lf 12416606357)) (node (lf 5973286937) (lf 630578721601978376) (lf 5973286937) (lf 5973286937)) (node (lf 210014640652382) (lf 101166881767472) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 100615985488019) (lf 116553870213144) (lf 100615985488019) (lf 100615985488019)) (node (lf 55531042054213) (lf 1053962166686400576) (lf 55531042054213) (lf 55531042054213)) (node (lf 122610177982622) (lf 1071931485487415304) (lf 122610177982622) (lf 122610177982622)) (lf 3260715)) (node (node (lf 3422904355) (lf 954848888547131420) (lf 3422904355) (lf 3422904355)) (node (lf 1053955576194228418) (lf 1130514566271811592) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 13282196222757233557544) (lf 1071933684510670860) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3424615))) (node (node (node (lf 188423) (lf 136348502523944) (lf 188423) (lf 188423)) (node (lf 90671650296583557193433100) (lf 1053936877918699564) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 102762974726246480931749908) (lf 138000118366250) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 991349) (lf 7674638258362913259556) (lf 991349) (lf 991349))) (node (node (lf 3288473609) (lf 954848888546885656) (lf 3288473609) (lf 3288473609)) (node (lf 100617327796375) (lf 963880277192015930) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 8191029983444245594120) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 972891881070067792) (lf 3293449) (lf 3293449))) (node (node (lf 48929945329673) (lf 981896874993221656) (lf 48929945329673) (lf 48929945329673)) (node (lf 98531217821732469624815622) (lf 9150611991234194735176) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772475619) (lf 828743704692031500) (lf 15772475619) (lf 15772475619)) (lf 3547567)) (node (node (lf 10773096719422698307588) (lf 8412634117704157593628) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 121510062301387) (lf 999876090942701580) (lf 121510062301387) (lf 121510062301387)) (node (lf 129207851638955) (lf 693635711173345300) (lf 129207851638955) (lf 129207851638955)) (lf 3391859))) (node (node (node (lf 79174032212100) (lf 116553870163979) (lf 79174032212100) (lf 79174032212100)) (node (lf 401455) (lf 9150548925446248644652) (lf 401455) (lf 401455)) (node (lf 52232641470535) (lf 16845832296) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130743) (lf 101166210400294) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422773267) (lf 128649974317080) (lf 3422773267) (lf 3422773267)) (node (lf 4094124061) (lf 1035947767908483130) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675162) (lf 747672309497905160) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227925) (lf 111057654333510) (lf 3227925) (lf 3227925))) (node (node (lf 119857371906203) (lf 1035947767908483096) (lf 119857371906203) (lf 119857371906203)) (node (lf 57730333745221) (lf 8486529211176512684116) (lf 57730333745221) (lf 57730333745221)) (node (lf 129757741858980) (lf 6125012663782550487052) (lf 129757741858980) (lf 129757741858980)) (lf 3391821)) (node (node (lf 88859811084653856798556166) (lf 963870381587218472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449747535) (lf 1130493676490096662) (lf 7449747535) (lf 7449747535)) (node (lf 1941733) (lf 7674755343157132083220) (lf 1941733) (lf 1941733)) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 109960223064088) (lf 1204357) (lf 1204357)) (node (lf 57727649128457) (lf 954873077803057192) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027448521) (lf 1130517866014703642) (lf 14027448521) (lf 14027448521)) (node (lf 16040960209) (lf 8191327228716233981974) (lf 16040960209) (lf 16040960209))) (node (node (lf 112711552835717) (lf 125351036977163) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132681342992) (lf 963870381587300406) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426882133) (lf 1130525566220091472) (lf 66526426882133) (lf 66526426882133)) (node (lf 761917) (lf 7969786166841337839658) (lf 761917) (lf 761917))) (node (node (lf 117108525670533) (lf 4295442456) (lf 117108525670533) (lf 117108525670533)) (node (lf 4765294659) (lf 981901273039798336) (lf 4765294659) (lf 4765294659)) (node (lf 14832738461) (lf 101164197412872) (lf 14832738461) (lf 14832738461)) (lf 3178789)) (node (node (lf 122056462254230) (lf 7527046286976412385308) (lf 122056462254230) (lf 122056462254230)) (node (lf 99739700883462732043010058) (lf 138004682154094) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500755045) (lf 7453250294686092181516) (lf 66527500755045) (lf 66527500755045)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 1116978478555529244) (lf 2483134469) (lf 2483134469)) (node (lf 128654538801323) (lf 1117019159478976552) (lf 128654538801323) (lf 128654538801323)) (node (lf 14295916691) (lf 138001058676774) (lf 14295916691) (lf 14295916691)) (node (lf 13651122103079349665842) (lf 8781650062872800903194) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1433735) (lf 1117010364392734806) (lf 1433735) (lf 1433735)) (node (lf 12349489300) (lf 8634103147273783115830) (lf 12349489300) (lf 12349489300)) (node (lf 136903762043093) (lf 666607516205088776) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195139) (lf 936845486496284720) (lf 3195139) (lf 3195139))) (node (node (lf 963857191810515078) (lf 126450682822680) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 55531042021381) (lf 1117018059967332416) (lf 55531042021381) (lf 55531042021381)) (node (lf 778329) (lf 936823496263729160) (lf 778329) (lf 778329)) (lf 3391789)) (node (node (lf 12013838499) (lf 1053928081825677340) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 137997836943368) (lf 1679437) (lf 1679437)) (node (lf 59930564976683) (lf 936825695286984716) (lf 59930564976683) (lf 59930564976683)) (lf 3309929))) (node (node (node (lf 1237127) (lf 918828887084204043) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 954857684640202796) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510599237781) (lf 1130525563669954602) (lf 121510599237781) (lf 121510599237781)) (node (lf 991351) (lf 101166076461092) (lf 991351) (lf 991351))) (node (node (lf 5436219409) (lf 1035913683047514136) (lf 5436219409) (lf 5436219409)) (node (lf 1107986675685179542) (lf 1117002666804314170) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12765570287955624935450) (lf 6125057697579801018376) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3244301) (lf 118759604682840) (lf 3244301) (lf 3244301))) (node (node (lf 50029725442067) (lf 1117004865827602456) (lf 50029725442067) (lf 50029725442067)) (node (lf 44535120453701) (lf 8043735291414593568844) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772442787) (lf 7674512144379207122956) (lf 15772442787) (lf 15772442787)) (lf 3342661)) (node (node (lf 15369281699) (lf 9150620974244193681436) (lf 15369281699) (lf 15369281699)) (node (lf 121510062301325) (lf 1130485979774369812) (lf 121510062301325) (lf 121510062301325)) (node (lf 9224435015574619766954) (lf 6493992585651732906004) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3408249))) (node (node (node (lf 109960827576454) (lf 125351036928011) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449468971) (lf 8634112148975479734316) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151174) (lf 138003205521476) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 999900283486847014) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 918828887084204056) (lf 12013707411) (lf 12013707411)) (node (lf 4362559543) (lf 1117019159478976570) (lf 4362559543) (lf 4362559543)) (node (lf 1810525) (lf 7969741112153366380552) (lf 1810525) (lf 1810525)) (node (lf 3211543) (lf 999917870841004102) (lf 3211543) (lf 3211543))) (node (node (lf 1946378261) (lf 1117018059967332376) (lf 1946378261) (lf 1946378261)) (node (lf 48933703852041) (lf 8486484176279750525014) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029942616103) (lf 693631313126834188) (lf 61029942616103) (lf 61029942616103)) (lf 3244369)) (node (node (lf 127005875298467) (lf 112155286781992) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 138001058545686) (lf 6375989319) (lf 6375989319)) (node (lf 15906676909) (lf 999880488116797460) (lf 15906676909) (lf 15906676909)) (lf 3441023))))) (node (node (node (node (node (lf 155653) (lf 9060220939) (lf 155653) (lf 155653)) (node (lf 1035927981531652230) (lf 128649974464552) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040730831) (lf 1130525562327777302) (lf 16040730831) (lf 16040730831)) (node (lf 7449960527) (lf 747680008495218710) (lf 7449960527) (lf 7449960527))) (node (node (lf 1155085) (lf 112159246352448) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 918834384642457654) (lf 11879702695) (lf 11879702695)) (node (lf 135804653084887) (lf 138002668585030) (lf 135804653084887) (lf 135804653084887)) (node (lf 136905775325369) (lf 936839987327451174) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013756563) (lf 1053936877918584856) (lf 12013756563) (lf 12013756563)) (node (lf 532527) (lf 1035937872303685696) (lf 532527) (lf 532527)) (node (lf 761941) (lf 828759097586614280) (lf 761941) (lf 761941)) (node (lf 3490073) (lf 8191327257303536304202) (lf 3490073) (lf 3490073))) (node (node (lf 121506572230805) (lf 85765799608348) (lf 121506572230805) (lf 121506572230805)) (node (lf 118761216090248) (lf 9150639028225121796196) (lf 118761216090248) (lf 118761216090248)) (node (lf 108203214782563847118798918) (lf 8781343810401557757964) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473749))) (node (node (node (lf 1597575) (lf 125353386082328) (lf 1597575) (lf 1597575)) (node (lf 32438613270563) (lf 954875276826345512) (lf 32438613270563) (lf 32438613270563)) (node (lf 941365585509941392) (lf 1130496975964553252) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 15906513073) (lf 828753601236353050) (lf 15906513073) (lf 15906513073))) (node (node (lf 918828892453707908) (lf 136348502523968) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3691405347) (lf 1116992771199598646) (lf 3691405347) (lf 3691405347)) (node (lf 66526426882073) (lf 138004682096744) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105581) (lf 8781587021274110623786) (lf 2105581) (lf 2105581))) (node (node (lf 47832447000599) (lf 119852807700504) (lf 47832447000599) (lf 47832447000599)) (node (lf 15235375299) (lf 981902372551442496) (lf 15235375299) (lf 15235375299)) (node (lf 778327) (lf 74773770567688) (lf 778327) (lf 778327)) (lf 3309863)) (node (node (lf 532505) (lf 819740898383806492) (lf 532505) (lf 532505)) (node (lf 129206509478091) (lf 1130493675550572552) (lf 129206509478091) (lf 129206509478091)) (node (lf 57731273269289) (lf 792710507210866700) (lf 57731273269289) (lf 57731273269289)) (lf 3514795))) (node (node (node (lf 10000343173) (lf 9060220968) (lf 10000343173) (lf 10000343173)) (node (lf 33538393350187) (lf 8633895976193365557292) (lf 33538393350187) (lf 33538393350187)) (node (lf 14698569875) (lf 999890384593862694) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 7674593222366639472676) (lf 2056419) (lf 2056419))) (node (node (lf 927837191354318982) (lf 85764591550488) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3691405351) (lf 117653516058682) (lf 3691405351) (lf 3691405351)) (node (lf 136354006221012) (lf 666607518621007880) (lf 136354006221012) (lf 136354006221012)) (node (lf 3326211) (lf 118759604551748) (lf 3326211) (lf 3326211))) (node (node (lf 13745439023113) (lf 963880277192015896) (lf 13745439023113) (lf 13745439023113)) (node (lf 47834058006599) (lf 9150503904843137646664) (lf 47834058006599) (lf 47834058006599)) (node (lf 6913040483) (lf 1071931485487693832) (lf 6913040483) (lf 6913040483)) (lf 3260721)) (node (node (lf 12013887651) (lf 963856087936139292) (lf 12013887651) (lf 12013887651)) (node (lf 51132727140421) (lf 1130494775330652172) (lf 51132727140421) (lf 51132727140421)) (node (lf 13355938164705535475754) (lf 6493929535256949604372) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3162479))) (node (node (node (lf 40134926082057) (lf 100064618348598) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062946280693907620) (lf 1053936877918748716) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 120960776315028) (lf 1130514568956166192) (lf 120960776315028) (lf 120960776315028)) (node (lf 974935) (lf 999889284209819684) (lf 974935) (lf 974935))) (node (node (lf 14026940553) (lf 4295295000) (lf 14026940553) (lf 14026940553)) (node (lf 4094124075) (lf 981901273039798330) (lf 4094124075) (lf 4094124075)) (node (lf 121510733439131) (lf 7674584199774221926408) (lf 121510733439131) (lf 121510733439131)) (node (lf 3211535) (lf 122052099489860) (lf 3211535) (lf 3211535))) (node (node (lf 10404369013426366930954) (lf 1117009263874179096) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 57729796874311) (lf 9150611993433217990732) (lf 57729796874311) (lf 57729796874311)) (node (lf 107598678076773038304280644) (lf 5682272791614206427148) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293511)) (node (node (lf 1026915284114751620) (lf 1035922479140667432) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854109071898132620) (lf 137998641971220) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693645) (lf 7674638249566820237332) (lf 7315693645) (lf 7315693645)) (lf 3187075)))) (node (node (node (node (lf 286731) (lf 9060024344) (lf 286731) (lf 286731)) (node (lf 57727112241189) (lf 116553870213160) (lf 57727112241189) (lf 57727112241189)) (node (lf 1071978771065200842) (lf 1130494776270176282) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16040943847) (lf 82468070260758) (lf 16040943847) (lf 16040943847))) (node (node (lf 81000834017446539126980612) (lf 116553870213131) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 1026920777309962294) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568621101266) (lf 138004682096710) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1153058410315055288) (lf 7969930279830390702118) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 46731190542357) (lf 918834384642424856) (lf 46731190542357) (lf 46731190542357)) (node (lf 450607) (lf 963882476215304256) (lf 450607) (lf 450607)) (node (lf 6241820701) (lf 7969786148149640167432) (lf 6241820701) (lf 6241820701)) (node (lf 3244315) (lf 999917871512141912) (lf 3244315) (lf 3244315))) (node (node (lf 120956816408724) (lf 963856087935942684) (lf 120956816408724) (lf 120956816408724)) (node (lf 118761216090248) (lf 137999716098084) (lf 118761216090248) (lf 118761216090248)) (node (lf 135805726941351) (lf 6494001588452941152268) (lf 135805726941351) (lf 135805726941351)) (lf 3408215))) (node (node (node (lf 873787397950718084) (lf 128649974185995) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 90068884532267570048622602) (lf 963886874261880872) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5704933395) (lf 1130517866685792292) (lf 5704933395) (lf 5704933395)) (node (lf 130857723101360) (lf 765696603612069914) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 647215) (lf 981896874993221643) (lf 647215) (lf 647215)) (node (lf 12282388643) (lf 8412670160794827784246) (lf 12282388643) (lf 12282388643)) (node (lf 48933972287513) (lf 6124949611188743929864) (lf 48933972287513) (lf 48933972287513)) (node (lf 974959) (lf 936849889374634032) (lf 974959) (lf 974959))) (node (node (lf 84023517546404981246148614) (lf 136347495383064) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 55530505150531) (lf 1117010363385823296) (lf 55530505150531) (lf 55530505150531)) (node (lf 122610245099679) (lf 972852292208869384) (lf 122610245099679) (lf 122610245099679)) (lf 3162411)) (node (node (lf 2617548835) (lf 85766202408988) (lf 2617548835) (lf 2617548835)) (node (lf 129207314800843) (lf 138001058430984) (lf 129207314800843) (lf 129207314800843)) (node (lf 66527500509225) (lf 909804095509413900) (lf 66527500509225) (lf 66527500509225)) (lf 3457381))) (node (node (node (lf 11074183301) (lf 117656804573224) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964941) (lf 981879282807029804) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933972254741) (lf 1130500274902138922) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859763) (lf 7969759141945038684196) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 85766202163224) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957911) (lf 128649974513722) (lf 101717107957911) (lf 101717107957911)) (node (lf 52233044189259) (lf 675614715594063880) (lf 52233044189259) (lf 52233044189259)) (node (lf 3211529) (lf 122058139484230) (lf 3211529) (lf 3211529))) (node (node (lf 48929945346057) (lf 1117002666804314136) (lf 48929945346057) (lf 48929945346057)) (node (lf 56630687948871) (lf 9150548940839411433544) (lf 56630687948871) (lf 56630687948871)) (node (lf 15772459235) (lf 6124985642184786214924) (lf 15772459235) (lf 15772459235)) (lf 3277119)) (node (node (lf 55528088969251) (lf 1053928081825726492) (lf 55528088969251) (lf 55528088969251)) (node (lf 100344827939109294114947140) (lf 137998105100300) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407411962059) (lf 675621314945531924) (lf 131407411962059) (lf 131407411962059)) (lf 3342703))) (node (node (node (lf 79791760605869319544422404) (lf 9060220986) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1433647) (lf 8633995055385167888428) (lf 1433647) (lf 1433647)) (node (lf 52232775721031) (lf 1130534360165761072) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986667575) (lf 7674638259462424887334) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111379) (lf 119852807553048) (lf 1812111379) (lf 1812111379)) (node (lf 3959775259) (lf 981902372551442490) (lf 3959775259) (lf 3959775259)) (node (lf 122610245001371) (lf 8781388844198808289288) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 118754235842628) (lf 3326223) (lf 3326223))) (node (node (lf 120407060603027) (lf 1053959967663112216) (lf 120407060603027) (lf 120407060603027)) (node (lf 57729259986953) (lf 9150548947436481200212) (lf 57729259986953) (lf 57729259986953)) (node (lf 15839568098) (lf 8191029985643268849676) (lf 15839568098) (lf 15839568098)) (lf 3244363)) (node (node (lf 56628003282983) (lf 100059853537320) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436465227) (lf 1130525562193559572) (lf 5436465227) (lf 5436465227)) (node (lf 15906726117) (lf 936830091722801172) (lf 15906726117) (lf 15906726117)) (lf 3416479)))) (node (node (node (node (lf 548899) (lf 3892510731) (lf 548899) (lf 548899)) (node (lf 26940786647049) (lf 126450682822696) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396576851988690042896) (lf 137999044608026) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040911023) (lf 82470351978518) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552868493) (lf 119852807749643) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416605737) (lf 900819985864589366) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108007568553951382) (lf 138002266128458) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056411) (lf 972868785957175334) (lf 2056411) (lf 2056411))) (node (node (lf 117108525670547) (lf 1026920777309929496) (lf 117108525670547) (lf 117108525670547)) (node (lf 532529) (lf 1053954470104891456) (lf 532529) (lf 532529)) (node (lf 14832853149) (lf 101164197134344) (lf 14832853149) (lf 14832853149)) (lf 3211553)) (node (node (lf 10671579287) (lf 774704901707366428) (lf 10671579287) (lf 10671579287)) (node (lf 58829979623499) (lf 138002266234954) (lf 58829979623499) (lf 58829979623499)) (node (lf 135255434215590) (lf 747674510937079820) (lf 135255434215590) (lf 135255434215590)) (lf 3391835))) (node (node (node (lf 2483101701) (lf 85770967187484) (lf 2483101701) (lf 2483101701)) (node (lf 129204361715875) (lf 1117010363385823272) (lf 129204361715875) (lf 129204361715875)) (node (lf 14430150867) (lf 1130496976098770982) (lf 14430150867) (lf 14430150867)) (node (lf 974947) (lf 909828290133966874) (lf 974947) (lf 974947))) (node (node (lf 1433745) (lf 981902375571374166) (lf 1433745) (lf 1433745)) (node (lf 12013838485) (lf 8412697182392592056374) (lf 12013838485) (lf 12013838485)) (node (lf 8120901657) (lf 5682263782215928414216) (lf 8120901657) (lf 8120901657)) (node (lf 2105593) (lf 96764003123248) (lf 2105593) (lf 2105593))) (node (node (lf 118209782145171) (lf 117653516058648) (lf 118209782145171) (lf 118209782145171)) (node (lf 55531042086981) (lf 1117012562409111616) (lf 55531042086981) (lf 55531042086981)) (node (lf 122610177917086) (lf 909801898499457032) (lf 122610177917086) (lf 122610177917086)) (lf 3309867)) (node (node (lf 6644129827) (lf 963856087936090140) (lf 6644129827) (lf 6644129827)) (node (lf 1053962173398221003) (lf 1130517864806744072) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1925227) (lf 7674755338759085572108) (lf 1925227) (lf 1925227)) (lf 3457383))) (node (node (node (lf 319495) (lf 94561892663307) (lf 319495) (lf 319495)) (node (lf 90673421238057828838834188) (lf 1116987273641410604) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 102762974726248130400518164) (lf 1130514568553513002) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958565) (lf 7969786163542802956324) (lf 958565) (lf 958565))) (node (node (lf 5435957257) (lf 963856087935844376) (lf 5435957257) (lf 5435957257)) (node (lf 828762948696850582) (lf 981894675969933370) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 50033349713947) (lf 675614717875765256) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326217) (lf 999913478834339920) (lf 3326217) (lf 3326217))) (node (node (lf 5972893705) (lf 1026932871938015256) (lf 5972893705) (lf 5972893705)) (node (lf 98531217821735768226848774) (lf 9150620998433449492552) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504007363) (lf 666609715228344332) (lf 15504007363) (lf 15504007363)) (lf 3178821)) (node (node (lf 10773348923200854310916) (lf 8486421093999130017820) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 130306155323595) (lf 1130525561656688652) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224444023324234498250) (lf 7674539170375017906196) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3506547))) (node (node (node (lf 900799099506311300) (lf 117653516009483) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449485359) (lf 8486484153190006341676) (lf 7449485359) (lf 7449485359)) (node (lf 47834326425623) (lf 16844898372) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781975) (lf 909828290939273254) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570256915) (lf 819749693805658136) (lf 5570256915) (lf 5570256915)) (node (lf 4362575917) (lf 1053962166686400570) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956933029609626) (lf 747672309632122888) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277077) (lf 972891874627551302) (lf 3277077) (lf 3277077))) (node (node (lf 119857237680274) (lf 1117012562409111576) (lf 119857237680274) (lf 119857237680274)) (node (lf 48933166948361) (lf 9150611997831264501844) (lf 48933166948361) (lf 48933166948361)) (node (lf 15839568036) (lf 6272586616372495335436) (lf 15839568036) (lf 15839568036)) (lf 3457357)) (node (node (lf 88859811120682653817520134) (lf 981884780365135912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302214727) (lf 1130494776001740822) (lf 5302214727) (lf 5302214727)) (node (lf 1941709) (lf 7969930269934786052116) (lf 1941709) (lf 1941709)) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 112159246352408) (lf 1335429) (lf 1335429)) (node (lf 10920940892388331929636) (lf 963880277192015912) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14027432137) (lf 1130525562596212762) (lf 14027432137) (lf 14027432137)) (node (lf 16040960177) (lf 972859989864153110) (lf 16040960177) (lf 16040960177))) (node (node (lf 112711552966797) (lf 126452897726528) (lf 112711552966797) (lf 112711552966797)) (node (lf 11215908654132681310224) (lf 981884780365217846) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48934106603545) (lf 138002668781648) (lf 48934106603545) (lf 48934106603545)) (node (lf 1711431637323710524) (lf 792726999885283370) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14295474325) (lf 109955995090968) (lf 14295474325) (lf 14295474325)) (node (lf 5033730115) (lf 1026937269984591936) (lf 5033730115) (lf 5033730115)) (node (lf 995415378645057692) (lf 1071957875511640072) (lf 995415378645057692) (lf 995415378645057692)) (lf 3162407)) (node (node (lf 4362313753) (lf 8412490002516081475612) (lf 4362313753) (lf 4362313753)) (node (lf 99740291179273090748661770) (lf 1130480481410842632) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 57731273498697) (lf 7969759128750899150860) (lf 57731273498697) (lf 57731273498697)) (lf 3375457))) (node (node (node (lf 4630618117) (lf 100064618266664) (lf 4630618117) (lf 4630618117)) (node (lf 128654404575394) (lf 819749694074175532) (lf 128654404575394) (lf 128654404575394)) (node (lf 14698602707) (lf 137999849914406) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 6494001601647080685604) (lf 2056439) (lf 2056439))) (node (node (lf 1695879) (lf 1026940568519524363) (lf 1695879) (lf 1695879)) (node (lf 101167016476820) (lf 8634112154473037873206) (lf 101167016476820) (lf 101167016476820)) (node (lf 136903762043081) (lf 666607516339306504) (lf 136903762043081) (lf 136903762043081)) (node (lf 3227907) (lf 8191327243009885143088) (lf 3227907) (lf 3227907))) (node (node (lf 963870385950048390) (lf 128649974513688) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926090784102505085681668) (lf 1053968763756265536) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 778321) (lf 8781587002582412951560) (lf 778321) (lf 778321)) (lf 3440941)) (node (node (lf 15235063971) (lf 1116978477548388380) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921925) (lf 1130534357481406472) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076801099) (lf 8191327223218675843084) (lf 61030076801099) (lf 61030076801099)) (lf 3359083))) (node (node (node (lf 1368199) (lf 954857684640038923) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 963864884029161516) (lf 95119232770189) (lf 95119232770189)) (node (lf 120960776315090) (lf 138000118644778) (lf 120960776315090) (lf 120960776315090)) (node (lf 8121147495) (lf 936838887815823396) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731940489) (lf 1053928081825431576) (lf 9731940489) (lf 9731940489)) (node (lf 1107986125593821334) (lf 954875276826345530) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12765561280206010400794) (lf 6493992579054663139336) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3260685) (lf 122058139566174) (lf 3260685) (lf 3260685))) (node (node (lf 50031738724379) (lf 963886874261880856) (lf 50031738724379) (lf 50031738724379)) (node (lf 48933166964805) (lf 8412670172889455689804) (lf 48933166964805) (lf 48933166964805)) (node (lf 8634112179769926238370) (lf 7969660049559096819724) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162439)) (node (node (lf 11611185285) (lf 819749693805658152) (lf 11611185285) (lf 11611185285)) (node (lf 130306155323533) (lf 1130488178797658132) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 6494001592850987663380) (lf 1941613) (lf 1941613)) (lf 3424633))) (node (node (node (lf 106507) (lf 126452897726522) (lf 106507) (lf 106507)) (node (lf 385063) (lf 9150620983040286703660) (lf 385063) (lf 385063)) (node (lf 103367511432038939215151126) (lf 122053643190340) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872496543863466164312) (lf 101166210678822) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14161191059) (lf 954857684640038936) (lf 14161191059) (lf 14161191059)) (node (lf 4362559535) (lf 918844280247222336) (lf 4362559535) (lf 4362559535)) (node (lf 761947) (lf 8191102041038283653128) (lf 761947) (lf 761947)) (node (lf 3227927) (lf 118754235842630) (lf 3227927) (lf 3227927))) (node (node (lf 1946378253) (lf 1053968763756265496) (lf 1946378253) (lf 1946378253)) (node (lf 57729796874249) (lf 9150566962934502342742) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273252903) (lf 7453178237092054122508) (lf 57731273252903) (lf 57731273252903)) (lf 3342673)) (node (node (lf 127005875364007) (lf 116553870164008) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731143) (lf 137998776172566) (lf 7449731143) (lf 7449731143)) (node (lf 15906480301) (lf 738672809240461334) (lf 15906480301) (lf 15906480301)) (lf 3506559))))) (node (node (node (node (node (lf 286725) (lf 126452897726475) (lf 286725) (lf 286725)) (node (lf 8486322024707295297670) (lf 136347495383080) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972619) (lf 137998776467478) (lf 14966972619) (lf 14966972619)) (node (lf 7449927759) (lf 792716004769005590) (lf 7449927759) (lf 7449927759))) (node (node (lf 42334217805837) (lf 112155286831115) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040468655) (lf 954863182198292534) (lf 16040468655) (lf 16040468655)) (node (lf 122610110881943) (lf 138003205521478) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303956054201) (lf 999890383050162214) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161240211) (lf 1116987273641295896) (lf 14161240211) (lf 14161240211)) (node (lf 3959873583) (lf 1053952271081603136) (lf 3959873583) (lf 3959873583)) (node (lf 761933) (lf 792708305771692040) (lf 761933) (lf 761933)) (node (lf 3522841) (lf 8191327260602071187536) (lf 3522841) (lf 3522841))) (node (node (lf 121506572230797) (lf 85766202261532) (lf 121506572230797) (lf 121506572230797)) (node (lf 13960290440) (lf 137997837049864) (lf 13960290440) (lf 13960290440)) (node (lf 108203214782563847118798886) (lf 7674584201973245181964) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490133))) (node (node (node (lf 1335443) (lf 125351036649483) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 963882476215304232) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 1130500274499485732) (lf 1728595) (lf 1728595)) (node (lf 17248690353) (lf 8191102050933888303130) (lf 17248690353) (lf 17248690353))) (node (node (lf 385041) (lf 136347495432203) (lf 385041) (lf 385041)) (node (lf 1499315) (lf 8486403093894271664182) (lf 1499315) (lf 1499315)) (node (lf 5973385289) (lf 5460866824533992112136) (lf 5973385289) (lf 5973385289)) (node (lf 2105565) (lf 8191327239711350259754) (lf 2105565) (lf 2105565))) (node (node (lf 47832446984211) (lf 125351036928024) (lf 47832446984211) (lf 47832446984211)) (node (lf 124258908455107) (lf 1026938369496236096) (lf 124258908455107) (lf 124258908455107)) (node (lf 778319) (lf 1071931485487398920) (lf 778319) (lf 778319)) (lf 3326247)) (node (node (lf 532497) (lf 7527091322972686172188) (lf 532497) (lf 532497)) (node (lf 120410282221763) (lf 1130494775062216712) (lf 120410282221763) (lf 120410282221763)) (node (lf 66527500738633) (lf 909828289194442764) (lf 66527500738633) (lf 66527500738633)) (lf 3375461))) (node (node (node (lf 11074084997) (lf 109960223064104) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 94562295431212) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043744303020015894674) (lf 1130525563401519142) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056403) (lf 8191102056431446442020) (lf 2056403) (lf 2056403))) (node (node (lf 1187857) (lf 774704900767711256) (lf 1187857) (lf 1187857)) (node (lf 3691307031) (lf 119852807749690) (lf 3691307031) (lf 3691307031)) (node (lf 136354006221000) (lf 6124994647185017716744) (lf 136354006221000) (lf 136354006221000)) (node (lf 3350935) (lf 12348883012) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346069) (lf 981894675969933336) (lf 48929945346069) (lf 48929945346069)) (node (lf 56630151028807) (lf 7896161336625625464904) (lf 56630151028807) (lf 56630151028807)) (node (lf 7181475939) (lf 5534689831825006821388) (lf 7181475939) (lf 7181475939)) (lf 3309873)) (node (node (lf 15235113123) (lf 981870486714056732) (lf 15235113123) (lf 15235113123)) (node (lf 59928820162629) (lf 1130496974353940492) (lf 59928820162629) (lf 59928820162629)) (node (lf 13355929156955920744490) (lf 7674521155976508391444) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3211631))) (node (node (node (lf 79790579942186610048679940) (lf 100059853537291) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1062946280693907596) (lf 1116987273641459756) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1761367) (lf 1130517867491098672) (lf 1761367) (lf 1761367)) (node (lf 974903) (lf 1071946878650482724) (lf 974903) (lf 974903))) (node (node (lf 14027202705) (lf 109955994943512) (lf 14027202705) (lf 14027202705)) (node (lf 4094124059) (lf 1026937269984591930) (lf 4094124059) (lf 4094124059)) (node (lf 121510733373595) (lf 7969732104954111623176) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244303) (lf 6979895364) (lf 3244303) (lf 3244303))) (node (node (lf 10404369013426299748362) (lf 981902372551442456) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 44535120453641) (lf 8634112166567665778764) (lf 44535120453641) (lf 44535120453641)) (node (lf 107598678076773038304280612) (lf 6124994649384040972300) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3342663)) (node (node (lf 1368103) (lf 1053936877918584872) (lf 1368103) (lf 1368103)) (node (lf 1062970472097464460) (lf 1130514567077117972) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7315693613) (lf 792714905257377812) (lf 7315693613) (lf 7315693613)) (lf 3219847)))) (node (node (node (node (lf 548875) (lf 94560952975371) (lf 548875) (lf 548875)) (node (lf 26940786663433) (lf 117653516058664) (lf 26940786663433) (lf 26940786663433)) (node (lf 1712209) (lf 1130496975293464602) (lf 1712209) (lf 1712209)) (node (lf 16040943823) (lf 82470351962134) (lf 16040943823) (lf 16040943823))) (node (node (lf 95117487743109) (lf 117656804573248) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071953480082866342) (lf 1035927976698921014) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 999917878962176150) (lf 1130517869235929162) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 136905708208312) (lf 936839988938145830) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10182728842672787832836) (lf 954863182198259736) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1432179869768663086) (lf 981896874993221696) (lf 1432179869768663086) (lf 1432179869768663086)) (node (lf 6241755165) (lf 792708308187611144) (lf 6241755165) (lf 6241755165)) (node (lf 3277083) (lf 1071975465952804952) (lf 3277083) (lf 3277083))) (node (node (lf 120956816408716) (lf 1035913683047612444) (lf 120956816408716) (lf 120956816408716)) (node (lf 1663051) (lf 138000118751274) (lf 1663051) (lf 1663051)) (node (lf 135255904018658) (lf 828753600296828940) (lf 135255904018658) (lf 135255904018658)) (lf 3424599))) (node (node (node (lf 1089541) (lf 136348502523928) (lf 1089541) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 1035944469373550632) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107619411) (lf 1130525563267301412) (lf 6107619411) (lf 6107619411)) (node (lf 1153052362329948336) (lf 7674611231267590848538) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 9961593105863934033926) (lf 981901273039798283) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 12282388627) (lf 8486457137089800208438) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865689) (lf 6493884492663606050824) (lf 66526426865689) (lf 66526426865689)) (node (lf 974943) (lf 972878686393663536) (lf 974943) (lf 974943))) (node (node (lf 10256777044238889312262) (lf 109955995140120) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 46734412161093) (lf 1026940568519524416) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610177982670) (lf 999873890375745544) (lf 122610177982670) (lf 122610177982670)) (lf 3195179)) (node (node (lf 2885984291) (lf 900805692213379100) (lf 2885984291) (lf 2885984291)) (node (lf 129207314768067) (lf 137997836648456) (lf 129207314768067) (lf 129207314768067)) (node (lf 13282128667113555558440) (lf 999876089399001100) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3506533))) (node (node (node (lf 1105927) (lf 125353386082344) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 1026915279751823404) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400632900) (lf 138001058709546) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1728691) (lf 765702103586127908) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 900805692213133336) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 136347495432250) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398212635) (lf 7674521149379438624776) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227913) (lf 12348883014) (lf 3227913) (lf 3227913))) (node (node (lf 1677893641) (lf 954875276826345496) (lf 1677893641) (lf 1677893641)) (node (lf 98530627489893313900199942) (lf 9150566955237920948296) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369789635) (lf 6272559594774731063308) (lf 15369789635) (lf 15369789635)) (lf 3309887)) (node (node (lf 55528357437477) (lf 1116978477548437532) (lf 55528357437477) (lf 55528357437477)) (node (lf 100344827939107644646129676) (lf 1130514566540247052) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407411962027) (lf 6272586620770541846548) (lf 131407411962027) (lf 131407411962027)) (lf 3482023))) (node (node (node (lf 79791760605869320014209030) (lf 4295442443) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3288719403) (lf 9150503889449974857772) (lf 3288719403) (lf 3288719403)) (node (lf 52232775720983) (lf 138002669437008) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130791) (lf 792724800862027814) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812127763) (lf 125351036780568) (lf 1812127763) (lf 1812127763)) (node (lf 4362575931) (lf 1026938369496236090) (lf 4362575931) (lf 4362575931)) (node (lf 120410684874907) (lf 6494001586253917896712) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178773) (lf 130849266532420) (lf 3178773) (lf 3178773))) (node (node (lf 86871888846994) (lf 1117010363385823256) (lf 86871888846994) (lf 86871888846994)) (node (lf 57729796874309) (lf 8486484175180238897236) (lf 57729796874309) (lf 57729796874309)) (node (lf 129757741858980) (lf 675616916899020812) (lf 129757741858980) (lf 129757741858980)) (lf 3293515)) (node (node (lf 56628540153895) (lf 918834384642424872) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465223) (lf 1130534358286712852) (lf 5436465223) (lf 5436465223)) (node (lf 15906726093) (lf 972858889278636052) (lf 15906726093) (lf 15906726093)) (lf 3441021)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060220952) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128485) (lf 128649974513704) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912858317001) (lf 137999044624410) (lf 114912858317001) (lf 114912858317001)) (node (lf 131407411994831) (lf 7969930271034297679894) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 95118293049477) (lf 125351036977159) (lf 95118293049477) (lf 95118293049477)) (node (lf 91880723694654925561987088) (lf 918834384642506806) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1777753) (lf 1130534361910591562) (lf 1777753) (lf 1777753)) (node (lf 893021) (lf 999890383721447462) (lf 893021) (lf 893021))) (node (node (lf 14295408787) (lf 1035927976698888216) (lf 14295408787) (lf 14295408787)) (node (lf 4362575921) (lf 1117004865827602496) (lf 4362575921) (lf 4362575921)) (node (lf 14832804045) (lf 936849886690279432) (lf 14832804045) (lf 14832804045)) (lf 3244321)) (node (node (lf 14966579355) (lf 774704902110019612) (lf 14966579355) (lf 14966579355)) (node (lf 58829979639883) (lf 138002668888144) (lf 58829979639883) (lf 58829979639883)) (node (lf 135255904018598) (lf 828755799320117260) (lf 135255904018598) (lf 135255904018598)) (lf 3440987))) (node (node (node (lf 4630585349) (lf 85766202163211) (lf 4630585349) (lf 4630585349)) (node (lf 95669055742114) (lf 1035953265466703912) (lf 95669055742114) (lf 95669055742114)) (node (lf 14698586323) (lf 1130500274633703462) (lf 14698586323) (lf 14698586323)) (node (lf 974931) (lf 101165405372442) (lf 974931) (lf 974931))) (node (node (lf 1695889) (lf 1035945571099918422) (lf 1695889) (lf 1695889)) (node (lf 12416491669) (lf 8486484158687564480566) (lf 12416491669) (lf 12416491669)) (node (lf 66526426767385) (lf 6124985639985762959368) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162371) (lf 96764003139632) (lf 3162371) (lf 3162371))) (node (node (lf 118209782210711) (lf 119852807749656) (lf 118209782210711) (lf 118209782210711)) (node (lf 46734412128261) (lf 1035953265466703936) (lf 46734412128261) (lf 46734412128261)) (node (lf 122609909481630) (lf 7969930263337716285448) (lf 122609909481630) (lf 122609909481630)) (lf 3326251)) (node (node (lf 11208532131) (lf 981870486714007580) (lf 11208532131) (lf 11208532131)) (node (lf 1053962173263995074) (lf 1130522262853320712) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 61030211084363) (lf 8191264172823892541452) (lf 61030211084363) (lf 61030211084363)) (lf 3178857))) (node (node (node (lf 581639) (lf 94562295316491) (lf 581639) (lf 581639)) (node (lf 90673421238059478307602444) (lf 900814488306450476) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119311307530389) (lf 1130517867088445482) (lf 119311307530389) (lf 119311307530389)) (node (lf 958549) (lf 792723701350400036) (lf 958549) (lf 958549))) (node (node (lf 401425) (lf 981870486713761816) (lf 401425) (lf 401425)) (node (lf 1107986675685277862) (lf 1026930672914726970) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12765570287955625001034) (lf 6272586614173472079880) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3178765) (lf 114361558171728) (lf 3178765) (lf 3178765))) (node (node (lf 10330573011789929414664) (lf 1035940071326973976) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 98531217821735768159698950) (lf 9150639012831959007304) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007331) (lf 666609715362562060) (lf 15504007331) (lf 15504007331)) (lf 3195205)) (node (node (lf 11611185315) (lf 8486484144393913319452) (lf 11611185315) (lf 11611185315)) (node (lf 114912724082829) (lf 137998105378828) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023324234498218) (lf 7969687075554907602964) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3252619))) (node (node (node (lf 900799099506311300) (lf 119855827861562) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154468903) (lf 8634103141776224976940) (lf 3154468903) (lf 3154468903)) (node (lf 65427317907527) (lf 138002265882692) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577781943) (lf 936849888703545382) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 94561892663320) (lf 10134659219) (lf 10134659219)) (node (lf 4362575901) (lf 1035953265466703930) (lf 4362575901) (lf 4362575901)) (node (lf 9224362949183415074970) (lf 7453232278088559411208) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326229) (lf 114356189265990) (lf 3326229) (lf 3326229))) (node (node (lf 119857371898002) (lf 1035953265466703896) (lf 119857371898002) (lf 119857371898002)) (node (lf 57729259970569) (lf 9150621005030519259220) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 828747003226963980) (lf 1892455) (lf 1892455)) (lf 3178833)) (node (node (lf 88859811120685952419553286) (lf 1035927976698888232) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989323) (lf 1130496975025029142) (lf 6375989323) (lf 6375989323)) (node (lf 1941677) (lf 936830093333495828) (lf 1941677) (lf 1941677)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 116557292929048) (lf 1597573) (lf 1597573)) (node (lf 10920940892388331929608) (lf 1026930672914726952) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 114912724066449) (lf 137999044902938) (lf 114912724066449) (lf 114912724066449)) (node (lf 17248936145) (lf 999881587628425238) (lf 17248936145) (lf 17248936145))) (node (node (lf 774704907479523460) (lf 126450682822667) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879702701) (lf 1026920777310011446) (lf 11879702701) (lf 11879702701)) (node (lf 5973401673) (lf 1130534362313244752) (lf 5973401673) (lf 5973401673)) (node (lf 2105595) (lf 972878685991010346) (lf 2105595) (lf 2105595))) (node (node (lf 14295408773) (lf 112155286781976) (lf 14295408773) (lf 14295408773)) (node (lf 5033746499) (lf 1035944469373550656) (lf 5033746499) (lf 5033746499)) (node (lf 1826911) (lf 74771488866312) (lf 1826911) (lf 1826911)) (lf 3211559)) (node (node (lf 237593) (lf 8486276978811053899804) (lf 237593) (lf 237593)) (node (lf 99740291233317385855918090) (lf 1130484879457419272) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 57731273498665) (lf 8191120057635816423436) (lf 57731273498665) (lf 57731273498665)) (lf 3408225))) (node (node (node (lf 4630683653) (lf 100059182333963) (lf 4630683653) (lf 4630683653)) (node (lf 128654538793122) (lf 819749694476828716) (lf 128654538793122) (lf 128654538793122)) (node (lf 14430134467) (lf 137999849930790) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 828753601907441700) (lf 2023651) (lf 2023651))) (node (node (lf 1433759) (lf 1035947770123173978) (lf 1433759) (lf 1433759)) (node (lf 11946721428) (lf 109955995140154) (lf 11946721428) (lf 11946721428)) (node (lf 136903762026697) (lf 7674512142180183867400) (lf 136903762026697) (lf 136903762026697)) (node (lf 3252619) (lf 972874283515314224) (lf 3252619) (lf 3252619))) (node (node (lf 963870386419851398) (lf 136347495432216) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 97926681079912863791333380) (lf 1117019159478976576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 729169) (lf 8191327221019652587528) (lf 729169) (lf 729169)) (lf 3178801)) (node (node (lf 11476983971) (lf 900805692213428252) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 1130484879725854732) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076604459) (lf 972854492306014220) (lf 61030076604459) (lf 61030076604459)) (lf 3391851))) (node (node (node (lf 1122313) (lf 981879282806915083) (lf 1122313) (lf 1122313)) (node (lf 130303739125925) (lf 981879282807078956) (lf 130303739125925) (lf 130303739125925)) (node (lf 990910679573217428) (lf 1130534359763107882) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8121147479) (lf 7969930278730879074340) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456909) (lf 1116978477548142616) (lf 11879456909) (lf 11879456909)) (node (lf 16711622839) (lf 981896874993221690) (lf 16711622839) (lf 16711622839)) (node (lf 12765570287405265141786) (lf 828752500516749320) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293453) (lf 111055641034820) (lf 3293453) (lf 3293453))) (node (node (lf 50031738707987) (lf 1026937269984591896) (lf 50031738707987) (lf 50031738707987)) (node (lf 57729259987013) (lf 8486457149184428113996) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 8191020978444014092300) (lf 1876069) (lf 1876069)) (lf 3211591)) (node (node (lf 15369347237) (lf 94561892663336) (lf 15369347237) (lf 15369347237)) (node (lf 1062970472298815690) (lf 1130494775867523092) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7315742821) (lf 828753600833699860) (lf 7315742821) (lf 7315742821)) (lf 3449251))) (node (node (node (lf 221195) (lf 128649974464519) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 9150638997438796218412) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215052822) (lf 138003608223812) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1693419988264583272) (lf 1071957877524906022) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10403111059) (lf 963864884028997656) (lf 10403111059) (lf 10403111059)) (node (lf 532539) (lf 954873077803057216) (lf 532539) (lf 532539)) (node (lf 6241869909) (lf 747672311913824264) (lf 6241869909) (lf 6241869909)) (node (lf 3277079) (lf 122052770775110) (lf 3277079) (lf 3277079))) (node (node (lf 1946329101) (lf 1117021358502264856) (lf 1946329101) (lf 1946329101)) (node (lf 57730333745161) (lf 8486529212276024311894) (lf 57730333745161) (lf 57730333745161)) (node (lf 61029808365607) (lf 7674539165976971395084) (lf 61029808365607) (lf 61029808365607)) (lf 3375445)) (node (node (lf 819750800901554310) (lf 117653516009512) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449862223) (lf 137998776188950) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 6494001593950499291158) (lf 1957999) (lf 1957999)) (lf 9059893259))))) (node (node (node (node (node (lf 548869) (lf 85770966892568) (lf 548869) (lf 548869)) (node (lf 26940786663461) (lf 109955995140136) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040714443) (lf 1130534358420930582) (lf 16040714443) (lf 16040714443)) (node (lf 7449927727) (lf 999900282413105174) (lf 7449927727) (lf 7449927727))) (node (node (lf 80999653353768227677749252) (lf 116553870213127) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 963870381587251254) (lf 11745452199) (lf 11745452199)) (node (lf 135804250415255) (lf 138003608223814) (lf 135804250415255) (lf 135804250415255)) (node (lf 140754200477912) (lf 91266445000742) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 7748434236364146507923) (lf 100059450884120) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 483383) (lf 1117002666804314176) (lf 483383) (lf 483383)) (node (lf 761885) (lf 792708305905909768) (lf 761885) (lf 761885)) (node (lf 3162395) (lf 972891875701358672) (lf 3162395) (lf 3162395))) (node (node (lf 121506572181645) (lf 918820090991149084) (lf 121506572181645) (lf 121506572181645)) (node (lf 14497161352) (lf 137998105485324) (lf 14497161352) (lf 14497161352)) (node (lf 108203214755541699262988326) (lf 7969732107153134878732) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3539285))) (node (node (node (lf 1597587) (lf 126452897726488) (lf 1597587) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 1053954470104891432) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839167571) (lf 137999715713060) (lf 5839167571) (lf 5839167571)) (node (lf 140753462198480) (lf 747682207518474266) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 647185) (lf 963880280480464968) (lf 647185) (lf 647185)) (node (lf 1466531) (lf 7822338321638029361206) (lf 1466531) (lf 1466531)) (node (lf 8120901717) (lf 5534653800828964536328) (lf 8120901717) (lf 8120901717)) (node (lf 1941725) (lf 8781623050071129653290) (lf 1941725) (lf 1941725))) (node (node (lf 10256632912558071889926) (lf 126450682773528) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 46734143692867) (lf 1035945568885194816) (lf 46734143692867) (lf 46734143692867)) (node (lf 6376087639) (lf 909801896486158344) (lf 6376087639) (lf 6376087639)) (lf 3457321)) (node (node (lf 1297071878934036496) (lf 8412535038512355262492) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 129206375243971) (lf 1130496974085505032) (lf 129206375243971) (lf 129206375243971)) (node (lf 66527500738601) (lf 972878683977744396) (lf 66527500738601) (lf 66527500738601)) (lf 3391845))) (node (node (node (lf 10000375941) (lf 116557292929064) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416811) (lf 918828887084318764) (lf 59926672416811) (lf 59926672416811)) (node (lf 1744981) (lf 137999850209318) (lf 1744981) (lf 1744981)) (node (lf 2056371) (lf 747687705076613156) (lf 2056371) (lf 2056371))) (node (node (lf 1140957193) (lf 819740897712504856) (lf 1140957193) (lf 1140957193)) (node (lf 7986405415) (lf 125351036977210) (lf 7986405415) (lf 7986405415)) (node (lf 136354006204616) (lf 6493929528659879837704) (lf 136354006204616) (lf 136354006204616)) (node (lf 3514795) (lf 114361557975110) (lf 3514795) (lf 3514795))) (node (node (lf 1677910025) (lf 1026930672914726936) (lf 1677910025) (lf 1677910025)) (node (lf 56630687899719) (lf 8486457146985404858440) (lf 56630687899719) (lf 56630687899719)) (node (lf 7181492323) (lf 5682263784414951669772) (lf 7181492323) (lf 7181492323)) (lf 3326257)) (node (node (lf 8338730055520019054755) (lf 1026906483658850332) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388872717) (lf 1130500272888872972) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355938164155175485482) (lf 7969669061156398088212) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3285391))) (node (node (node (lf 79791760533807327459983364) (lf 1035927978913873974) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062944631225090188) (lf 7822338316140471222316) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106587207) (lf 1130525564072607792) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798679) (lf 828755801064947750) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 112155286634520) (lf 1204243) (lf 1204243)) (node (lf 3959840811) (lf 1053958868151468090) (lf 3959840811) (lf 3959840811)) (node (lf 122610245066955) (lf 8191093033839028895752) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 130849266253892) (lf 3260687) (lf 3260687))) (node (node (lf 87421711769747) (lf 1026938369496236056) (lf 87421711769747) (lf 87421711769747)) (node (lf 57730333745223) (lf 9150621000632472748108) (lf 57730333745223) (lf 57730333745223)) (node (lf 107598678076771388835266596) (lf 6272568601973985820684) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162443)) (node (node (lf 30239321546787) (lf 1116987273641295912) (lf 30239321546787) (lf 30239321546787)) (node (lf 1062970472298815628) (lf 1130517865612050452) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 7315497005) (lf 101165002719252) (lf 7315497005) (lf 7315497005)) (lf 3375485)))) (node (node (node (node (lf 286739) (lf 100064618266648) (lf 286739) (lf 286739)) (node (lf 57727649128487) (lf 119852807749672) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436448841) (lf 1130500273828397082) (lf 5436448841) (lf 5436448841)) (node (lf 16040943791) (lf 936831191234428950) (lf 16040943791) (lf 16040943791))) (node (node (lf 95118293082253) (lf 117653516058635) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 1053942375476838454) (lf 1450033) (lf 1450033)) (node (lf 1108004270019068054) (lf 999910175803162698) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 140754200232120) (lf 8781587019075087368230) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 83418980732527781374738436) (lf 963870381587218456) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362575921) (lf 1026932871938015296) (lf 4362575921) (lf 4362575921)) (node (lf 14832853205) (lf 8781442887394336833544) (lf 14832853205) (lf 14832853205)) (node (lf 3293467) (lf 1071978764487688286) (lf 3293467) (lf 3293467))) (node (node (lf 990878240020267148) (lf 1053928081825529884) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 50032947060803) (lf 138000521404464) (lf 50032947060803) (lf 50032947060803)) (node (lf 1108016365720846502) (lf 7453232280287582666764) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3490135))) (node (node (node (lf 872488965) (lf 136347495104523) (lf 872488965) (lf 872488965)) (node (lf 129204361732267) (lf 1117009263874179112) (lf 129204361732267) (lf 129204361732267)) (node (lf 5839151171) (lf 137999715991588) (lf 5839151171) (lf 5839151171)) (node (lf 140753461969072) (lf 8191120065332397817882) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1187975) (lf 1026937269984591883) (lf 1187975) (lf 1187975)) (node (lf 12416606373) (lf 8043744286519220420662) (lf 12416606373) (lf 12416606373)) (node (lf 8120901705) (lf 630578719320277000) (lf 8120901705) (lf 8120901705)) (node (lf 909407) (lf 999900284157935664) (lf 909407) (lf 909407))) (node (node (lf 10256777044238822162438) (lf 112155286831128) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 55530505183301) (lf 1035947767908483136) (lf 55530505183301) (lf 55530505183301)) (node (lf 1004422578034032798) (lf 74773770584072) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3244331)) (node (node (lf 2886000675) (lf 918820090991296540) (lf 2886000675) (lf 2886000675)) (node (lf 981897982156300482) (lf 137997836664840) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 13282196222757367775272) (lf 76972793839628) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3539301))) (node (node (node (lf 73735) (lf 126452897726504) (lf 73735) (lf 73735)) (node (lf 59926672416805) (lf 1035922479140782124) (lf 59926672416805) (lf 59926672416805)) (node (lf 102762974726248130400632852) (lf 138000118349866) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1126035161941164210) (lf 828759099465662500) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 139273) (lf 918820090991050776) (lf 139273) (lf 139273)) (node (lf 135802102669479) (lf 954873077803057210) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909905995) (lf 7969669054559328321544) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260681) (lf 130854232637510) (lf 3260681) (lf 3260681))) (node (node (lf 5972893717) (lf 963882476215304216) (lf 5972893717) (lf 5972893717)) (node (lf 98531217785703672605851654) (lf 8486529204579442917448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789603) (lf 6493920523659648335884) (lf 15369789603) (lf 15369789603)) (lf 3350935)) (node (node (lf 55528088969221) (lf 7822338307344378200092) (lf 55528088969221) (lf 55528088969221)) (node (lf 100344827939109294114897932) (lf 1130517865075179532) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407411765419) (lf 693635711039127572) (lf 131407411765419) (lf 131407411765419)) (lf 3359091))) (node (node (node (lf 110510650499205) (lf 112155286781963) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288719399) (lf 8043735273822407524396) (lf 3288719399) (lf 3288719399)) (node (lf 48934106488855) (lf 138003608961118) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130775) (lf 101166210383910) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570224147) (lf 126450682626072) (lf 5570224147) (lf 5570224147)) (node (lf 4094124077) (lf 1026940568519524410) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029675210) (lf 828753600028393480) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195157) (lf 972888576092618822) (lf 3195157) (lf 3195157))) (node (node (lf 981871590655615122) (lf 1026940568519524376) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 44535120437257) (lf 9150566961834990714964) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369781412) (lf 8781325796003048243212) (lf 15369781412) (lf 15369781412)) (lf 3342667)) (node (node (lf 88858040197222780681601030) (lf 954863182198259752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6376005711) (lf 1130488178931875862) (lf 6376005711) (lf 6376005711)) (node (lf 15906726061) (lf 81370840350740) (lf 15906726061) (lf 15906726061)) (lf 3473789)))) (node (node (node (node (lf 1106053) (lf 4295163915) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 136347495432232) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448525) (lf 1130514567479771162) (lf 14027448525) (lf 14027448525)) (node (lf 1076488969238724782) (lf 936831192845123606) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 112710479093893) (lf 125353386082368) (lf 112710479093893) (lf 112710479093893)) (node (lf 11215841098488869093392) (lf 954863182198341686) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5973401685) (lf 1130522267685158992) (lf 5973401685) (lf 5973401685)) (node (lf 892989) (lf 8781650069469870669862) (lf 892989) (lf 892989))) (node (node (lf 10537312389) (lf 1053942375476805656) (lf 10537312389) (lf 10537312389)) (node (lf 1597507) (lf 963886874261880896) (lf 1597507) (lf 1597507)) (node (lf 14832803997) (lf 972878683709308936) (lf 14832803997) (lf 14832803997)) (lf 3277089)) (node (node (lf 14966579351) (lf 7379472334386467536924) (lf 14966579351) (lf 14966579351)) (node (lf 58829979607107) (lf 138003608412254) (lf 58829979607107) (lf 58829979607107)) (node (lf 1108016365720846502) (lf 765688907164893196) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3490139))) (node (node (node (lf 1409392645) (lf 954848891969896476) (lf 1409392645) (lf 1409392645)) (node (lf 1053937981860438178) (lf 1117018059967332392) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14295916739) (lf 101166210785318) (lf 14295916739) (lf 14295916739)) (node (lf 811091) (lf 999883785980395546) (lf 811091) (lf 811091))) (node (node (lf 1302663) (lf 1035945568885194763) (lf 1302663) (lf 1302663)) (node (lf 12349489316) (lf 8486529194683838267446) (lf 12349489316) (lf 12349489316)) (node (lf 119311441764553) (lf 6493920521460625080328) (lf 119311441764553) (lf 119311441764553)) (node (lf 3187075) (lf 8191291214212866113584) (lf 3187075) (lf 3187075))) (node (node (lf 819742003734659206) (lf 125351036977176) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 55530505150469) (lf 1053967664244621376) (lf 55530505150469) (lf 55530505150469)) (node (lf 1004422578034032798) (lf 8191291192222633558024) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3375405)) (node (node (lf 11476967587) (lf 1035913683047759900) (lf 11476967587) (lf 11476967587)) (node (lf 1053962173398212802) (lf 1130525561388253192) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 61030211084331) (lf 8781559983183671934988) (lf 61030211084331) (lf 61030211084331)) (lf 3228009))) (node (node (node (lf 1122439) (lf 900814492534374444) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 918828887084367916) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510330785941) (lf 1130522265135022122) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023543) (lf 8781442902787499622436) (lf 2023543) (lf 2023543))) (node (node (lf 663569) (lf 1026906483658555416) (lf 663569) (lf 663569)) (node (lf 1107986675685277846) (lf 1053952271081603130) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12765570287955625000986) (lf 693629116385280008) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3195149) (lf 999917876880851032) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 1053954470104891416) (lf 1269787) (lf 1269787)) (node (lf 1646665) (lf 7896161338824648720460) (lf 1646665) (lf 1646665)) (node (lf 15772442819) (lf 7453151215494289850380) (lf 15772442819) (lf 15772442819)) (lf 3227973)) (node (node (lf 125905692565667) (lf 9150566931048665137180) (lf 125905692565667) (lf 125905692565667)) (node (lf 121509793849485) (lf 1130534357749841932) (lf 121509793849485) (lf 121509793849485)) (node (lf 9224444023324234301610) (lf 6272631656766815633428) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375481))) (node (node (node (lf 109960357789828) (lf 119852807700491) (lf 109960357789828) (lf 109960357789828)) (node (lf 385067) (lf 9150611975841031946284) (lf 385067) (lf 385067)) (node (lf 52232641372183) (lf 138002668585028) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577650871) (lf 972878685722574886) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 94562295316504) (lf 10403094675) (lf 10403094675)) (node (lf 4094009373) (lf 1053968763756265530) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956382669815962) (lf 7674593206973476683784) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162391) (lf 1071971067906097222) (lf 3162391) (lf 3162391))) (node (node (lf 1286173) (lf 1053967664244621336) (lf 1286173) (lf 1286173)) (node (lf 57730333810761) (lf 8412697199984778100822) (lf 57730333810761) (lf 57730333810761)) (node (lf 61029942616135) (lf 693631312992616460) (lf 61029942616135) (lf 61029942616135)) (lf 3211601)) (node (node (lf 88859811120685952352403462) (lf 4295442472) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 1130500273559961622) (lf 7449731147) (lf 7449731147)) (node (lf 15906676941) (lf 972858890352525332) (lf 15906676941) (lf 15906676941)) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 117656804573208) (lf 1204359) (lf 1204359)) (node (lf 10920940892388331913224) (lf 1035937872303685672) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14027432081) (lf 1130534358689366042) (lf 14027432081) (lf 14027432081)) (node (lf 17248936113) (lf 6272631660065350516762) (lf 17248936113) (lf 17248936113))) (node (node (lf 918820095555379332) (lf 128651921014848) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879686289) (lf 1035927976698970166) (lf 11879686289) (lf 11879686289)) (node (lf 8120901719) (lf 138003608305758) (lf 8120901719) (lf 8120901719)) (node (lf 2056429) (lf 101166479114282) (lf 2056429) (lf 2056429))) (node (node (lf 954848892909928580) (lf 116553870163992) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5570617411) (lf 1053958868151468096) (lf 5570617411) (lf 5570617411)) (node (lf 6376087639) (lf 936823494653018120) (lf 6376087639) (lf 6376087639)) (lf 3227943)) (node (node (lf 532509) (lf 9150359765465805717532) (lf 532509) (lf 532509)) (node (lf 99740291233317385788735498) (lf 1130485978969063432) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500755017) (lf 765688909446594572) (lf 66527500755017) (lf 66527500755017)) (lf 3440993))) (node (node (node (lf 4630814725) (lf 9060171816) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 7527091331768779194412) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 1130514568285077542) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 747687702660694052) (lf 2023635) (lf 2023635))) (node (node (lf 1695903) (lf 1053962166686400523) (lf 1695903) (lf 1695903)) (node (lf 12349374612) (lf 112155286831162) (lf 12349374612) (lf 12349374612)) (node (lf 1117012018962530504) (lf 7969660047360073564168) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3260675) (lf 1071953475720249392) (lf 3260675) (lf 3260675))) (node (node (lf 7896026205551422750854) (lf 918844280247222296) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 97926681115941660810297348) (lf 1117021358502264896) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585318752055656528) (lf 972852293282758664) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3211569)) (node (node (lf 12013854883) (lf 918820090991345692) (lf 12013854883) (lf 12013854883)) (node (lf 59928551710789) (lf 1130485979237498892) (lf 59928551710789) (lf 59928551710789)) (node (lf 58830516477995) (lf 999876090070286348) (lf 58830516477995) (lf 58830516477995)) (lf 3441003))) (node (node (node (lf 40133852209157) (lf 1026915279751708683) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318390243469) (lf 1026915279751872556) (lf 97318390243469) (lf 97318390243469)) (node (lf 118761551708308) (lf 138000521003056) (lf 118761551708308) (lf 118761551708308)) (node (lf 8121147447) (lf 936838889426518052) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940557) (lf 100059182333976) (lf 14026940557) (lf 14026940557)) (node (lf 16644513974) (lf 1026932871938015290) (lf 16644513974) (lf 16644513974)) (node (lf 122610379350219) (lf 738665110243147784) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326221) (lf 114354578571332) (lf 3326221) (lf 3326221))) (node (node (lf 10404224881745549475850) (lf 1035944469373550616) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 40136939708425) (lf 9150539935839179931724) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930430971973) (lf 666609717644263436) (lf 59930430971973) (lf 59930430971973)) (lf 3227975)) (node (node (lf 125905692565637) (lf 94562295316520) (lf 125905692565637) (lf 125905692565637)) (node (lf 990906280989769868) (lf 1130496974890811412) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7315742797) (lf 747678908983590932) (lf 7315742797) (lf 7315742797)) (lf 3473785))) (node (node (node (lf 352267) (lf 109960223064128) (lf 352267) (lf 352267)) (node (lf 909359) (lf 100059853570102) (lf 909359) (lf 909359)) (node (lf 122610110882003) (lf 138004682096708) (lf 122610110882003) (lf 122610110882003)) (node (lf 1693419988264583256) (lf 91264163282982) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12013723795) (lf 981879282806915096) (lf 12013723795) (lf 12013723795)) (node (lf 4362526767) (lf 963880277192015936) (lf 4362526767) (lf 4362526767)) (node (lf 6241869901) (lf 8781397851398063046664) (lf 6241869901) (lf 6241869901)) (node (lf 3293463) (lf 1071978764487606342) (lf 3293463) (lf 3293463))) (node (node (lf 6241361933) (lf 774704900767809564) (lf 6241361933) (lf 6241361933)) (node (lf 119311039013001) (lf 9150621006130030886998) (lf 119311039013001) (lf 119311039013001)) (node (lf 65428391780391) (lf 7969687071156861091852) (lf 65428391780391) (lf 65428391780391)) (lf 3391829)) (node (node (lf 1035923583015338118) (lf 119852807700520) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448523) (lf 1130514567211335702) (lf 14027448523) (lf 14027448523)) (node (lf 7449960551) (lf 828753600967917590) (lf 7449960551) (lf 7449960551)) (lf 85770966892555))))))
set_option maxRecDepth 524288 in
private def p35415 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x302c1668bef028e42925edd091214641645ed5091a1462f6c848907380ae41ca848d09117411b7e3bd874f0dbd429634890a4a123424460e50ad805e00cc5e090ab981242a606e825f054142468518bdb11e2085c8488c10a02b037412f9014a14742a460481090d2242ac5d0805721460114817905113960bf44dc50ab8d22053485250a98212191c853c1c90579429649482fd1275428e02b86a1031e402481750a1837a0a1c11e509f980642763578c06a1370a0c0fe50998cfa425e34d87d90fd61fa2393c7cd0e4d3e260568f8900cd425600c8041212706440b95091856a3022847c0b1016e3f92846c53b1831422e29084d6a11341c483c467f8ca210a425684fd0cfd1b1e3638784a10f0a0c7c050838d4202f405890830541421632c867ca107097c0c85081842a30723c9c7eb0f251f6e3ee87daa0ff1ba4056507d8f1e1e8c3fd48f18d2241f40d188f08eff1fac3bf507d8d222852839c0e11fc941c6348907320e141e63489078a0f71a4452882fd14c541e68398acaa0ef307c83ac6af183541ce183869105fa2a82838c301151d41be348823b0472009405e8f7ca0db16647924f9383263e4a835c69301ee06040b95069804a00640f182bc8ddf1bbc3f286caa0cf30342de8c16a0cb011482745318a622e82831c40301854186136826f1865417e2048532a0bb0c7400a505b80a22e9c62d8c51028e0dac03650598086413a82bc3f9187941561098c20a017036c805505381623e12828d051177a05e45e0505182fa05ec5ed504f80ae413634e869f00e2038c318504b856a2e727eacfd500a61b9c39080ad0c0a07da824c0ad1f661cb2395c7e30e55411e34f869d081a18b2822d02317fa00bc0a38064a08706bc2c081f6a083014c7c881f50b02314281fc7d50e3d40f65fa8bdf174e40ee0a18126a073081c1068ba2a06f1c5481ac7d50d9940ce0bc81a6a043014c1069020a06316f461f502f81b601c2816c147034d40ae1fd8c3ca05301440568fdb025d409e349846508ee14dc62250258af2160464450238d261a441d98bcb07aa320a7f3c6d71fce0a5a810c03100c9407e61f901d8b02320280dc7e50dad3e2e7c58296a033302c2c08c149e5718e434d8f2b0f9d3e862b286391f421e9280bc0df202b012404e50138fca1cb27eccfd90e3d40460298ff6a01f05ec0568089201b1b843f186d4a017010404e50098d420104021818e8d6f00bc360806903e21b2400986b70eb60d3a7cec3ff1f39401e1fb83fb19011b163b280ad0d8a1baa360c71b0e461adc36086c90ec63f42802c6e501591af605686e10dca1adc35e86c90ebe3f467e88068a00702b41a786e520031f543af4fff8e461e643b14ffd80a6015461e4ffb880a14da7fcc1a904793fde0d781f09feb31842c0831d06a93e7634986911f393fce18e847706a93fc6012823c9fdf0fec6304fed81da3f5a7f5c0650006049a7f4c0d907e23f4a7f3c7e50e7d3f9602180709fc70ffc0614fe19fb602b27ebcfd701593f7e3ea86fa9fbb016c0384fdb8df63f663ea86e49faf1b9c7eacf47024d31c65d5821918e13f4e05686e905321d1636087449fa3001c1a74fcf80fa01fc6064fcd8fc61bda7e5c0510066033c0a38fc980ca3f1e0568f899f121b22386c7c70e193f1634881bd04793e967d2871a9f871f8c38d4fc18fca1c227dfc2691f7b06dc11e4fbb880a14ca7dcc7e30eb53ede1f68055015a1b9435e875f0a3e0d327dac7091f671f943714fb18d2605c27d7c6b70d9201927d6c0f5026d3eae37e87c70e413ea609380651f4f1bdc7d2c7e30d913e8e3f286ee9f431fd43e74f9f81ae32727cec3d507653e6e36087229f3301040384f978fee1ef63f587bc9f2b1c8c05686c10dd13e4e3498f8e9f2306bc0f74f8f81fa05d27c6c2951f1702b439e8f898fc61b827c3c17702f205ec5f68bd71f0b011c04e4f8387f2322a7c0c1b503f901de02b80769eff0b743444f7d8d2605d27bdc0c10a653de628a845a9eef06fc0e0864e8cff113c3c2867f0d8f1b1c3f04f7581220f9a7b9c667068e11e27b8c2a505711a2e33882dd0d153dbe35986869edb06e40154f6b836e01240f14f67886612e47b34f698866145c7b3c11b08b93d9606085349ec714fc3bf87eb0f393d86328867e9ebf14443544f5d8a3217cc35447818fba1e02381c6c70e053d6e3be87918fea1e423c4c7f50f113d6633584a1024611ea7abc287046d3d562f6851107520f727a9c53f0fb61f743cf4f518ad61a9c22d4f4f80ae03840384f4d9e9a34d41b18d2a9e9b0ddc69c83671a513d2e05880b50a650dde1bb83611a5d3d263b08f478f8e1bf27a2c0bb005506ee34d87a90fba1fb20dcc1b90376193a7a1c405076d3d06337852c80e70dfc0394f3f80ae01c279ec0f5023d3cee02b80e100e912463ad87e30ee91236248863f091914c65d884d1176d14b629880bf0a593ce620085329e6f0ffc1d74f3583c207640154f338cbe12cc33f4f318a321aa2797c4ff0726177c796c4d50d361e44795c7f50fcd3ca614482389e4f06f411a4f258ca219f42b28f238fb21e9e3f587a69e43193408b82b89e3f13ec26b4f1d8fae1fce3fa87f29e37194432e84a30cfd3c66324863f0b26163414581fc9e2f10dc21c802a9e2b06f414382049e2713ec28f8f11885a135233dc6510cf5) (ReplayFast.packedGroup 6 0x438c093831301ce000c0748c6702e62fac150817720d608fc0438bd2824b3f140ca8c5900fe0e440a380bf0d261a448818c91076e321c01383ed07f605cc63e8c99194205dc01a835f1f3a2f4c31090b9048a319a054c39103ca065405f80bd016e013c3498691058202a46228fc5019e051c62c807f04ee3e046168033035a43fc7e580650d921f8c3ad86b5220632441db8c8700520c5c102801518fa15d4092835f06a1440e1f98c86a1ff02a40ca82c103ca31147c08c2d042e327a36bc5bd192102a61c881e5017e02f402786930d2202a4067814720ae43bc8728c3320de08f411f8025005206dc0b983b7184205dc61f808121fe1f9436b80871786433c61a831304e2084c7c650ff8dc61c4c05682ff034d43960f290ef20ae0e440a380cf02ae23c4027807f04ee02b437086e50fc61f54364875f21ca30fc2de8c49188e0194033821906f630d43108c40a1df00bc0188bc320d62f72873c04f006a0dd403350e583ca415c1c880bf009e1a4c34883b7187a0c5c23b834d06be30ea054c391017e1a4c3488fc521ca02a41fa83fd07de0fe47c18c511902322464183b72046051c3108027005e31cc630817306ea09140bb90b8a1cb43bc01990e50eb61f8c3648fc50722013c87f80cf028e439c032510184fe317287fd0e50ebe1f54372804f21fd43be872875f0faa1b94160804f21de43fe03f827721fb033c05650fb86260a6a877cfc51f02308a872d0e51f8a0b041c880bf017a02dc02786930d2207f4012802902e60edc0bb8c53019e051c03f8277015a1b843f187110602069a872cfc505820e440ab88f1010243942de827f1f02308c7e590e7842e316a7c0c0bd016e3e02872c2c1072202f405b804f21ca439c87785751fe63e0461350ef817e02f405b8691040a185c0da8c30a1cf02047e28391017e02f434890ef0c2e02047e2804f0aea3fcc8738c50a1df3174873c2771f95439605e80b7009e07f410181b50aea3fcc84ecc27042e3222841c213043230ba300c35f069d0e467c98195180643940f28bf31f8a2fd413b80cf009e01fc05686e50faa1d7c37087e30d920e44300909c9fa315d40ff4601817e02f402786910c2e15d45fe8c0506d63f421c8cf9307222fdc10c8c0487233e4c0ca8c030d5e301c310853b180107960ca8f93017e02f402786910722180460180cf04f643940f290e7015a1b943ea871f13e608245f890c117ea06bc0fb85750c2e42724f9c0bd0d223e440f78ff917e907967c9860104f6033c1c886470c76079416d804f17ee083418988652105180606789f307223e4c323863b03ca0b6c0ab88f1032a02fc05e804f21de08341048c67184a18043e386fd0e2e43cc87a90e2a1df0e4413d81471f53013c7f587990e4607bc00780051f5127ce1c88195017a013c34890ef04f6033c4f981471fd61e643918f9103de3fe462c4feb809e1b4437f8feaa1f30ff47c149f38a4227ca7eccfd903e927ce87783911f26191c31d81e505b61a4c4f950f78a4604b2877d0ef017a082410880cf07223e4c323863b03ca0b6c0ab88f1032a02fc02790f10c021f1c87a819521e6327a87ac69305fa2a22879c6fd009e051c28f812ca1df082410880cf21de43c661790c118b543be1c8815711e2065405f80bd009e18043e386fd0e2e438e0278693028e049c0d380e721c50e461628f93009e033c13d839121be0834189908321db0c1c43650839f260c4c0ca8c0321ca02b437087e30e7a0a6a1c8cf93032a300c872827b019e055c47880bf017a013c349869121ce02b437087e30daa420c5df802f072205345ec80f702e605dc0448087077208fc1d9906f17fe2fd41de85bd21d730043108c0687233e4c8418bbf005e065460190e504f6033c02780bd21ce02b437187e50d721b843f186c90daa055c47880b10d2601940f3839102e605dc04390e9847e0a821c8cf93017e1a4c348802701ce03dc1db801517b22ffc1c8817d0111420e7c981951806439413d80cf009e02f487380ad0dc21f8c364906b17b200c40a6806504122fc48419014a1cf01fc03d8bf5219e2efa872c3f917f9438e0bb8172a1c30fd405650df858a2fda841cf9321062fc2300c275035e01fc34886e70e4202b40fb85750c02185c7c18ca0a1bb03b403f82eb058a057c85a90db9fbe1c2a86cd07115953ece00a80ad1f661ae2399c7990e6530963488c251f7a312a86bc2850c2d434e8698c1ea18306dc86050d580b2065c2428138a1a70bac62e50d1876e318a3abc7d50ead1d963a78764a19f1a4412c8238a01b403405650cd8fca432e37180ac9f6b0bac0568fb502bd4326018804f019e05e403386ef0219431e07580e918163e4c5f950c585d6312a861c0dd054143063488257047542fe48990bd860e249285dc2eb02bd42e602780c7010e019c85bd0350db142d60768126a1670bac11350b189f610b428f84d6a15f016c843421ba10a086c39387dea10b194484250a58c22428e321863b0b194246350869305060a8405880dd02e23df407b81909f8b1a448504c11809e033c0d381271fbe1c52478cbdb1f264224323863b05ae2f6c84488f1214a3e4c34986470c761a7c608814d028e2f645fb906b01ee0b6c0ba828301623f1415082b504cd3046109814d028e2f6415a8bf097b742244789091181e2f6c5d0820d1822)) (q (ReplayFast.packedGroup 6 0x31443188c8119120ecc7ce9023083606341328c7302f609141ba899698e3147405481251f8a3f3c0278c7104e2420a87ac2cd1f0143ae7e28c5b04da420e05686e10fc61cf487d4c71824a02a402e908318e23e041668198a08b02f43a44f839f9e30340d786dc984b0fe460a4125817e02f434881250e93185c391c6430c76164a092c1250dd309fc13d8c48824b033c09280a9017a013c34886e91892307c6508f8300fa02b437087e30e321c8c62e823d047206a40db823f1862082401981d08e4702a460f807d009e3e0c05686e30fca1cb438480bf01621a4c34882eb035e089c11f8f8702be058c008800309a232541d98c8b0772403c63f8bd706be3e747db8c9c8dd3033c09280a90d5e311460d86e918b20bac39183fb190d1c8e3748c59035e02a460d807d017e013c3498691015a1b8c37287e50faa1cb43af822d0b7a32441db8c87062e1604300c60118f91ba60548c1b00fa02fc05e804f0d261a4411e8029035206dc1db8c2d192208241fb86dd0b02321a163c2c705863caa36ecf9503e10496092819717e61b741088c048dbb04940cb8bf30c8e18ec16d80bf017a190c34886dd20e22a6c612874901522fbc03e827b019e02fc02790eb0e461e6437486d1015a0e541f883fb208a2ffa875c27b13e70c040f746dd824a065c5f9874904f602fc05e804f0d221b740f885750c2e301c2c08bfc8e9302f434881a9035e08f45fa46dd809e04940cb80a917de2fcc067874904f61c6c3f1873d0dba0a6c86f46dd832e049406780a917de01f45f9827b009e1c8c3cc86e9015a1c7c3ea872f0dba02fc05e86430c761a444f98bf5035e0bac1168603184b0e4460349f38152065c5f7807d019e02f43488239219e08fc6128bbe8e9301f413d80bf017a1a4c34889f30e461c6c38f87990fc61f54374873d0e9202b418682eb17ea08f411c8029047e0edc14a8bff17ee0fdc1f590eaa1e708fc11c50f1823611823e8c7eb0fa218e2863c2fd13d140ae11f822698230c045434a9b860243d2182c69303e72a6c1838ac4824b049418281f2824b0c1409080a9033204940a380cf017a013c60580ed216a40ac60886fb178605dc0bc87d517ba1d2482990c71866439613b90e385d60c32182c121015206640928147019e02f41628c0b20562f0c182817702f22f7482990c7186643761758918a18f08fc02790cf04b630d46108271042600cc14a806520c340d43a04305a0562f0c0548c0b024a051c06780bd009e1a440d387310e2e0c1417587c718661d0c11e8239219e06dc11f8c351842084c14a502b8152302c03e8125028e033c05e804f0d2205ec0d387310e2e0bac3e38c330db608e411f802f010d1cc6076807d02be1bde349870b0faa1bec094829188ca14b2092c301028e033c054804f024a07cc605807d216a1bdc37e87e30f8e1b5436486e70e6202b41488c210066019410b8c468523033c058804f05220194016802f1786405404e8c3504b64182148c0a9181601f406780b1017a0a4461a901505422f0c11f8c25805e431a398c0bf017a190c31d8691205631241c8c5930c2d07ce0a380cf015243741c88c0f03e630248608c0d04ea3ea41088c1c83e7051c06780a9017e02f40278691041206ac7d48feb04fa1e6460f872303e50e4686e8391028e033c027807d216a1bdc37e87e30f8e1b2437387210e622f1c612802f0412019286ec147019e08341378fa88e63013c0a390b50dfa1f1c39086f70fc61b2406780bf017a1a4439890dd1f52019413e8005006630ec0f9c1f30aea185a86ec209042243c2863c17b010d30ee62e90c118611cc60278147216a1bf43e3873100fa02c405e81af04ea30be150823f21650e460a380cf017a013c1c8807d216a1bdc37e87e30f8e1b243738721187608341048211184a42a46174c25817e02f43488c25035e09d405681f71fde15d4855c61718d5049605486a1031a04941c8807d0d4202a40c6804f028e0e4485a86f70fc61b2437e87c70e4230ec104820d0df61f5438580ed02ee02f40af90ab184a088486250ab817a433c85490dd184530ee0a380cf017e02f402786911f520194137827504fa00140198c2503e6433c2ba861718b90e460a380cf015202f41c88fa904de09d460790cf18190e4605480bd041a08240f2d0ab181d049635080a9031a05dc0a380cf0242013c605807d01da42d437b86fd0df61f8c3e387d50d921b9c385815f02c2049461f8f9d187a310461d8365006a019a092c07d0c8e18ec16d907105f60e5405640a9817e02f434986470c761a447c9819503ca0e44054812505b6033c62290ef21ca30cc837823d047e00940148173076e05dc61f8081218e0c4c87a8c3521e6433c3e38bc30db6021a863c14721de033c0d38c110e2e431c3e38bdd0db641ac0438bc2824b02fc349869f0d223f1409290f721c60fd41fe83ef07f23e0c6288c891906320431083b320463e741328c61083631cc189824506ea295287bc07f00f602045e28c531f3a43fa871c125009e43dc067910321c602b2881cfc504fe09c462e8c4b0c4243fe29d8c54a1c70e440a390e3024943de1c88147024a013c06790e304ee02b2871c0a90722013c37287d50df643da092cfc501520e440ca80b1017a013c3498c59019e051c03f8277024a02b437086e50fc61f5436a87110df6) (q (ReplayFast.packedGroup 6 0x42747e58c268d9b1b340365117a21e43e4643510f8c42321c1f78c82a16b180456a8bc9990e1abc6454ad58c021cfc3108731990e14ec641460195aa180405481251f8a3f3c0279087015a1cc45e4509f9f9e42d40b280ed213d42d686982eb200d31de8038c5c97932b543008125015202fc05e80b70d261a4488783b718ee304a398c0a9024a3f147e78ad5009e180484380ad0dca1f5437d86e10fc61c445e490b50e62317285acbc9015204947e28fcf15aa013c3009087015a1b8c3f2872d0e120bac85a815ea2070ee41d94bfb82f22f7a5e4cbc9015204947e28fcf15aa013c3009087015a1b8c3f2872d0e122fec1758165216b003c88b4bfb82ee2fec05481251f8a3f3c56a804f0c02421c05686e10fc61b2439f8c5506ca05ec5e29015184600cc0ce8066979304947e280a91f9e18048438ad5009e02b437187e50e5a056c37287d5216a05ec0ac81770df61a4c5e481970a5a11948819118a23b050c094511982f22fac5ec5103815204947e28fcf17d62fd45df8bf120a640ae0d6902a97d7013c0a3812897931804054815b216a05dc0cc817902f62f245f686af17d52f265fd8125017e02f405b86a10d26191c34f869117920adc88c82cd22060f7288cc0bf01621a4c34883b3013e2f342688bd2979304947e28601210e2b5439f80a91f9e02c405e80b7008e2f148898bc8a16b049405e80b70c8618ec0da911897f702a40928fc51f9e2b540278601210e02b437287d50df61b843f1871117f6443c88e8c5d18a642d488f87318e62401a88fc31d0dc61f943b486b90dc21f8c3a986c915aa1cfc05481251f8a3f3c058804f02ee05e480a8bdf1846011c019809f189e0ee41af8399067a01a40ac81cb002944763008bfb221e02a40928fc51f9e2b540279087015a1b8c3f2872d05d6447488bc227047e445a88ec601024a02f405b81a92237190c31d91198b1a07fa88bc73f222b02c405e82a0a227013c05686e50faa1d7c37187e50e5a0d7c18c834f0aea07fc0d490e9044d44460d981b10bce3caa887c1251f8a02a4886c8f12217419c60f5109979a2f5c26891078b7a0e7a880c2e905ca3caa398c0a9024a3f14606804f0e6142d60928fc5015230340278bc502f61abc62c8731832e2fd40a390b50e6242ae17c81a6a10f09dc8804bfb95aa180405481251f8a3f3c05f80bd016e013c349869107660edc7ce83b917f63174627827f18ee02b25fdc02915aa180405481251f8a3f3c05e80b7009e09dc0568bfb18ee3f463578c7e98ef1b943ea875f062e00a4027835f1fa20d3a5fdc27715aa02a40928fc51f9e013c5fd8197183631f48438bd297f709dc56a80a9024a3f147e7804f18ee2fec5df8bef210f00d48074c77815204947e28fcf15aa013c13b80ad0dca1f5437d86e10fc61b2405e80b7028e31dc609803506be019a63bd0b518db0b040fe4ad58c0204947e280a9009e0fec1fc83ed132e307c62e8ca1193a3e740cb8bd705d6301c0bd81470e61180639f81251f8a02a405f804f00ba1a8434986430d3e1a44310860107f20fcc1f68c9918aa306464d8c8d032e0dac1d98c0105d6051c1c2856b18ee0f9c3988ad502ee158480a8c2a8c031cfc05f8691017a188430b8575024a02a47e28fcf009e1a4c3008c5b193609dc1b280ad21561b9420987d507721d7c1d9834f063a324a300c04f017e04947e280a91f9e02f434886170aea0dac3498c6d0c021d7c3b087d50f8e1b9437e80ad04ee303462c81970a5a2fd4232814701da04a2300c04f0d260d4c1a78465063a14b43004c6d817e04947e280a91f9e02f434886170aea0dac39f8621016e14740cc853b18aa09dc35e8217185631b41669086a1571a4c34887790ef61f543a7875f0dd60d3c0568317063a09dc634c3b718a51cfe0928fc50e7e312c0548c0f017e1a84349869d0d3e1a4417590ab0c6231a4630836b07e6318c1d98f9d083606345e3817b135942ae39f90ab18c1441617b8f2aa1a309dc1758011002605941cb822ca15702a40928fc51f9e1cfc6258277009e02b437287d50ebe02fc349869118d20dac855834f062e0c7486850ab817e02f434885750aee42aa881c3b7005207f287fc6af18cd43d610c90eb86d61af602786bca0b71b141a94601817e013c349869119220edc64383170c01401e3578c5898e311dc8144bf9828e42d24cbd00719160fcc64a473f932e1cfc638824117f2416a86ec6e101592fe60928bf9032e30b487a8c6ea0b71cfc63880a920b6086414990dd1839416e39f8c71048a1a7434f81250c6202a47e28fcf009e43fc82d8c8921d62f541f98f9d192543fe638826d0d9a1f543a090fa97f3051c0a68bf117b20ad45fc505b809e01b4873836b18e531c609289971f8a017462c8c5b032e08641388bf521f6418482d473f8d3a1a7c092863101523f147e7804f18e209947ce873f18b63144629821907e609c47c5473f8d3a1a7c09286311f8a31c41328f9d01523f3c027826d0e7e0c4c60a8c1707e63f4a39fc26d0d3a1a7c09286311f8a31c41328f9d0d2202a47e7804f0d260c4c1758fd305322b1456587410e7e0e543ea87e519263204366872d04320dac113800500d131c60928fc501520c4c4ef8219183a316c612c31305d629124cbc1251f8a02a405f86a10d261a7434f869118e20fbc1fa83f9184a) (ReplayFast.packedGroup 6 0x312437480a9009e1a4461d8281041206ac11e81ef0042009416082c5026e301a7cec2c51f5131f66168c8118a20fac8908c82985b0fcc1f68c532242323257bc27104f630d243dc69d0d3e0a2489686308e7f314c89091188aff03b40aec2c5205105660ae852102b215fc300c73f00fa0bac300473f818e034c39f4601994209e43488693190e0fec02780ad0dc21f8c36a860118ce411c64c8f9d07fe44e45e9460195ee328464383fb04f2013c05686e10fc61b943ea875f0e3e180402d86e30fca1cb43ba80a9050631fc64c887b228e15d40ff81a90bfe08b243dc6930d220c5c1da83b9082518066508279190e0fec054804f0c8618ec6228597035e16040fb887b06a60b041628465027a300a2bfc15d0a4232840ac8c8707f601f462c8fc5188a09f42c0857f0a4231640ac80d10c020a04633457f9f8a311457b8c870afe1af41068c6695ef321c1af8c7c8aff321c0548281222e31fc1b28c9882b3033c0ac457d8aee2bda1c7cc451942190c31d8691190e0c3e2cb82c78b022bda127c281219d05662908c9102ba148465083f700fa013c13f80ad0dc61f94384872d0ed205647e28c590b7a0bac888822d001e057a0acc15d0a4232841fb807d009e09fc05686e30fca1cb4622815918b216f417581af045905662908c4502ba32841fb807d009e09fc05684cd09a60564633820d049d0b0e2dd8f2a849f09fc05686e50faa1c7c37087e30e7a2e5c348829b1f160c3c11f823b035206dc36e81ef185a15fc2be82c3049e3caa0acc6e30fca1ae437087e30daa148403e804f0d220a048678239047a2f4c11f81a9005e0b1c043838f02b2005289cc24522060b1a63fc6930d2231fa7dbc0dd07cd31fe1ff80e51f6e0eda397c04f1892322c6358c7f041a00d41af80688c0302a434880c501a2031c0698601047a008406183ff18ca433c5e742c7805e022a121c6af1929057603e80a9009e1a4c348815d0a42090c20383b322560edc64383b918b20c5c63e803506be0b1c64c8f9d17a6031c248826b050a0a2c6338c45048a06bc106822700d240d43974491880e1a4c3489138858f01f402780d307da0b1c13582850516319c622820d21690b1e1f680d30d22185c2ba84130922451a121c52100fa013c648824304d60a14145828918ce311462c80d1035e083464383f30dba15ec64f42438486100c2908c9100fa02a43108c67225a327c62c826d0d22185c2ba8c87048f03441f990f48487148464884cd09a62e5c0ae807d009e326406983eb228609ac142828b0512319c6228c59041a06bc05686e30dca1f943ea872d0e3e3e2c1168f91048e090c2df82c6a28b0fac027831d2289451e027914586ca0d3a8a1c521192232642908c8706ca0fac069807d009e445c62c8277015a1b843f1877508260eec63e5117809e1a447e2823d188a06dc13d91171859450606883f90af643d285ad0b5015944fe3f18775082544f610686dca2771a7434f8630a2730edc0119134907f02a42018621225a318c89c8c93043220fc061512d8d2208f4010912ca273318c629869f01be44de5e68265184b091461251358d261a4489883b2a25b1a7c3488239047a030c0db912ca2670fbc02783650a3e0d4a82ec34d18d3119409c415d82ba31a489980b920b944ce34882eb20ba3164010823ca25f40340434fb78046030a634c4d10d261a441758fb70042008c05c80bb047a31a282ec07d01521a7c34882eb18b23f141448239225608f46228c91035206dc13d8c2d0066417464c8403225d417602780d307d602b437187e50d7241746435131883e030a7dbc4d105d63edc628912b190144be0618621225b037c134512b8d220a2411e80290d26101c1db4fb785d60fe4268807d009e1a4c3488fb7081a100c8908c530c020ecc067802f0772403c1388124a243100c321863b0d223f1414483909f6f0fe4268807d01521a84349869f0d22446420383b3076e00a418b83e7010644847db860122530a2411e4fb780fa034c1b28fb6a2431a441358271018608f406e8c4aa233013c3488c53191a033c7e28289047a0d9461f81b704f630a488bc0ad041200cc85ac6e5206a01a284ec52315d540ae630862119052b566508477180d1cfe5e98f9d19311bde8918c948c0331645e28c5509a23e7462941259896188462a40a9819e02a4300812518291b3660380ed05d60592092c73f0dee049430080bf213a4462092c1250c021cfc89081971f8a314437b82eb0d991cfe092873f0c02448239fcad5024a1cfc3009117216a02a47e28fcf009e02b437187e50e5a1c247e7902b02c60bac63b502b98ee0bac81546d78d5e1b5a893cf8705d608fc892c165001e089a375c6eb0159448e3578c90a223140417585bd09a2134c868822b045a0e6c5cb86ab05ee444288fcc0309a22ffa85dc6af190d42d685a911f0def065c30080a9024a3f147e7804f17fa42ec07681470ded448613b8fc518a142ee5fe8c5101da42ea88fd0b5032e056c88c80ab0d9a180405f909d82f6322c1f883f720463202644c7d50d751b360bb86010e7e02a40928fc51f9e013c3108c8917fa3144641837b02f6051c8158bcb0e5e40543ea909d0d99446685a8197223140ae0bb817902f62f8c5e5901520a640ac613511982ee180439f80a9024a3f147e78bfd18a205ec13b8bcb202a)))) (q (q (ReplayFast.packedGroup 6 0x1cfc84380ad0dc61f943b480f30e7e22f47e2815900fa2e443008401080a45345fd8c8c8e7f10242018c9881e303cc45e8fc502b2013c078908700fa013c05680b5117a0a0c02d873f05d6444c7e840f180fa1a4c3488407080632345ca8c55063a09dc17580ad15e61b8c2dc85bf0d5a1f94384872d0ed20594078816281e703cc61d853b1fb345246434c3b81e614ec61d4c6f8dc61f943b488bd1f8a02a434985330c03056403e8ca118b218045fd8c9098770d9445e8fc5229210340ac805d0d263164175838515a52fee18e910697f31a4c84e40f381e610348ac4b919f8a316420286e50faa1d7c7e2913918a51cfe3578c3a81e722f47e2815900fa013c34986910812101c39f8b9118a2321c64082eb04ee2bcc05685b90b7e1ab437187e50e121cb43b4816302ca4344078c3990a1a003c07980f1220a089a39fc07d009e2fe40568277117a3f1439f8c4c97f31cfc2048c6f080e0d94291916c8e7f101c20488bd1f8a01f4027873f015a14ec13b8c588e7f22f4141805b009e1b943ea86fb0e7e15d410182c1059a14ec5fc8c028e7f1b943ea875f0dc61f94384873f228d2f261f483ed228645ba5cccfd901592cbe13a8f90917b02a434988bd07d214cc59790f919420fec5e44b2f87d216da45ec8bd17f645240ac86930c8618ec2008409229a455462085970b022bc417e8b2e917b2e642db917100fa013c5cc85b70dd202b43748bfb02b202a434986430c76165c5e491270b0222f457882eb0d5e45e462c51278dc61f94396870902b201f464e8c3b01ca0bac867d12702c52e665fd90cf0dd22e645e44ff999321abc64e4b998c8618ec2cb917100fa013c05686e50faa1c7c06081590d261a445cc858115e20bac18386af18b23fe40fb4b9980fa013c05686e30fca1da4396870902b21a4c3488ca11732327461d83ff04860bac0d790d115e6058c0b28227073216e42df86ad0a1a03cc0789104a19f2fec03e804f080e100c6468c4119060c7413d80ad0dca1f543af909f069e0dac64d509f8af6326a613c7e50ed12fee5fd83e907da0fc42db8c8a97f72fec0548693184e14ca639c2810185309e5fd807d009e102420286e9015a1b943ea875f184e30f461f831d2259309e03e804f015a1b8c3f287690dc21f8c36a8405018205643488c2706ca0c7c6408c73073a0e642de8007213d309e03e804f015a1b8c3f287690e5a1c2437087e30d9218ec20486430b2e101405d8159219e32046398c270731433e03e804f015a1b943ea875f0dc61f94384815901521a4c86782eb02ca2bc4073801101da16041a68c69180d433e03e804f015a1b943ea875f1876433c2c090c10d7a45141048c28a2df0fbc6434bfba2de2fec2db8bc8a2f30a048ba5177809e02b437087e30d9201a400286dca2eb1a4411c9173853e030a8b7cbfb02b2013c8b78bc8a2e331143578c48a2df0fa4060807d0d22101c6408c3d04f602b437086e30fc61f9436a87090e5a1da46398399000e434484fcc51049e08e45e5823f011531ce1dd8c72984f01f4027800721a201a462882092182309a5fdcbfb0b6e1ba41f6807d009e427c056516b9866093c5e151699892445e2bd8ca2a13f16dc37287d50ebe1b8c3f287090dc21f8c364911706ca0fb484f91470b0245aa88bc53b1941427e0ac807d009e45ba5fdc36507da01f402791690dd202b437187e50e1245c4232909f017605640548bfaa13f01f402780ad0dc61f9438480c102b2055c348909f15aa445c860823d08ee2fc40d4911117e545c637287d50ebe1b8c3f287090dc21f8c364836507da056403e804f069a45be003801100ce06740b0516d809e1b8c37287e50faa1c243af873f069945a61f6807d009e45a4056827b22d714ec6225169880e02ec1b283ed02b202a402786e30dca1f943ea87090ebe1cfc1a6914708ca2fec8b3d1670af6311423b8bf2a2cf327c23b8c0497f704e4060807d0d22009407380f5047a05940b082eb17f51cfe0ac807d00220c740b282eb0e7d456e0568fdb025105660ac86930152456c2995165815a1b8437287e30faa1b243af8067000e0d328b1c69d0d3e18b21c8c6430c761a441358390a2c30c5c18e915d1919457e321863b0d220e428aec6930d220eda8adc159081210048acc69d0d3e189a8abc5bd151d45562008c82a29f016c14180c2861f323464e85bd061d2e2e5e7824f18a906c6384872d0ed206c2187c6430c761a441878c40970f0c4c56545b78c8618ec348914e8aff1a4c05483e90a65140603e857e863f102464541b38e5a1c2403e801100260c7c0af822d044e140417b85b71e5906c6175827700fa134c26690d10b7a0e6c116822b0772179c00781ad036606c411f86ab02be05dc17b80851e562e1c5c591538092028a8a8c7f70d61453e1428390a29b10042048c9ca25b013c349912ca2971a4c0548fbaa27344e48a4c0a922871a4c2995139863a3f14027869308023154896c36505220d320e8c6e10fc61c643488239047a08fc0d481b7184200cc10981d0a2330c7402780ad0dca1f543af80a90d261a442c0914506aa119429b80c1080208f463281a922794446027858104121b72867c27f00fa013c05686e50faa1d7c6298c3318a202a40278693063a16041aa914508ca31542008536a08f11948144c3b8dca1f5438f8c5d1f8a) (ReplayFast.packedGroup 6 0x1884067828501e202a43508693072e2a6c60c8b8b9f6205d400f80f7189a030a54dc0cf072e03c405486a10d262a6c5c58c151f6205d48a780f718992e2e06783970b6d2a6e3488285019e0e5c30b8575171609dc03f804f0d260fb41b29149015a2a6c37086e50fc61f543ba875f2266104c8818c90872f03c4204840707d202ec5c5827700fe1884054804f0d2602b437287d50df60e5c62f8c2d18321cfc7c981751802039c07b8c6988ee44745f34c5f81e202a40278693182a3e4c0ba8bfd004a039c07b8be30286049c160909a985b03c4054804f0d262a6c60b8c911f2605d45ff80e701ee11dc88e8be4872f2e2c03f827707d2013c05686e30fca1ae42038621072e30ec6208c2d19190e5e03f80f111e202a40278693182a30f46408175035e0e5c07380f7002a00c45f14c3b81e2102420383e901521a4c54d8c17192230fc5eacf9302ea2ffc0738bc9858a31c25c5c621050a03c405486a10d262e2c5ea8fc518aa30345e48fb102ea03dc61d914f189b03740c84c3b81e230347c98bf50d2602a40ba80f717be050c01888f1009e101c2048bcb18b22e441cb836508ee019c1a68c319f721b225eac5b717160a142038bd517222f2c13d8c2c9717031c0698b8a985b02041f480f1009e02b437287d50ebe2a6c60c873f213e3e4c7f98c00972303c405486930d2230545c88c5097ab03c405486930d22302c5c88c32979703c405486930d22305c6298b919fe205d254dc0f111e20e4c43dc08106ca013c248c0ad227e1b820acc04f01021b148a240f1819e03c424881590d2615fe17580f386262b12078c0f118c203cc07883f307f2318c8a58c66892303cc0788159092243e4366872f07f615fa397c69318ba3f14624820d0626283a366cfef18d5124607980f10152049462883f9185a452c62c412587d221ea079cc3b18d203c40ac807d009e09c405686e30fca1c243968125092203cc5ca827100fa1a4c34882eb15e605940b19163001e03ac0bb8227047e091412090230e5e18062de8c8081e71244092807d009e30ec07880f31f8a09c405686e50faa1d7c37187e50ed21cb4384815901521a4c34882eb15e605940b18011001e03ac0bb8227047e091412091630d9a1cbc35785ff0c020d5441fc4650a6d1cbe5f68bd71862012c0e846cd80fa02d420083ff0c024424357809d17da012c618449181e63f146268c51092203cc0928c3b04e2056405486cd060b2a6c18246cd9f8a01f434982c1059a31dc5fa853701da411a248c0f31f8a31a462a812518ba01f40278c3b04e202b437187e50ed210043578600824b31a403e804f187603cc13880ad0dc61f943968709024a0a2c02d80f102b201f4054869105d605940078227048a44ec20184910c2e030c41f857501be2f541238bca824b0a2c7e2869118aa100c30b857518a243d462d40f3987601f402780f30dd202b437086e30dca1f8c3f287d50e7a1c24396871f024a1cbc0ac8c69172a1ba403e86930d220bac5798165001e089c12290230d9a21d68188c488d9b01f40ac82eb02ca039c34988750152013c1068f911fee0b0462f81370d991cbe0928c3d024a01f402780f30dd202b437087e30e7a30ec0ac820d17221cbc6458c5f8d261a442ff8af305fa0a6a5c8c12518a11cbe05686e10fc61cf43488b990dba0b040d48a9b047608fc14a412580fa013c07986e9015a1b843f186c9024a0bac31d86430b2e03c40ac86930d222bcc57885ff0e5d074606f809c824b03cc03e804f0dd202b461d8125189230cc0e891491fb1074606081d0824b0564079863b0c86165c03e804f0dd202b437287d50e3e1b843f1873d18761a4410681251f160a6c11f8a9b04760b040d481ee824b1a4c62e90410b020c1c57840f381e609dc62f8c6900fa013c0798277015a1b943ea871f0dc21f8c39e8c3b02b22e4462040f398d203cc0928c3b01e201f40278271015a1b843f1873d193a30cc1c8c20d21f503ce1c880f304ee317e61d815900fa013c05686e30fca1c243968c5f05d605940b1800f02ee089c11f824504822f0c80b8c2098bf1b943ea871f0dc21f8c39e804f172308347c882c115360a6a079cc3b18d2056434980f318810e4661d8c5f080644841c88b9106d6316a62fcc3b18d21a446208c5504f60a2411e8239035208fc7e84c3b81e230ec6348c6518de10048a44c3b81e231840788c6918ca44846258c3b06be317a079c20d01e53f663578c449fa301f402780ad0dca1f5438f8159041a3e340f782c115353276054887a98df43fc6354c69881a03c489d4c3b80fa013c0788277015a1b943ea875f0dc61f94384822102b202a434990c510ea0594073801101da0d346348bf6972301f402780ad0dca1f5438f86e30fca1c2437087e30e7a1b240ac8c33041a01a4001800502ca07bc17c829a917b319c23b8bf681e70bac4ff40f181520a3c45e80f1179203cc81590f90aff15fc64340f397920fa414183f901e631fc310899681e71a4c2998c9881e303c407988bd0506016c14780a9172a40ac5c88fd8972b455485d8c8b024b100c64140f181e622f41418fc500fa013c0788125210e02b4637807d117a3f1414180f301e2049402d80a917231abc06180e519390496147804f0d22185c31081250aea458464d827706d6400a078c0f3117a3f1403e804f01e2)) (q (ReplayFast.packedGroup 6 0x133e3508bd88997133c2658f2a863f056409580a90d421a4c18f8fb102ea007c07b8bcb22760a2c0618bd981be06425e5c159063e3e4c09580cf0d2602a40ba80f715ee457c14486b718c62e2e61f8bff17ca083436bc2c502863ea235bc31d07e6020457b8693015205d407b80e71f26013c05686e10dc61b943f187e50faa1b2435c86fb0e3e1adc36b89f397e62f74813911c8daf1a4c054817501ee039c7c9804f035e00540188be117b208341628f908d6f1a4c054817501ee3e4c6258bdf17ea1b5c619431f82b204ac0788691181e305c1388081063e0a2c30b8575048e307218fc12b01e2303c0788c0b041a457c1448c0d035e0fcc040827101a2013c05686e10dca1f8c3ea873d0e3e27cc14d4159825602a402786930d2202ec06083e9019e0c7c7c98175004a039c07b823d0e4205646308c8117fa2f8c0408143015a1b8437287e30faa1b2437d9021024e31b461e415982560304348869301520c7c0ba8025047a1c8407b8f93080602ec35b81ff0aea0562390c27704e2312a0acc159193631546468c6500fe091a35bc0c10d221a4c054812b063e05d4012823d01ee039c7c98403019e0fa40278af7179601fc05686e10fc61b2435b80cf188230045f38c650daf050c81046b782562bdc06780c10d221a4c054831f02ea009411e8f9301ce03dc5e5807f0c8e18ec16d8c3b06090c7e078840908060c220f2c53b183504ae0f280a90d421a4c34f8691063e04ac7e2828317161adc300840d07663edc8a7412b863e03c405486930d221b5c09583b7182a1bf6013817482571b5c0f286e9063e03c447880a9009e1a4c6168f9302ea2e2c07380f705023f5429b846518be3f642de8c3f17fe2f940d782c5028604ac37e87c70e4240740fb4fd99f12314a62fc04f180e317462482c518be1bf43e387211f2208446514fd5850242ec7e84f898d2602a40ba80f701ce3e4c07888f1009e02041fb85bd18662f7c5fa8143058a3e240934fd18d2602a40ba80f701ce3e4c0278c5d1942317c03f90f91f131bf43e386e721f91b5e18f8693015214cc0f2831f01e202a434986910dae0edc0138f7d20ed1b5e0f286e9063e03c447880a9132e0e5c5c5828118ee01fc36b8693015205d40738f93180e2b5462482c5019e40a25c5c6a10d262e2a300c0f122190c7e18f8601018202ec0f28fc50d6e1a4c0548175004a446a63fc07f20511ade07888f10152306460f8c7f20cd1806078831f172203040f280a90d261a443748601182a3e4c0ba802501ce03dc11e86b718fe320a5c8c0c101e223c405486930d2210048a68405183232340ba85bd004a08f462a460183ca0c7c06080a90c0231fc7fc460183ca1ba406080a90d261a443008f9302ea009407380f7047a1ade0678c9c8c030fa406080f111e21a4460f8c0b182e419c04090c1049e08f46048bc10352031c888431f83ca02a434986b7063e18046168f9302ea03dc7e2908701a60fa40278c7700fe02b437087e30d9242ec069804f180e2fb4651803102860dec03346018d6e07943748f88863f030407888f1063e10143008b909f13034c1f480c10152013c3498691185a3e4c0ba802501ce03dc11e8c51187a2ff45f1807f058a050c7eb4c9d87d203c4478804f179601fc05686e50faa1bec62f85bd187e2ffc6268be498bf013c6038bed189a31225e5c3e90182013c02e8bcb18662fd404082c5015a3f6c81e4c2d81e2305235bc0c10176079405486930d221adc7c98175004a03dc11e908710ea07fc2ba8c2d080a05661b280d307d20304027815917962ffc5f2807f0062050c7c44c2d83ca30b435b487581821a4434980a902ea009411e80f701ce3e4c616840510e92f562de8bf490eb421c06983e901e223c40278bd515d601fc05686e50faa1bec43a804f0b02301c5f68c4d858a40ea5eac0d307d203040278159192a30fc5e58bff17aa2f92616c0c10d221a4c0548175004a08f4843802706ca034c20683e9009e102c1da83b918ee01fc2484bd580fe06bc16281431fa92bae62e858118651ade07888f1183e1adc7e28aea8d6f03c460f827f06ca034c1f488f11816160435b8aeba0ce101483a46b781e2013c860824f18122f0410486b6872f03c483b41e583ca18842db914901e202a48a7829f21220c268468c1a83cb0e5c31080cf01e202a4349863b0c8a0fa42038409185a079460c873f191a3e4c0ba80811802124c073847715d60c245ea4c2d81e20fa405d80cf050a02a402786931722305403f82771f2605d40568bfd01ce03dc3728be30faa050c37d812718be0b1461e41e581e2102420383e9072e033c14280a90d2618ec32281e51796305c648807f04ee3e4c0ba8bff0926039c23b8aeb17ab0c1c81441e597aa3f1420483e90176033c14280a9009e1a4c0f28f9302ea009407380f703fe15d48a281590ec209dc3e38c5917ea2f7c37e887b88ee44720f2c08117aa3f141b280f107d2033c142828f009e303413b887b015a0ef43708bc10fc61b2460e90ad03ca085c0344bd581e2102420383e9019e0a140548693185a30fc5e58c17192209ec03f8bd4985b10241f4828501521a4c3488c2d1f2605d4012823d189a31c613b827b1865313618e808106ca033c0278159015a1b943ea875f22ce0d32616c0f107d2033c605827b02b22a6e2bd8c1c872f) (q (ReplayFast.packedGroup 6 0x2a245fc8c45058a300a300c3e909a2447c622873f01da0b1406b80ad0dc61b943f287d50e121bec0af819d024d0c26323863b05b6314c6198bf5058a2fd4349863b0c8a0564628849318b211dc2688aae83671804184839703661a4c36b8c950d5e14cc64846d78d2614cc1c7440b987a15dc623438f85d6102c2de86af071d102e31d86430b2e322c65084d110e90e5e8858bda8367180418486d707d202d402c8c711f9e1a4c321863b081614742008ffd0b2e1bdc5c98c3f19021c6c64a82eb0b0202b457886e30dca1f943ea81b30ebe0e5c1a746f786123f3c30086d7081610046388ffd07d202d4349869105d60c3c37b8af30b7a035c05686e30fca1c2439690ce861f0c3c64146f785d63ff41f486f7117923c606b80ac917b0fa405a8059189206bc06b80ad0dc61f94384872d044e08b411f83931f0e057c00180eb201e2fb45eb8047205d1bde06b90cd0361102e205840d0dee22f465082eb0b7a0e3a45ec63b0c86165c2688b9510eb1a4c17586af22d22bc236bc0a90c8618ec3488ba517622eec17585bd0b2e0b1c5d743098c4231c436b8c1901ae0c242db46d78dae16da397c53b19191b5e310860118e20c2438d86d701ae1cfa38dc0d719191b5e175869309a2068449146b78152035c5d9460198a6180462e83f71866014c0548ba701c201646388fcf0d6e1b5c05680c90de73e645e246d798ba0fdc61980530d261b943ea875f18ee14dc6288465063a2bac1aa46b798a631741fb8c3300a631c435b80ad01ae315420090068d6f31741fb8c3300a61b943ea875f0d5e31646288401063a2bac62a834f06b2313a300c0590b6e314c3108c5507d630cc02980a9174e31c47e784090c0202b40668bc5008240ba300cc5318a20c746068c5909a20fac7e786e30fca1da41cc83bb189d0c2620486211f9e0c7c18483e91ffa02b437187e50e5a1c2420480b5050a0a8411f82eb044e003c0d78165187e1344622439786ae01e218fcc550a7631620f2c10d0f8e1bca0acc4090b6d04ae20481e481e3013c056804f0dca1f5437d8c6d024d02a609580a902b20c7c02d8fc50e421804348869301e202a41cb8c8b182a05d401383b7080a42ea1cbc6910d2602a402786b7072e05d4067802701ce03dc1db83b507d20ffc20283b90dae02b403f90f718b11b5e02786e10dca1f8c3ea87750df61b5c6008c6919311b5e1b28412872f03c4054804f0d26303c5f78fcf183e03441fd80ad0dca1f543af839722ba0c5c609835f069a119423b853718351ade07880a9009e3e4c6078fcf183e03441fd80ad0dca1f543af839722ba009c18b8c1306be4172300c05b080e0a2c89a913a863f04ac57b869301e202a418f8c61182a30f40688f9302ea083407b86d6863f04ac0ac8af7063e1a4434980a90c0205d401383b710ea0ffc2028ff88c032bdc18f80f1009e307c6078c0b20320fec068820d18260d7c8bb86c1001607c21cbc405072d0c7e07880a9009e101c895915d004e3df46098c0f182a302c606803506be034410680690d921f8c38d8a9b1fed056618f8c8102b21adc7e286010d2602a40ba80f70256033c7c980f111e2133c843831f009e020445b872f015a0fdc1ca8bed02860c4c49a472f81e223c47e288b70e5e16f4628472f8dc21f8c364804f17da00c40a180650432328a35bc12b02b20c7c3748c2d0d2602a40ba80f7019e3e4c35b8b8b18c11ade0ac86e902560c7c61680f111e21adc11088bd0d9a0fdc1ca872e917b41bc11f80810d2602a40ba80f701ce3ec40bb80cf1f26013c05686e10dca1f8c3ea86d50d921bec45e89f321de2fcc5ee808702862f0c032825b20a927ce0408bca917b013c5fb8be1189a30d235bc693015205d407b80e71f263e2462f431f82b204ac07888f1063e3f1406784cf0c021a4c054817501ee3e4c8438997009e1adc45e8c5317fe2f9403f8031028602b437087e30d92019c1b28b910a6522f6843804f010202b437087e30e2203c44788f93116e02a47d88177028e21ee18981a68d6f180434980a902ea03dc0738f93132e03c4478804f0d6e020405686e50faa1bec45b887b0b7a2b5488e8bec90f7013c5ef887b18b122de5ea8c068d6f013c6298bff17ca324403f814308ee456a267cc63189616f4635431f82560564374831f0d2602a40ba80f701ce00947c980cf099e14cc0ac86e902560c7c7c980cf0d2602a40ba802501ce03dc2678997009e22dc05686e50faa1bec4f9815902561ba418f8f93116e1a4c054817501ce033c4cb86b7117a41bc5e5c23f179522de322863b0926190c2cb8081192a2ffc648901f08ee22da5e5c20d009e3e2a45ecc6321be2fdc45e808120511ade18f8f93019e1a4c0548175004a039c07b84cf132e013c35b8c771fa2318c03f81af203e44f2267c691018208f464e431f932e03c460f8601182e302c04080f1181e034488c907482b304ac07880a90d26056418f8bcb00b644ec1458c151f6205d406180f7099d2f2e0ac8693015214cc5e54bd993be0bf44ee4bcb8256056418f8c2d1f2602a47d880cf0d2605d400f80f717960a2457b804f17b230d461990ef17e62f74622807f0286415c0568c470dc208647d74bd982560c7c6168f930152033c349817501ee2bdc5ec820d0daf2ff436b8be297b304ac6304bcb81521a7434f80c30c62) (ReplayFast.packedGroup 6 0xc4c06a9079072a0a345f980511fa50a360298fd282b7191c31d82db060a134c61a8b8f18d6437c146831120e23cbc17e8a83013617fc391815a851b0c1426684d30afe41e2113c6470c760b6c57b8227060a1334269807d0626035483c8395116e014405686e70f8e1d2c14685bd0b7616d45c68c33058a140453f866322010a366248c5d058a438a113c691099e431486c4159811600841848c6e81e7022c0108af700fa1a4c0798c3f18c6325418980d502b2090c648830f0a660fa41c7415998c60c4c0548bb100ae1a7434f828d18a6180417580db05861ba2079c08b004203cc0ac8227061115fe2dd85b5153629fa113c6930a661a7434f8226871f014c34880c1080208e411f825b1fd23e341038c2a861f1a4c7bd81248613008418481b313410c26350818d0d261a44189830f0d5e2e5c5e9817b138a26ac18489ca861f1a4c6508bd709a205ec4e2415995ee30d43668c6b0d5e319c2bf8158849f1b943ea875f00ea0d5c1a7415980a601f43498bc7019202b437287d50ebe0494060853708ca3fd2092c69f0d223efc11c40f38d3a022c010869f051a0494127815900ae03cc06d82c38186089e200862c81e7022c01081250d421a7c132818d058621d412786931e72022c01081250d42063416182eb01e6093c3498533035e014c1758af700fa0fa411387e50dc60e3c187422785d601f439681b1044e09145eb42c38d3e0994349869118ba2e345e2831302f627144ca89ab139613ec26985e105de0ba435582c282b302a43488bbb174e16f41758b86824b2bdc3498691099e30d462590c50d9a31ac43e8af315960c040d887e50e3a410c630402181161a440ac8289004202fc3a440218d3e1a441448239047a06dc1348021003608fc57b807d0152049447884090186036c4f98ba891e32bdc03e88f1205e27ce0548ba501aa40e40298f8a91e302a45d48c6701b6030c201853b18c905663488159017e411243acc2517850566045815918a60bac63186930626417c374c693158a1484648460198a6318c34f913682b3056420186930a66093a2bfc0a903662ea22bec6e70159093e045824f03661a8434f8265031a15f4175857f01e613446128bd281e71a4c079457f8d262f1c633817b09a226d22bec69318962f1462c817b062613444e2424f81521a4c5d38ba90a6215fa0acc15918660bac0458c350d260c4c56284d120be31120d9c04100ae40ba0acc08b02b22bdc34981b320be014c03e831f05d606bc2be86e30fca1cb4113823f049d15f61c78c6519320354870438f87d623c2127c04101b61a8434f83dd014106ce35086930d3e0f8c0c6905f0d260c7c175838f09a226d40cf8ac482b31a4c82f82c681171a440ac80bd0366305c605808100a609ec2be8397183e4304127823907ee30245e0823f00721804064808a8c030f04609457d981609ec0298c17010202fc05e86910c42185c60e8c190aea0fac2be90c1049e08f46048bc10352082c300457d982e188460c83eb017a02fc34886170aea307460580a917421ba4066857d17811ba613d805301522e847c1820b0b6e3022300c0cd0db916de0228f4e8afb01047a7440ba18e27aa1c7cbd3193205ec1de89ae858f02a45db853b176506ce31d8159017e16dc32185970c8e18040ac80bf0b6e1ba431d86430b2e265c7fe807d017a1a84323869103660b6c4f982c7044243041278239047a063411f81a9071e102c61e8bf322d6308418e80ed02f600e4064801510ea021a205c2c517fa2fc45df85810192301410586dc871f056c205902502b71a4c5468ab502b626a2163c63b0c86165c348838f058e30f46198c4705d616f42be49f38c76190c2cb86a10d2631246038c8b058a328c2bd8a8d156a434c0ad824f031a26a2300cc3f192a407c30082db17fe0b1439fca8d05fa2a7a300c19722450b1e16282c705d62fd21c7c6910c020bac8ab41b382b202fc2db80bd0d22065c4d0838f0e7e31da0acc1b301522e840ac869105021cfe4f9823c836705643488281047a0084860824f047208fc39f807d036603843564a9b85d20b943558f2a8367265c7fe80a9176206cc4d08a8781ca100406149f381c21b5a4d0c0a9177622f63578bb68e7f05643488281047a02a445e80b50e7e1b5c5d048bd8d220a0411e802122e91cfe03e86210d2205641408239047e093c86082211ffa31f439f85b7016a1a4414086d7047921d664486d88e7f02a40d98bb08daf0084356c01b00e106ce0548ba517662e8c5cd827b00720ef4066808ba01a022a0acc63b02b2190c2cb86ad072e191c0d982db05d61b5c61f8bff192a407c1628a8c8daf1ab40ac83970c8e18ec0d982db0dad1bde4d0830113551b5e17586d70c76190c2cb8691058e31242de90d8858f1a441628bfd180e22dc16346d78c76190c2cb8691151e2a342de8c49222e322a356c159072e191c31d81b305b6314c6198bf5058a180662e8b8d0d26190c31d869118a2165c5758a8d156a2aec184c2e905ca134c26686ab0b7616d479541598c8e18ec0d982db0612305c6068c0b17de0b145ed85bf0b722e24349863b0c8a056460a8493183611dc5438aaf09971ab417182e709950c260d983090c8e18ec16d8c711f9e05642db862105d6191431d849307d23ff436b911f0c0203b461f8c8119221c6c5e446d78d26))))) (q (q (q (ReplayFast.packedGroup 6 0x2eb21cbc0a9174d0e560548ba4871f02a45d1431f81522e7a187c0a917410c260548bb8860b1c540d342c780b23eb2161c07d01d605e40af42918aae00aa147c31304e20a6a146c0d1204108ae2fd8262824b12ec337868681e703541898294815b1e643a6408b8e9e1dba039c41b07b901c63f18706804300840398071025501ce01080a901e601cc0458fc50e42008403880811f2602a45d480d5173e01441898125173a03a40a0822b032a2edc1fa80ad0dca1f5437d812702520b0428f8304845702a47c98b9f00a202043498fb102ee069c38a87170faa1f1c37d86e7025202b423283e907ea14dc5db412581522e9c5d48b850d261a7c83580f7173609947be824520f629740ca8a450b7216fc2658bb681170084054808b01e701c45d8408b80423e4c323863b05b601cc04580718456049402b86a100e240bc05880f2845703dc8478f7c81170c14844839501022bdc7c9808b01522e945d480d5173e0b1418980ad13d61b9481c87d50df6412c113c0e90282049a039c073044e038401081251fb9089e039828300b600840548bb1044e2eec11588bd04870654543422b81523f145d385bd07ee09dc7c98b9f00a202041418bb30d6e02b437187e50e5a1da4848823f0452004c0d6839b17460ef48548b9a844f02041418fc500b61a4c3488621045615d430b81ff017e06c60128174825702a45d5412580861a84349909481e706447d8407380423e4c323863b05b601cc07080570d421a4c0388f990032010c849408b80a2014c5f94073a1123e4c0548691174a2ec45cf827b058a01cc5dd85bd174e0a0411e80251efa065445e40738102014c0548691050a18845d986b707d602b437287d50e3e01cc0fb81a9035e08f45d3407381522ee42bd8bae80430084039808b181e0c4c0548ba120ca303c7e28c0d0d3e302413182412102277a045c073182e00847e28397182a0c741f9828b181a09dc7e78621183230741b180550d22035c05686e50faa1d7c1a785750256185a039c08b00423f14054807317621804020805b209901ce010808b024a03cc0d8807305d6090c02d8226849f06d40f140739f8a1c8462e8fc50d5e316420080e300b61a4c31d864518a2093c020852d0a66065c039848e849f0fdc7e78c4b01aa015405686e50faa1d7c18e83130d5e316435086930d2206345e2817b139614b42ff846506a906c6045916301e7008404581251f8a1c847e7805b0d220a2c0d8840301c6185c2ba80f305d6089c121c6a10d261a7c34880430082402482883e5136a26e41c989ae844f038c03840f3989631f46288c5b01aa015418e80ad0dc21b943f187d50e7a1d7c87d834f042a0d5c0798c228363022c89d41259f8a02a43498691174e2ea4175831315962b1489d8baf07262afc5dc841b157a0d745d6408b848600841418fc500b6190c31d869f0116314c64a82eb1902163464981ff0aee06d4614856d18ea158457a408b8486022c010828300b61a4c321863b0c8a0a34070824f051e06c42c681ff003601d4543837f024906c617580a701c23f14843828300b61a4c3488f9f0b7a2bcc0d887e50f8a18242ba8226851f03847e2805b0c8618ec34e869f0c8a317406b80c918aa2f14200804118a2453c03a819706fe2fd462d858d0ad61a1c62b848f0aee11bc5188b7d0b4e2dfa127c0211f8a3f3c121828d01c2421c141805b049e0bac14786e30fca1cb488d81a9185d093e0708fc5210e0a0c7e28c5b18ba0fdc02d86430c7631442c68055063a15dc0ff80ad0036093a147c691132e02b402a887d0b7a322a146cfc5210e02a4349869117762e9c1fb85bd05d62bcc0d887e50f8a2ebc1fb80a90c1215dc5dc424380420a0c348808b0812185c2ba86211f8a3f3c349824318a6323438d8c81192609dc02a83ed06c602b437287d50ebe0a441a9424380420a0c348808b0812185c2ba86211f8a3f3c11580e10542090c184828d04ee08fc31082c301c20a0c34886170aea0a3c02d80d701920b1c815830f00820c740d6807521660d5c39a8765069d0a3611f828c861f30ac12f8bce86131024028805517fa065c8a7428d85d609dc161828d015a1b8c3f287090e5a42cc007819f02bd090e1618fc500b6090c62a42c781ae03245e742c387e60fac641428d84ee038402d80ad0dce1f1c3a590e305821ab484d424398b6314406b836300aa0c741a7875b0fc61dd420983bd0de508ae0548ba70d6e2ecc5d78bb904ee0fac02a831d06c6400a045c08b1922090c64886210e5d022e010808b13420384141805b0c8618ec2c682278d5a07fa0add0490459022e0108fc51f9e1884163822705060384150823f1f8a0a34045815b015a1b8437187e30fca1dd4384872d0456326462a84d105d64492115cfc50a76316464f8c8705d642cc1b1822b001e104c1c98164851b09dc18f422787e6443a0adc0e100b6035c0648f99179d022e02a87308043008460b808b15ee303c605815b07e630520adc08101aa014c05686e10fc61cf487d820f1839056602b80f2824b14b40cb848e81e7011403a40218042022c57b807d0c8e18ec34880f3017a049461f8c63192a014c18980d5048632440cb82db17fe41e41628a7f05d6180c62990f31fa5049607980bd0116008434881590a3a065c1138239024a08fc323863b05b60c1457b807d02b6) (ReplayFast.packedGroup 6 0x32267d38126990f0a0c63e4c838c6618dc23c4c81838607143274c7d836a07fa63bc3b1076e14446174c75843239ea638c27b200931be29c853d1a6d31b606e82590141095e140825718d706dc11a4c698b3e3c3474985811df5319e791867c98cb01642464c638a8a159a5cacb9506993186045801498bf13441cc4c5d81da057a62dd0b7010d1f1e01e87c6821f0dcc225810f00cd1bbe07480ed1a8d043e377810e87b70f6c2fa80a098af040c0ba4c5580a2456a628c15f21b604a2627c5530cea193a626c3fb0aee0d3a625cfe102593126281853f0f3a1e7c3bf87db08a6113c1ae86350cf5311e06e80a097eb14645fa4c458fe61ac2620c9b105ea2b0261fc5430ac930f62138497089d30ee2a18fa08ff71cd43fd4c358d661a22619c6590cfd30be21d84f0985b03dc0b64c2b97ce116a614c4351ef1309621a845a984717a43544c218bea1aa260ec7550f7d306e6038452983317c43184c138d661aa2607c0df014130263258570980f1cb434d4c058be2300e2b5863d0d0d3006287843508b92ee62ee8bb897ff1dfc3d385630c6e11325fec50906660f3226ec52709b92fee2f886a897f310d42304bf783ba0af25fac09b03212fce0ee856c97e319dc2494bef8cee0b5a5f6c43308bd1c8e36687230b892f9e324856a97cb10cc22e4be38fb22f4a5f0c54b0ba52f7e28883a909dd2f762a6856a913b1e7429f48299052068c44e44d98a4213625edc72d17af1f847b04bd58f02113a5e9c6591ec12f3e08c84609797153c2a6802a9793103429f4bc7886a13ba5e1c29d22e52eb627e8bac9783046c15e4bbfa12e19ea5ddc4bd1edd2ee6040807f175d2ede3ed87be976b42c45d9c79517631f6c7b04baf8a8a17125d6c42909b52eae029876320023e6c5d4d005001607c25d3c08107ee1d325d2c51109e92e8e80d875c97430c741b58b9f869e30c4034477180a211dc3b88f49025d2e7601b805101922e741138fcd0da92e760be8086973700d4068821906ea01a25ccc5510ba50c36138831320fe02b41864b97806a0d7c1a78b959862019a5c9cdb70b0236aa5c8c041013d2e3e294843b09dd2e360c980fd02d92e2e2fd83e4971315dc3044b87832604da5c2c2c5024d2dfe30d86a896fb0dfc03c4b2f806601a2148c55905212bde264852c95eb132429b455b8ab6193a578c5170d512bae03f82771f69056e03f827705d6056a56ac43308b52aee7d281ee956b0a9415b4aaf82f6069a54dc02f06de0f1c03389f3a16e02224d0c5ed0bb1265e00c8f3e91e3152c2b548bd89f61b0a45bc285054121f631286230d5121d687480868feb039415087f18182108a3f7c5150d511fb625b87eb88663de23f4c31906991f9e30680c28fcb119409c47e38bd217623e5c7cb02191f76157864e8d7704a47a386ba8fab1b2414647d381be061c1ec809e8f9f00f408647cd8372078a3e5cfcd0dd91f2623b812e8f8f112c08747c5808a3cfa3e1c57b0f830c641a747bb8bde098a3dcc41b0c611ede0dd85668f671acc34747b180863cfa3d5c69b0e6a14fa16cc2d902711ea63a2829a8f470bac11647a1828e1aaa16cc67705a90b4e169864105b11e667ff834e81e3016c07846dd80a61b723cbc05317311e3e064900e848f0204123478d84de4502360c0550d811e1603f90b28ef702045fd450184f614023b9c05520851dc61fa8ff28edf03ac864476980f642e23b3c3ed228d14c6054853086ef0de41bb4069809e01a2032c04f00c901ae027806a80cf013c033406d809e01b22b3c6530acd057e03e815e83df014c0f7422980fe08a20b0c07d02c1059603e816486a301541a8434f80aa0d3a043c07b010d0e6e040839a869b01541a6435580aa0d521a9c05506a5058e03e816283ef014c0fb41f180a607c20fac05303e904be028812e82530144094412d80a204b21ccc08107310e76040839c811301ec04444538caa114a228c65508a1113e32a844e845b01fc116439f81020e7a33ec6510cf91a063288680889b195422645698ca615a22b1c6530ac5159632985648ebf01647f2475b8fba1ec23acc7dd0f191d563ee87a88dc71fac37147518fd61dc239cc7eb0e711ae63ea86b88e9f1f543db46f18faa1bc23a6c7e321b91ad63f186b48e971f8c3e147498fc61d9a394c7510e511c163a887048e6b1e8c3d047318f461e5a397c7a30f1d1cb63d187848e471f343e047218f9a1eca38fc7cd0ee51c6e3e687aa8d7f1fd435f47178fea1eea384c74f0f951c1e3a7877a8df71d3c3ac46f38f321f22374c7990f711b9e3e387168d6f1f9435b46e58fca1d5234dc7f10d351b8e3f4869a8dc31f9c34d46cd8fde1a6a361c7ed0d3518e63e986388d7f1f3c31c40158d86005235dc6bf00291ae635d80148d6f1ae400a46b58d6a0052356c053165d1aae076812780a2049a301c5171ecd07f602d81fc8bab1a442ea420580b60812100c05b040107fe02d81fe8407016c10144f18d2613c22ecc6910bb113ce34984f289eb1a4c27a44ef8d2613ba09bc059026d04f602c813c827f016409f407980ae01e209dc059027504e602c81388baf1a442eb45d38d22174a03ac05700e913de34984f68c030e3401045bf8cda3dba2ddc0451e7516e602d8f148b6b02a45db457f81522ed2269c0a91765133e0548bb0899b02a45d744cb8152)) (q (ReplayFast.packedGroup 6 0x415668f835d1a711e3e03e878ea0332e9c3644f9d984e1c7277cc5430ac5165613d8f9c868b33442ca83449dd712bc252849d117222c43398e109dc70da477545958b2a016c2c880591dc60d7c7068e811dd218846258eb29dc7016c2c880591dea3a1c70986211d6a312e068820d04de051c7ce459586ae052c02c837d06ea0dac62584c51dc6382c241814720321652625c0bb016e3be429a8673101d0d161a28c4b06ea052c02c8e0b028e20b42cf882698970d5c0a5903b00b2384c02d8e870296013477d84c508ca033c0a38827105a1ff47df865b0fae1fcc358860518950d161ab814b00b60164026835f06d60da47068eeb1d02131423280cf028e209c3fe83451895414630e86a88b2b20b42d288228b23165431e8590989331241ba835f1d993126760836b1d89211e4288c49108d41360be81791af1412e34085450bba3f3a815cfcd024d3346815836f06f6334477250498866411e28a8460a08b17f4821c6590d6141061d485d2a07b046c4034c4b858a09ec625503b895e12c4416503189d614ca815ccd100ae34bc813c36d1a393bf62fd809b07cd34b6362835499a30d8c1b280571ecd32ce28b90f0972f0c741cc48678a1e1aa22dac0bb016e015c34985330b6920ee40d8ca502f632ca40dc17d02f232a240cc5f30bd20ec20a5c83b029620645cb84bb204e206c66881411a5a40ac77e8866a057015c68983631a313bf602b82b51dfa40966978f6786b2348a77ec05b00ae0d8c670820b19e534b602b8cc306c632ea5cbcb970296103402b8385204d2e7e0098005173d2e5e05b814b017614d45cb4cd180b2015c66983631995206e02c837b06ca051c709481990763344342814b10322e5c05d80b70a661a4c696840f1ebe206a668c8190d66334240cc14b081a015c1c288189d9717c42b54e85867a1b943654e018bca3d9a696c40f20612e5e02b8b971dfa0dec6964cd18296015c3448cd11d962e5e1b283631a8120ee812814b081a015c742883b20562e5c02d8e011d2140ae5cb8057107634f2812cb97029620ec02b8d3d06ca3be2787c42708993a161c48844972f14f40a547ef86322e5a0a5c14b19a21fbc407c0bb016e016429a880f0a65229e74284a10962229a742c819093a207a708c0590866123a668c0bb016e19bc29a414b8fde052c02c8e191c2233440a3805b1d22202c700c2111e15052e3f78e1102963802703c6e506753806668805900b638040a98e071015052e708846f0fde33440a5880b00b63a141088efc99a3016402b8d3d19a211bc6964e1180b21fbc246888d0346207a41dc0bb016e016429a85330cde203e21d848e8fdf203c41d8e110fdd38760fb8fab025d333666681411979384605d80b70a6614d42418c350d0a384470e8059028e40948134e1d80ae34e46948d1f06ba409a708c693017602bc2118eff1ebd1fbe407883b1c3a1fbc34280570b6a384469b8cc11dfe3b4e22c86a88fdf387402b85b5107602ec0578ed308463bfc35987ee9dff02ec05785f30845387641d84c10cde30d441d880f00ae16d405d80af003e005c3428e111a6e33042118f5d023d38460a380591c3a38441b590269983016402b8cc119a120ee40784bb10760b7477f4cc18282330277fc0b7017614d477f902b20763c3c433503b80b2015c1628cd09e1f3bfc02c81471c0f084470e48678346210a41dc6b3101e02dc05d84bb0a6a3bfc81e903910ce20ec0f6902a90cf02dc05d853500b2219c70388b49dff016c02c805719f6051c7004e979dfe3a5474285771d2d3bfe7878efd0af23bfa787c57b0b023c3a81cc66d1869203e81d903d2072203a81ec05b00b20b4a81dd03905ba203a81cc301102940c62f9881aa05f081c686502b8346218a807d00f1eb1409e40c81a310fd37160a3814d1b894096707836b1c2d408e28986a89bcb379465b82111bb54086721821119c5407e2fc81dd1ef540761048d38a033016c80bc5490b25403e3c4879a9077210c3448671060220ea806cf3f003607f2804c6cf0ec20d941a6800700cd401e2e785d10b19400e13786dc8d831b040f84fff8c9219340e34ffd8a2606427fcc31906b60d327fbc27d03e13f660208fd89feb18542a8858c9fe702d405986169fe31c440d344e989d205d27f7cf7703f91db61cd86090de61db27f4c4d102c93f96076812e9fc30c8c327462f84ea07da315c62b0d4618ba7eec18118593f6e28883a1171d3f6606d80749fab101c2e5832307613f4602c80c29f9f1f643d385629f7f196c33d4fb788663ed633b864e8acf178c2b34fb1808601da7d7c3311f5b15142b14567865e16942b144498c6e11242b34fa98d4e06340c5804701413e9e1d483e49f4b15242b54fa18552045415e4f9f89f6148426a4f998bf6026c1324f938bca0bcc0e6829304a93e466778e6f1f1b0d7c7384f898bfe16127c3c1ed1cf53e0e3c4847a9ef715b432582b69ecf07342b44e078246381a79dc64d057118e639686389e5f14641f14f2b8dc63c563ec86809b6f1a9c1324d718ce6123a651cd63058a35c25d8cbb10d8532862a28564993f1b0c3ed8bd2993b10a42274c9b884e126c2274c99805e01925d0c3f31741325632582bc992710ec27a46c78d8e113a648c17d02f235f25eacbd50d85301e603844c977f19445df4c8d850e06f40ff4c8ba1ce) (q (ReplayFast.packedGroup 6 0x2bc00f842307721f3c07987d50a2a1464288816f209a1ffc41b884f06ea0c9c0f386d9104236ba0f3c14d019e00c402c804d206a01947098fdf01d2089c0f386b8909f01646d48e0b104203a436c8fdf17091f561dc814d019e00c402b84cd10fa1f541ba821100ca1b2c80d88211b511f560a680311b5e3ad441090b7051903ce05d80af06ae3bfc21183d507b20534067803100ae133402686a910fa1874079827d0faa0dd41088edd203201923eac27d029a033c0268ef11d6a2e9c3ea47cf8152016c73f83751d0d03ce77383751e0102a602b80591996008c05480e9028204a437f87450df20d5c0798cd11a5103ce02b80bb015e108c3e780f3007a3472079c3b92036015c02c8ccb01d2016c679804d104232bc68e83d501e6349c680831b109d03ce0578017013a08fc02d805719e6214412c8ce11a0e081c13780f2904305f44104851815e005c12d809c8f9f3e8c02b80591996050407481770f9e3472427c07f035e1ada410c0c90111201633b82da86c30f0404443458c921182054c02308ca015c1ab88a71a5613140a580a90a7634a2054c46500ae229c69584c50296130402c8ccb021202ec05784230a2a050428f8bf91041008e1ab80bb015e015c1a28361015231242118eff004632ec02b8d2f00b633cc427861d1a6215e4402484f80ae133472d480580b62142011c3571dfe02ec057842300b6016402b83f90046201465c8cf11992348c23b857b1bd63414312862120ba164469288b50972213a6f5c57b041e09bc06a8bab06aa00340099002900b0d5c01183f9017602bc2118eff00b6016402b831906ba330c669847719fa201430e8e5a900b016c02b85911a4a013413e8581104e20141aa900103424012624c0a900ae34b46248d1c9a5b14c469183591a713126694836d1a5d22ce02d86730b2514c61b190668047147405d80b700b2015c011801f0c8a18ec349831f22ba3df424984770a6222ca460ccc906ba334a054c05b118234b41ba8e871bd60d5c7068d2d06ea23041b08c491bde02ec05784230152016470981471c1e1a1472dced320b9383e2638815033e40f26f5cd2d06de23047638deb056a396c10480591016383a72ec67309253836696837506de23041ab8eff1de937a676f837b1dc934b6460805b1cfe01647058ee50422202e0a3880a98df17c47d248c191820dac1af8059028e3832460c34506be0d941b58c4508ee0fe477487fd00b601347408ee31d6618842c888c11dd9311602c8e0c90970164423c6490c7a124a2dac64d0c82124a267c4cf1a260dcc76044cf86d20d6c68843798cba3d821b0c3450a3a31941ab8361114e015c65f8ded06be37a21b0c4cf0d421a9c1ab8361017602bc21186a5205d0d861a288470b6a0d846378c4506e60de476f436180ae212c1b4836106b6347a425c51d18ca016c02c8d2d06ca3a2c70a82b508ee3974104884a988b14ec77944cf868a133c6228ee09dc70344106826f0e9a3154364800300c9311628e8c65188a016c02c837d06d63af47498e1b08ee08344254ee1868a14746328357114e3b4602b8d159a5634fc1ae8d2086cf0d9c1b88d1c988b0d5c45345b58b6a31146f683791bd531161b483651be516d602b85b51975211e622884706d20d9476848479d920de476344cf80ae133c42388391e9a34ba423c0571a1a3d3468a83611a71133e267887c86fb211c770837d1dc9211e1b988469c230d7c1b58ee29a1b0da46864d2d80ae14ec69a4c6f8a3a015c6378d2a9a2b015c7a68d3e9a1b0d941b58f0699cb06bc36e4cbd84ea4042622c0571a26345c1b08d149183160441346019a5e0d6c69144cf8176015c011915d0c02133a45cc4fd193922c633d8c450fad211e1ba8efa907320e41bc837b1df520e6779837d1de916d665f836119790d1602b8cd1068a052c42385b5197a20e465f48698ec240047a39005001204a241cc357017602bc2118801898e412426245b5908e16d40a5834519a20d5c02d8057100234a46958eff098e116441c905110a3164441381a3113520e602b83571a56131c02b811b1072167c697484782960d1405d80b700b6016402b8495095e129424e8eeb116222e4460848d1c2214cc33b8c0110d2200467981ed10a120060a5903b10020d14668814b108e33944278d2d0b023432427c5fd00b615dc2c888c10b56213a672c3570296015c67284c708b2349482b9054a0cf0d7468f50578b6a3bfc8284d259a860d746924d2d80b6015c15a8cd89a1b09f41fd85fd02960d141ab805b00ae013469f8591098a209c4028d2308ca068418c8d2c908f0d1402b88471a31339602b82b519c921362a285dd0ac9211e02b834506ba3442400c34519a20d5c2da814b00b6015c82b8eff10021874310884d19fa34341038851095e34fc7698846909b07241ae9067041641c442885a5109a41d62a4856ca0cf016c02b8cf090030d5c82b8eff017602bc21188010c4a419a838c57b20e1419e2da86a9205f145482e4c698c9218f4247480180b616441ab814b00ae20048338c6910a223042d18cf9a05e33f2634c05b0b22015c2578c691a7e33e4838c20b109d419e02d814b00b2131416f90658cee346e15282da9003016c02b8cef1a36340c0d583fb0b02081c06a88012005417600f80171e62047a41cc839033e228a82bc05719a2) (ReplayFast.packedGroup 6 0xf72770c4050a6938367068ee121dd3b462818ed096df13ec5b750ef96d612745a44bb18ca22ec2874c5170be215ac32490f094e324142508a70a1c725cc2508b7aa1c312cc24f84af12853d3605a852e92a3141427d8950913b3d341f2451f8a3e22747894fed80a23fb253eca7d0bbe17845364a7d94fa179c5b450df8a462c8a86ec5272085436e2fb8fa4a1b3148c24f882689b7055c26d50d7a0160e125bbc52116ed434e35986130b2243461418628a19f19d42aa864e93af13ec28389d6a19b1454864c09707cd431e207853ea18b13ec2828b0ca183169450350bb89f6271285ccf230cf5327e3288c9ea16f19cc32750818bba4202859c4070c5542b6282850713a142a628784350096118284fc5f1209129be27d8a6ea13b3d4c3404c678bba319c7d64e818bba40ec2cc8e809f2f40ec7cb9092a13717943714f758a323dd27adcf5b0cf5425e3798762a0a31ac4828853ea12b178c1998c06a12717fc33086b0a12310a4603508d86662ffa792c1cd1e49422632c82f31761421e20d8c14a103178452f507b880e189a83cc5fd0c55318e0708c628dd31ba43b1500da01a1eb283bc5230d6141c628486cca0db0a8431550678a86196c836505da1ae18c282bc66f1edd301e32a8c0698a3169462850558836189a828c40d0bfa189a7e7c65b1f9d3f861908fe0a0931acc313503da0ea16443158b91215d29a62ee8a68a077151c2ff85c096c303941504a758eaa2f5a535ca750bca178c5354a7594ea179c5b04a698bc2177c53450318a06141c28289cea05f012404f50198bbe17745b150119e461a02806c72d08a540265ff8f14a0070ffc203862c9fef0ffc1d84fcf8b3219f27dfc5e3015d3ebe1998f0e9f4f19cc2c64f87837615927adc7d90f263c4a51ac5ab0b3e28d27abcf1708b51fee3fd853e9e9b0edc1ff83e69c2338444e34f33833e236a5bbc52316ed2f3e28a8bce9153005c454487f802e21fa6f5c65d1bd53c9e0128027047a03041db4eeb817a02fc775489d8f26227278ec41d01853c0621e802a975f17745d74eff86460eda77ec72d0f593bce20382891dd53bc6191856a9ddb07140db856c9dd708f401483b6976719642538bb31dbd3ad675a87f882df064c07e816e9dcf3c4c7ad8c0a9dcb1f6433e4ee38a923abe336858c9d573aac29d8eae9c1712a47054ee1893e12bc5a24edf88523e7a76ec43f0c9d20e6263848a86ef20e41bb4ed3887e04cc5f84ed1894e114a763c5470bfe171a760c41b07093ad63ed90849d671b8c3ec90849d0f15ec4134e81976e3efa73fc6591e49396e3ec867a9c23067449b47238ca61c8a707c4a5092e2bfa706c4a5094e125c5a54e0b894a125c4a14def893e256a391c5dd0a8a1c8a6f5c49f17611db61fb876c815f16640574de981a640226d7c5a11f0d36a606c829a98e3014c6384b8987f62e225ebc5dd17ad2ea62068ba898c70a0c806453186d614c21bece1106f931462ee8fae987b14447d343db81be0f6a60fc0ed18a1137621684dc89b313ec26c47b98be61ee254dc0cd15351e1613b8784851f0354147477b87e61dea3b9c2790ee51dbe0a6876e8ed300bc3b4482387d6208a3fec1950ff9305e0ca881e904300dc4104c158a323bf2606c5dd18c5302e2818c3c970f03f45c3459780fa020460b8c1500fe30347e28c0b2256307c321863b0b2d35fe3288f3297c317ac5f044e9832a13a23e9c0470fa534b61438f269a5713ec28288aa9a4f16043604d2588120a2406145978b02165c4144d1d836a07f2686c4b708b534062ce81cd0bca30fa670c283040533468b28001001a2e52664c1b5040132ee0638089216e01a265cc64b0b2532be2a585eb0ad9316e0a38594989303443604b9f86320d42360cb9f0d8118be0d7862e9883310417682f11381311617682f113852f5e1998c6297530d940794b918cea15242c6483990723d321bbc8391a720ddc69f48399a1a20e25c2ccb119a62e74661481b805e206a274c10509d123061bf8fd8916b036c5c848b1836e078a453c43509e121460ca8c2c909f155401548278cb222c2411c31b07760e6240ec1bd1ead206e0638c5b00c9201e08284ed02e91ff620290308e5f17b42ab83a70ba50a3614181fe828b178c2b140af8cb6150c7e7867c8153178c79240238b023fda00bc0170152008c1af836b1889008e00b80a900ae016446040178152005c1af836506d63ba4011801702861ff4054836b06be0514074810906ae02ec057805b009a1cbc21184652092131c0a58e8107f2033c1468c551d6609f43108eec802f008c0a081450152008c1ab872f002e131c0a5881d0a3a212a00bc109016e02bc02b801f002e10cc23085170a2a143c403816f013e206a40ec35700ae12e469688b3103a3bfc413856b10460cc42cd8d228e5f1cbc262483789fa10a4226472f8e5e052a416c6b11e3a3d8240fc4eb02dd0d0e06a8c54851b033c074828d041a09bc36490351f9a3f0c5f5834706862ea23ffc35f1dd11f560be81791afd05160548e1100463b44054814508de016440f848d0a3a052c257882c8f9f18fc32682da8e5f11dc40f437588ee04a2079cde906de0dd477a40b9817202bc15040a999a203cc0548ef506ea3b7a193c51107c5089e32e84790e5e2f5a0f3d01b010d03ce0548023029a00c41ab80bb016e)))) (q (q (ReplayFast.packedGroup 6 0x22de7f988b69a1717c42b64cbf816a0a824b9c1b704751e0e4be897312c6252c3c18958959f129c5674b07960e32fc0a38dc6999f03a40944b23894e247a583c141029a333a114c5bd0451286e01480250d2605d405f915d0041286619083ae8123024428b811b08c2118c4f1c433098920e641c91ba908b0bcc8d84839a35a4492407c10d1f461dda35fc0b11e990b9e77084f4812346f42f8809105ce125470685730876144c2f8856b0c7a122c40786be85cf470404891bd237217c42b985130106072417386bf9e6a04448d542e7908a21fa048d1bd237231bc2f891c121fa472428c80910ad6190c3258eff0d52189430e841705ce125470691c510710b9e2a081d904763f644f1887f1e6a04448d98533107212fc78682e722f62c1c1be8d3c85cf194432c8bd314322b5c3eb8b230d7e0b9c50d4ad79592167c55e4a1b9d4e1abc75249e383923f6404188451e6a382c0b38533107212fc7868ebb15a2286c4f1837d0526342a422c857002e21141498ad69dff18f432183dd1dfe3c74060906ca39343f402491c1237231bc60780a101ba471e7f9862a907318f43248838a38b31a40cb8532a387194479551c18be223c28dfc54b0be22f842ec81b7235146f62f88bdc9d472a8454a8a3d232e2a4c112840f1d4546ee1528fb485b30b641694ebb86263aea705c18b056a131c70551b98be207742b951b78a26110c0b591b7221213d28dbc513230213c41d8816b1e8946d60b484f0a33b18c48ce8628960b3cd48d18b04a367059c0c550f18cea28cc32750df8be2077483a4a91952243c2582c11105712b5e56b8bd315b12b5e86f87d90e7209542f08b0505fa2b5a540c30105fa2a0286fc2ef05e62af256ccb0705fa2b62568d0df05fa2b428cad19b08152a3e5479194a3630a4c1284acf895e2b3a53dcb2105fa2ba24f1ca7b0b56278a8d7c47f090606e28d6c6771db946ae0b5818a93c7167c4f14a7b94f6168c4f351a98bb2183c11a51a78ada192c2a6854f057a4696088802aa3470a9c154802a94670aac51951a1890e1204327519f88764602786cf0d0d5e3c2a8cec403084528ce156802a946310042114a1b8a4628cc50d859f1461466e180830713ed211600b8844a3330a2c0ff4b3d8d62198457ccaf905fa2cf2416c659105943c6566830715452dee2918b7a969314748c04b47968e2d248785195904e465c1839194a32f2a842ff8a9ea32b2b2c2ff8ac8951f42143eb82fd06021fcc547909315191e0e2ef8782a327046c15f5177a2f245da8c8cd191d62083473d518f8cee10fc156864e9ee710b42938f72a31b145c78b802b02261172887cb59221d462e28e8eb4900b14cc296819710093cbe15f82bd054a0b7a569c09b1e5d206e68b881b1b4d2b46569852715a1304617e8c10a313129c54244a5a1e62c1c2528b20a1e7129c879510fa2f6443a705c3131d592506705894099a30154668518795820c1c54b4a9186020bf45485185826a2fc28bdc521166503e607c80fb0c9d340e8bd8e690422340a5c5c5191715460e0ba8188a303144c2774bf38a9617bc5f9517fa28e304c28983aea21f2c545998b21221e2c1a0adc1af02b545f622184f0a2f7083c10c8cee9d6b3ad48215177a2ee2c828bcd179093245e42568932a2f32c5c2518930a2ef2cac24d893c87a70f4c3544857802e215a8bac221071a17122e0c5450b81455632c9154a2e719d42c74b238852109c591507d8cc641f4358517185be0ada8b7c3310b5238022e1c5470b8545b624f84b312cd37ae3288deaa2d719cc327884f8aa6213a039c5f300e5433e867802aa0fb41f423d5169a20a42c28aac5dd039a4552792c5450bba3c928b3c0d70921404680885649f073e0c3eb4f238bba3c8a8b2c5dd22a9458e2d38a0c976b127c5da4965893e12cc4b24f258b4e3c928b0c5f307cd457e21e8c4ea2b73bf441b51598e921b52363c6c70d01455e2d389ee994307346508680a2ab169c7914a6b8ca629aa791c67b19433c8c650514d85be0ae28a5cefd17ad30d616e8c3497cb12e45f251498cde12ec7b74f7f8d6619c47bf51478a3244fa8a1c4bb0d1929be2818a6ea28314842918964a1bf148486f513f8be6304a89ec5450b8529d62548a74a27307b42c250f98236064278ec4071fc20eda20ac4151e3929d63c090f894d729d43614a6994d229aa507ca5d039a283a89bc631226b16dc1c251339dfa15a25a2c109092a113a4adc28b1fdd25064ad8b4509422502896c0b50a692d262588b48976b19745da5127817e108a892c43d1e69448e204852ea243040409d500fa01e14fa844c651211141463ce87f720a1447e20283b2a23b10f4327511b87fe0eca88ccfa30eb9445e16e8f7092b71274258895aa227045c0f082bca2231a24347866f0981443e196840f094a1e567b188368f031e543c08836a0a3198c2919050a21b06d42c9510b8dc64542884c4050761441e2a48fa6a20b055c0c55103851607f2880c6b50ea60cf287fc5f120e943f62f88572a1f7068c4a64b598a062d623c1c42907261294196840f089a0f2c38f87829ea73d4c7b050f988523c7a5acc50509f62d625a0c505168143d61c98bb2a11714748494a2d8852422a50cca2d0b3e168450c4b47895243c2516cb470b5628b2879c4af15f943c64a584a512c543be20083a18742) (ReplayFast.packedGroup 6 0xbdc28386e29f5b0ccc7d6500b84b2402a84bd09706a530c66188dc2a483406c410523f8d92019291ec09304d148ee618806a9bd3034c6f452398966257a89cc67505b519a63349138a46f47c46708628811f023c13444e78642139c1db4851974a21442774bff97fe396a91ac02903f948ce15382b6a21f17e42b64e6da21e00aa59dca61167608945644cf99cda33e46744e6d9cda08341048e549cdb391c1098e6c9997013c02880551995482e14182cd040647cc33984811fdd0a569058213052948c621a91f490cf1a4c433522f8a42410a7abc5171ead41b6020906ca45b01246074b5f8aa22d7a915c5f70ae548a61ea8047181d489e07b80fb09e1489628b84609a1b10cc68652238c162e62910c3a5064938c603f807d1c61487e5648307153d349e1fd8d26a43b11bc6674e85806a0c6c1e08e852437031c0344eb181ae1baa727ce4f1cb23ac41038e7a9c9f393c10a820b1cd1393e727820f1c79486632a850b0dc535de0bc817d1aed37466e88d549bab356c0bd8dd49b9f05ec6e74dd182f637423cccd531a9635541fd81ab06320d6c3cc5217841a364a905c0332415485610c806ca42700cc03342cf840607fc1678f76807300bc01c8ce8825303b4094521181da0582907cc81046948360a39036a0c309b414c4295a0c20a52905c21300c9482618e83f3069d481e0178066928711bc4a14d65832a05b2663c197027932de6b28cc7196d35ce03f807d1ae52df60718b7ca40b17e42b5520391b2068c4e44f39832e3ce2900c1bd050e07f28ffcd1d008a02cc79f4e0b81fa382a5b8cb71094e2e028fecbab069e47ee00680130db9270e4e181a3033e234a4e1c933033a270a84bd0970c110ff61fe83f10a7d474e2f591d2a3f31a8c13151f78b32161a8fac3a9174947ce07a813aa3e30a2c10151ef87d6104a8a1c66f228547b652b91eb834623e2363c42709321b1a8f4c11b1ee1479e32d85ff0d61479632484f109ea0c8c88451e38d26144c60951e1880a0eba47dc4b3094e23ea8efc51507cd47762a8858e8c1b400c30685d2a3b70eb42774f5f85e21b8a795c6931ebd3126328850d05ea3caa5c1c26f18912da65c185e316d1476618e85770ed944ae06c8412a16b013c85a461ba256187c30d82890b9e101c779823d00523d7c1d851d79eee08027a6c03101d605e406781611e9a019a7fcc3f91ff1475614380c29b870fcc18e834c821f00c40874d6d81be0ffc1ea809f003a0eba6b2c14d028e370a653cd6d194e08446b251d38a961752453c50f114d3726068806899830164660814d028e37228e8c8a3029619bc8e7c5231119473628286e2a39703a4218847aa3930e342e940ef81de03a422751c58a8602a28dec42708f146ce2fe882c9d0f16047435037819e069c81b8066837706ec0a251b18c9e115415e519d8efe3c3a8c1c64b05b545f62068384a2f717d430f8268a27b320411e4da984e636a2667c141199d3ed62898fb496bf17a45af4b8b81362e2a2e0c5dd0b81449e2ee913c80e714540394ef38b9e3bca7d6c5dd1f593f5e2fb8570987b17b461e4fa38a263e8a0ebc5f903ad30962878c2490d301447eb43e180a221a21efc3e10d4e0f7a3ccc5810f32008a6f4c36f006a019a5cac1471bd20d947a38beb0022000c5ca509b8ca6426a27fc4ff0d8544960218074a23b1974251867aa0bb41743134d1586fa3452887ca33235942ce3088fa6a12318fc3208106a0db036c050503d89fa4242663c14d0282331a7a6cfc10d953bb62c5864e9dbb0bf44834b418a062d0274ec3ff08451e0e33a8592812302443c181dd1d3937ae2828dea83af153c0eb856c9d5b182c309823c96f714845bd4e9d8be2099c2b68eed0a96369a74ccea70a65394e33b911c9c97398469f82091d25369e1338269053a08f25a3c5230f552c160f08b048f031e0476f4acfa34a06423fac2a5189d1e0e3fa8783168e1e0c56784a49b43183c77f862c96071684581451f89f6147a3c1c7830feb1fd408d80910321361e21b846095c3179c2f08ae096bf182c2ea48a98bce1784589481b8ce63b723c1d1c1103622a43fa80910be21e0c1f283e707fe41b23c1d1c1103622a43fa80910be215ac2b9854d0a9e07843c18fb500551e0e42b910f03461e0a4f4c1e1195d215e281850516bd06c60d882349037024426389e92382215c4b981771b0e0ad47d88ed91d3a3ab46d38d17048a086440d81a313bd361e04887f50321215e2f8856d0c9615342a79113098e0af46c3811110ae00aa6c3cd870ad9366e20b90b29b0f153c11d8d871d3236841248e529b0f361c120824d1b35361e6c382451c953a8e18082fd14752f9e2818a5895af100429a4a8f8a06141458449e98fea02442f891c1197e02e489280210d5221f44f4861f207927a645b9115031a0f8c5f3802101723d3465f9127004e15340ba91810a3a14d48dd8a8f15ae0c0417e89e895af2b5c1838ea2a24f15cc79a8111032144962f8906d97ba0edc7da8f350ae53ed6088816b031d27a64f485a115193e8e0b5917c9e9b0a0411c4f0d88763ed265fc0c1197d3bfe14082850ba93b8614082349d7712945678b468feb31bc2f886a50a321fd48e08ea4959f0bf45674ea78162449a752d19d1c1b3fcc3144e0b832604e26e3c2a923051fd628c91c10fea1a942f88c6f0c4e)) (q (ReplayFast.packedGroup 6 0x3f9276ec0e51ab23a646aa80e1194a03946ac80c5016a02c45ca847708ca3a8e29a8d5c9d330fb46aa4e89828e04dc6a24ddb88ca11dc6ed4e598b6608f2723c05701c2030a720c17702d938fe138874c9c7701fc13b90049c4f3544710c2cd1a89383e1a78c4d0aea15ec6b08d4b0dae466206cc0d906b21de443a4e05a1aa356a6fec197027137c61ac8d529bcb15ec6af4ddb827e35120dfc1b5037e0af24f0cd4d1a92353c1308241042a27826d4c0d300d116b62d6834e99cb173c30b46e9859a35422d6c6e90b592e2602986eb0dba022c009839e903b01fc672415981c620741ab8158903b035413e83fb0b0247f43a5c20f1abd1d1e6468d4c8de709cc06c83ed00aa0d8c3798c4d062e003418e86eb0922355c384853b07722e246ae85b322111bce3a383131b52083c6a580d904e60a6411f83ed00aa1d8c80086f3200a2e2403f85b3103a35323a3c57706c609cc1f687410e7a1d1c800874b0e0e31341a98b8922560c5c18e85230b660ee46ab91091ab936de6af8d8b841616dc6a44d338d5e3572683c58106320fec1aa4cf58be63ea2676c2b71ee2012c08f4cdf920233762f3895299b7178c47c4cd9894e2c6a66bc2fd14a629245d98a4a99972c6c572c2fd15c932d66568a9d060e2b1a656c30119570bf454546aba43e0c043554ca79d4628f41838a449947328c17e83012311328e253918698ab150c8fb4c3582e606625cec0cf20592e1628991b4956f14641ee4aa5954a37c41e08d58954b0f1c1dd8d569503051c096498986323132478c46f02592366074886890eb0eec8f746df8dbe104a3c7c60b23b9195e62a83e109c300441a644df89be396473d82091a31137e26f82110416337226fce3d042e33ba167c2cf09be32b41078caa89bf084410c8d8a859f368c90b8cb08557340c8c8415f8bd21a44359851d01e6103432b86a910ea1a1c34484951bb61304232847f090a37940af86290bfa182c66d82cf055646bc26f8b7d186a0abc15a864f15fe152c2e68db703c600b427088d90f1e23c40be89950346231246ccaff13122362478cca7194603a40a08ccf02f21f2a270c19509c205c246cce0f196e042c14989a291873b74484478f95fe1e3c5c288c3041a3362461ccb51b251e3e3c78211043237f45ce8d8a8f1f1e3c1078cc5173a32aa3c7ccb71a0e32b40be88d889bf03cc34885e91bb60c2a1fbc5e70dc50aae35986910bd21aa4079840110ea1a1c0af862919b619941fb80b10a66137c1678269055519965be8afa87ef03cc51880f30d2217a435986a902be0b3c13483d105550b3e06f83d914610aae34885e901e61acc43a86871bb6057c3148cdb0c1617f432b84c1090a11fc24a840d0a3a0aac332415f9bca1a442f480f31bb61acc43a86870cae1aa4260848508fe1a2424a8401081a14742d9862101ca497c51883b907b214441e888f10a66488c2e985d7017a0654167864b05b6095c0af830b99da230a0afce0506160fdc0af8e3b0f1e15e41088aa5156e0cc466f478f9c8238fc1ae8a8082bf33a47108dfb02be36221fbcccb19ea389c13e82091a6632c466b8d2307ee00ec3c74e2799fa389c6c9815f1c0533d610b820b19e633d413f91d88617332c1808e470616085c1058e9919e50c2e7748cfd1c4e364c744803306160fdc3c74ee983da487a723ce3b1bf60b147234e3b9c76390474cc577243d38ee2bc921e9c0b38144c4c301131138167028e0f9212067c4634e05834626226f2c0f30cae21d461a8cf999f2461a6edc40123c6451c74c4cf98602068c48649898a0614fc3cd87f30d62198490f466593121fec33249898a06141c4c446658d62198433289f499db068c0ce89849187238c0cf88c299b71acc34386890cae1a44307860b059e11fc2604aff9bca2bfc661820d1bbd33666d18b9d1c0932d65ce8e0295ff376c1078cb495f733e457f8e3b15f633e457f8e3b19b52d0607191248caf03cc2f486b30cae100434384b924c614b4753819524612bfe67c8215042e082c6764afb841e3362549c5e704a52a362f48eff0c1e18a243ac66f0c7e10047a085351d4e06548fa40f38bd21acc43a868701e6195e4338f4081e71acc34885e90d5221d4343866f0ce2195c31e80f30c4e17f4318851d1e82144426f85d904ae32bc54649ad85ea0bb44d64a8da2a21dfc5a08a8115fa383c54648758bd21acc43a852d10ce1302546caff15f62c047d78afc90eb03cc3378c350db72a04549830715790aae8c185e90d22193c15591a88d570bf4546415f828e033c017817b10ea03b436c86d50db63f7c03886e70d5642ac0af40f381e649842988f671dd20d7c69c4f6786ca3d9a079d02724c203cc6975263897214d2930c5e90d66497c31850278bd21acc318902724bf038403c502781e634a68138d28a4bb10cc85b4dd5884e126422747d58faa375292dc5f320a9376e10882191bb5376612482451bb13cc62fd8f30a4b31904325858ca4af0dac0794e3b8422086410b8e3aa09b10b426b4d318af634c26e8d04d1ba1341e683857b19d932e63208cb8a4ab35242b08d52a4a740041a75251884a4892927c5f70ad549362fa8c12a49714541a28fd69acb177c28686e29363141c28189b0974b009c2208ba51aca13ba924c5071381491e27d8507136942ee28390baa48b099c06e809ea487) (q (ReplayFast.packedGroup 6 0x22c18e861700a601b45de85b3073e1324244864f0b9a056a244c4890a6d3a666838d3301fa351c03e82751cb2352c029802701fe040400f806d018616b4375808b07221c3407380251aba3a646ab84d11fd20bac6a6823d0b660e7c18e8d549d33351c3a187a3876e0ec428884f08e87014c2d985cf02b7056c6a645ad8b5a01b45de8d5507da35643a183f31aad1d0e20f8fd50c9e122429a43919a0e34cc07e8d471cb2352c029807d04ea15f474c8d0701fa351c03e82751cb2352c0298d330afa007c03683e901861e8c6ae87431ab22a1c0718d4f07223292699c01f00da031406b80c308063562683c01f00da358468380c501ae030c6ac84011a6543ae2d9823d1a99341e6b080fd1a8e39646a5805300fa09d42c59005200243ac2328d551a0e354a875cd330b1635546638e591a96160402980fd1a8e01f413a907f1f360b0431781f70f2e35340d5874b1a92095c6a74e598dd246ba552ce59073d1d1e5de8eed1ac20fec2ba807d21d6357a13ac26b004a2a9413a81fc8c2b356407280e31a9e32940a3836b242909d613f8d611aaa1d1c55280ab01ce01b45de82c1055a47642ba85890c2a3bb46af91ad0202110c6a285371aba1f243b887011aae1d942e784e71a9a0d8c13a8d58a3b32a9413591b5804a07fa8d7c02503f91d1e1358025047a1d1a8d4c1ff1ddb16247764aa584f6352a13acaa504ea352a774c06d02711d9e13e84770b023ba23a3c2771a9906f681a805101ae38ec6a686c91f72048400480110e9a09ec1388d4b1a9e06f465291a9191906f60de802d24011bbe02880d7028e000c37786c9206a3ee47e68127002235541f687671c7615d43a346ef81ae1bbc0334003800e000c01981271a921c046438765235315d43b38d54a3130fc413f90049b9308346e451519aa6355418c83ed00aa0d5c06b806d080a45446b0917d00ae03848a78c731a9635342c092531c754546202840d00da0a14831ce470709362e14290629917033c0a98066845309e41144c5b87c20d325cfc0e300f11ea67cd862e8ddf0dec6af41a98422357a036c06d1aa9029e1ac87e880db029c6ac806d1a8a065c855406d814e35641f6806d1a96014c06b81a908ee35740ca8d470dde09ec162807d200a21a48008147194a1ea43e1c3571abe1f0c6a941a9814e35641f680d700da352c13d8de51f51029e0368d4b014e32946af81a91a9e362c0d48d4f014e32945cf8d5f00da352c2db8d4904f606ac7f581f0973f1c943b28c8b1abe029c652806d1a960d5c1bf8d5b1aaa354c2bd8b9f08d611bc62d8d5c8353357c0538ca500da352c107826f01aa322c1ab837f1ab635546a9857b063247f40d483f90e4a35743b2819706a211bc6a24feb8af63552645c0a70f52329262dc1971a891ea60588078814f357c06780a700da352c1088d550af60dac13d91fc837f051c6a240a780da352c10880a7037e16b63d18d5c837f01b46a5819718b635120d4c0ab00da352c2bd83f903ea35740cb82c51a8904b66ab85cf047901b603686e9037d01b66a2806d016202f40d481ff025a15d46aa85ad0daf051c65245ad9abe351479f8079008a0d5c0a48d5324aa356c5be83191ab20fb42d641a98162006c79f8d45194a051c0d4406d80da351405880bd0dae329479f801b0dd207f236bc06d1a8a02f46a8872b059a3472036c7a90dae32940a3806c8f5302c405e81fd003606d479f872b19491b5e36b80b103f204846af802d1a9e08543e28d488daf02c405e86d703fd01b66af8ca5017a085c6a48d511a3a0b34036412d817a07fc6af8d5503fa0b042ba80b10f5232941b58c8b1aba0fe43748d4508ee139c7a4812c9917065c03647a99abe3cfc02290ff24aa23b2036c06d1a891e8e1fc8d548e57352410b8d5e8b170fec6aa44e788ee0d4a0dfc0bd037e07f20d4cd5f00db329406780bd00da085c6a48d1d058235548c48d5d032a1bbc6458d5280db1ea48a88d61194a033c05f80bd009e2ef403682c1215e352401991f103fa480403285750b1606a46a686c9206a3ddc6aa82771c761cac5d083f91aae357427381950b661e8c6a3406d994a033c6aa836b231201b46ae86c9032a3f343d08d468f5345446b08ca5019e02f46a782710626086414a82c10f523faa14acca504320c4c13880cf1a3a35240198295047e09046a681bd0b7208dc6aa85750b9e2e846ab5151994a033c8a88d47032a34ca7e5cfcb2323480403f8d4ca313033c1b5847707f233445ca827f04e235646b091838c42353a8a8c27f194a01f46aa857707f60dac35e9151042e06d46a4515181da01f405e80f0a2570b040fe4edd9e7e3292707c26d1dba353a478c27104fe23c2552c26d04f223c66a78d6101ca100c8a7436da4023532016c0e1050607fc79f86751a8a357c00e802d008a49544788d531abe35641b680d700a203846aa83ed0632383c3ae90010dca38ec19e8d4d07722a948039109215714ec6ae48f19aa615d46af82c116fa356c1b881491aaa11bc4788f49173d416e6d482171a92354416690ae87370fac18d839aa05b1abc6b05027858a1ab4392876508de2e7a751c28b1ac2030405e86af1d453ebe17581649f5301441628e1d200a40a481f800f03ed3876004800b1c393d9e232857506ae355402a905a9dff09ac1418d4b035e0b14774c1f71f56) (ReplayFast.packedGroup 6 0x20fc5f58ea3194a3d9c03b420582ba357401682871a9a0a2c6b0807f04ea0a0c6a780d50046351402886eb011603c406080e7004a01b441f85bc81e301846a38d55099213ac3bd8d56805b05746ae80611a8e041408180231a8a09d40738025177a08b4078802d1ac23bb40968205058240a2016c0f10a0235540118d4501ce00940168ca506ca46d42ba83530ec23d1c0fe82c1025d03c628080231a8a03c430a8d61005a1b5a30ac0611a8e04140818025177a46a2078c50102ba357411680611a8e041408180231a8a09d40738025177a03c4652802d1ac23bb40968205058221a2016cd55004600940fe8d5f005a1bcc6a740f180463514232815d1aba08b413a80e7004a03c40ae8d5d00c2351c03680811aae101429bc4eb0a5d14060ae8d5d045a01846a380231a8a09d4073801f004a01b46ac84010186038c65281470a02119429784eb1aae020407845019aaa09d4668839f86be354a116c01f00da031406b80c3080235620aec15d1a960094116839f01aa353c14185370aea07fa1cfcd5501ce008c6a2822d0f923f7c0ae8d4b08ee014413a90291c763534143812d205908b60ae8d4b0582008c28e80611a8e0414012820103fa3974751415d80463514162822d1a9e35540ae8d610b020e7c0118d4508ee09d407385371c3a40a21cfcd550046351407382811a9a0b1439987c882bb08b46a780231a8a355423b827501ce0a14699815d025b009403f8081025a3532116c0231a8a35540288275003203541168ca5073e358428086eb0eca16ee3e180768a03009403f80811a9a355c2e79128873f03540118d451aaa11dc13a83918b0205963a58164845b03540118d451aaa11dc13a820d035f37940b2cbab23f60d52030c061035e35841168d4b0046351403e8d5504ea039c00f806d050a34cc0b280c31c8e03946528d59028e0fb4162886882cb06bc6b080231a8a01f46aa805104ea0fa4203840908061bac6ab8d5d1ab21d9418e84771be20d32030c0231a8a08b46a582c51a9e018406a81af1ac208b46a580231a8a01f46aa805104ea007c012806d02ca432c2808615184e119423b8d4d1aba0e4411e80c30b66173c6ab831d073e132435f41659aaa008c6a2801f00da0fa41f680c31ab2038c6258ca480c303540d78d61045a352c0118d451aaa09d4073806d0512353416282eb00c218540b283f90992417c6ae41af845a352c0118d45035e353c06a85ba835f1c3c0608d55045a352c2c080231a8a039c03682811a9a06bc77f82eb058a1d9c23287731aba1c747e08af502c91c3e6aa822d1a9616040118d450e1e0b1429b470f804635141168d4b0b770b146aa83fb0046351413a807d00a21bac3b2907f1f3608b46a5858101ce21a43cb81f70e96004c0d58d4f069e35241ab80630b76329229bcd5500463514073801f00da031406b80c31ab210041ff8d5d0ee2355a116c0250a6e08b406a828d1a9d08b60ab85370e1e00943c28287050635346a7822d0c291e1629b91b48e1f3554011801f004a01b41f483fb07f235846ae828b040a030c1568107088610fc35f45378a6e357a30ac0231a8a01f402882eb061914de0ab8d550046351400f806d0f0a0a2c699853707d20fb40618d590c2a039407186c91a9e32947e687a1028e0b0414a45378046055c3c2828b1a6616246a2807d1aaa014413a80e7004e006400f802500da2ef42be8f470e1e1f247f28d5d08ca102429b844321e207f23c2d09124b2163432481068e8f008c6a2806d01ca453c1628d4a820304046a94743841a372400281ee8e673eac317470f804a44aa2ded029045b0b04100415b994a04065cd8d5e80c31c3c05687330e1640fc0d782c50f0a07bc14990e4804735540ad80231ac20a2c6a58061051235340d78275003202cc1428d4f01fa37940f840fd841a3b72030c15b004635841458d4b00a603f46a382891a9a0bac0d782851a9e0354060807d04ea039c013871d207e404c7e09005045a05941f985b30e85008e0ad81011a9e0a041418d4d1a9616f438e80230aea32f46db81a91949008e2de871d02b604046a782831a96014c07e8d470502353417581af00fa09d42c590cb1aaa16040118db7194a018449345bd81fa351c0ad81011a9e0a046a682eb0506352c0d780c104ea039c01390131f8208b40b285b30b7a1d0e26483b71aad04066aa87431a96035440e8ca5154a354407e8d4701fe040413a8025059a1d1c1004aa58432357a40ec15b0166265a3a1c74b0b16014c06a80fd1a8e01f413a90828e1b352c244c5ad1abd0e461f480250812101c6aa8d5d1aae134418e8aa482b739646a5805301fa351c03e827501ce00946838d3307221c340ad83e90812101c3758d551aba355c04584d11fd20c7417590eb073d056e1c8870d1a0e34cc07e8d471cb2352c03e810101fe09d4012806d177a056c2ba8d551abe16b43a18d4d047a12242d985cf1aba355c1fc84d117111d0e13a80e7004e06bc175881d197a05941f9871d0992355c80983b70b6608b22d6c06d041e08446a78e471949122611e85cd0c9e19cc29a415b803e01b406183910e1a341c69980fd1a8e39646a5810101fe039c01380250b5a3a640ad8d570e8608f47a18d4d09923eba0adcd071d32355469980fd1a8e01f413a8e591a96014c07f8101003e01b406185ad0dd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa3a097c07f01aa0364652804f0e9903f6145858b1ac103c602d806d01e235647f18d571aaa03c46ac805b1abe00b406c8ca500da030c2018d610aee09cc12340f180b601b40618d5f1aaa00b4379812f1ac100b66a7802d1abd01861b28da8805b0364652801f00da00b42ba815900c2352c0788c8702ca35240198d550aee0dac6b08069080e10243648d571aba3ee46e18d5108ee38846ed40619fd600b606c8ca5005a016c6a5821100b2351406c880b194900b606c8ca500da00b410882171a9635248a790af07d2033c6a98d5501fa1fba016c02d00c21644036914f07d235540fb8d5907fe23c46ab80d9194a02041b580cf0d7907de06c8ca506d6354c0ae80350eca1b4c6d4406181b232940308d4b01e2321c6a481651aaa0364652836b00660fa400f806d174201a46ab86c9080a3ee46ae835309ce389c6ed4061805a358406c8ca504fa01846aa83fb037f0dac360416581b20182016c06d050a00b4061415981b2329410882171a96321c6a4402d80da00b46ac80d9194a101c6ab8d55228a1d94369900101020fa41bd80d718e2352c0ac905b037e019a0acc0d9194a04b601a8d5281b3036409682951a9d04b606c81f70aea35540ac8d611abe015c00f806d025a356420180c31aa60a2c144835d0632352c6a68b7d041e32f46ad8725204e1d946a287e506a104b606c81591ac2015c036812d051608b206cc1f70aea35540ac8d611abe015c00f8bbd016603840718d4f1ab20fb41b182051a96059410a8d491aa2011468e81b5059200ac77683170642354c1a78d57200203620b2c0e31ab2090c0b28d44848707dc0718d5901c2353c06285751aaa357c138836307da01541218fb90e9a00341a7424386c60fb439e87750f6a0a6c14b84130b5e0c540d185e71bd60f841a942059aaa357c0718d5906c60fb40708d4f018a02d405981f70aea16b413791fc83ef35546af82051a9615ec0fb80b3016a031407080e30b5a353c6ac826f07da0d8c8fe41f7840a05646b0805700da04b41218d4e825b352c0ac8d611abe015c036820f03ee030c201812d1ab107de6af820f1aaa15ec0ac8d61051235340fb8cbc852b05646b0805700da090e01682851ab208b609780c2840b05646b0828b191a466463e8d4d0036352479f807f1aaa01546af80c501c2038c6a78d5904da090410a83ed1f1507de81f8741051d05666af81590aee35520accd5f03ee35645be8d5b045a352c0ac8d4904161e620acc1f71ab235541fd8d5f1aa60d7418c834f0ec63e6c102822d1a96038c02b806d02b2353c1218d4d1b6e32f2121c41918e508b61218829040a35541fd8d5f03ee35646a9835d06320d3c3b280e300aa01b46468d4d04f21bac06a822d1a9d090e6aa83fb1abe354c1ae8319069e400402a85fd00ae007c2c88243008a06d401585530b1a19d485792011a9e353406a8e3a848717f42c8820503ee3564071805700da43fc121841923a909d613990048487357c0fb8d5924aa0814071806d13c208b620c914e840b07dc5cf8d5883ef35546af86f31a9e497c6aa8d5f0de6353c1b180d71aa6057429d90011aba1de48a888751aad07d600f8ee882cb007c29d853d1c0a35720aec3ed06b21f02097c409215504b66aa8d4b04de035c1f48df11bca47f2078c06d01e2453a07ec1471c4d03c667080e51ab202b66a882c1059a1bbc6a24061819e3292016c0e51b15008e652802d0046460a016c06d005a0a14543402380b6008a016cca51a9e312c6a580f105820c4c652802d07d201b45de85350a66018423286770876351c5408f770dfe02b48728d4d047a173478682c91aa103c6652802d028e0a546af40618ffa355c1f98d54805b0a2c011cc4b1a95007e6aa80611a8e007c1fc83f31aba1ff46ab401f80c2351c0118d4504ea039c00f806d02ba357407880fd025e35840968409018600b46ac824301c6353c6528147068500b607e812f1ac204b40ae8d5d045a03c40168d4b1aaa008c6a2805104ea00645ca9005194a40042dd412f82ba357407e822d01e201846a38d550046351400c801f025e353c1218d59172a3d3c652412f9aaa00b46a5858102ba357407e822d01e209d40b240fd81e200b46a58d550046351413a812f03ea03f46b0412f818203c40168d4b1aaa008c6a280e701ae03546ac8d4f0e8e0a14140812f1ac2353437f85810f5107d6078802d1a96008c6a2827501ce0a246a682c518fd03f62c08fa881e300b46a5815d1aba3554036846501fa035c06a822d1ab2353c0608747050a0a042978d611a9a16043178f9d01e103f66aa80231a8a11940168d4b02ba357416280fd03ea358409684091bca09d40168d4b09121e5a0fac0fd005a352c0ae8d5d00c2351c6aa80231a8a014413a801f0b0207d48028797200240fc3a581f71a9e004c0d58243069e35246ac83650b6e32920fac15d1aba01846a3801f00da02046ab840509d61afc06140fd82ba35740308d4700da030407e80810a6e355a07ec2051a9e02cc0168d4b0046351402882750032401481f81f51ac20a246a680fd0d5907d66aa82750b021d2c0fa4205805a352c6aa80231a8a014413a8285050235846a6858100fe3e54317402d805a08140ae8d5d050e35341458d6100fe09d41418d4f01aa008c6a280510dd6022c07890051fbe0304073801900da) (ReplayFast.packedGroup 6 0x15f63368ee3202e41d41458d1c860b109c32e84a70a063d843ec87d70fc21dfc3c487351baa3c3c23d91cb0a7e00f40a0810d01ae1bc418241e583ca15f23b1c65517a91d2e7c1867a89af10a464e84d7021244123a3c50921191d0e339843309151cf63288eb28cd3150c33447338d2610d485487cc81e703cc82e472b8bba179453145478a8e3e22394c52b17091c962a8855504791c762f392428e1f0ea44288443023e011c61e470d8a463d6237fcdff028e33ba379c2eb1ccd1bbe16e8ab488af115c35446eb854a20e2374c3ed08251b76055864923e9170e2ff85c286a301541a846d7893e0de2362c1970a691b0624b80f08d7b0a443f146ad854a193a317c505218d187e1f68b948c2b187c5bf45cd829e1f1a2dec14d1e9916ee2428cc68b5f192c76545ad886a0ea442884608b0f199c64185868b17162c4ca82ed1325162e17982ef135514de17b82f114a514be32a8c1a82db05b40b9819509dd140600d8025023d139e08b8111109d12261f38511076e0f7a1dfc3bb077e1eaa087c0eb021d11361fa8c5e87d303ec78043e1854a1fd4867439f979648121c8c047013d0dee3538c0905790dbe3ee868886db304454c43698bda41021b1c029046a08ec144872e86ab129c5df43538ab202aa1a8c98907f61b121a1c5f519e9078e012801903c501de0228076862b0c8c1da42978a2a44fa14ac295052e0c5429d9020862b39141088ce6852f085c1058cfb0a7633da14ac2951cc614ec72f4295852a0a5c104853b1d290a5e29d8d40852b407474642878bd2488c8038b5e84fb1a4461142758c1e1f9a137d1a30579092664a856e828b0ccc0a242478bda182c20d925b04871a941f3424183b608b608b82bc840b0a9415b8bef03b604cc01541f78b4e07342f282930aca40443d7872902a6087a0fac5530b1907c674f82eb1c6907be56282f1138906fe17a82ed136906be25981ae837b129c91c40098012368c6c482411b3d06be25084a916d506a62918b7882cb05644b1849712d9056e0ca8ffa82b3129c6f74137929a129c4ac412f817a07fa096c45f0c923b2a080c49901e103f631f8cb281e3109c1998509089903662db8630815b04440c540ab87522682036c1db023a0af2032c50316dd018628b809707c9017e2fd8ad2805b192c31e82d48047035413a401f91860c04005c307123100260048e9b04923952004c24d048a3932003c6a5032100161ea8c0f003a3fda001c5ed1731000600182c1005a352c0038d4500020014707836c8007000400182711a9d000e00280e51ab200b46a58009000e351406c8ca5028e000405580c50006019436481bd2055002600280b501661c3400080d9194a01b413888f11a9e3564056800a800300046aa80071a8a03641f683fb07f235640118d608003001c6a28005018a03646528147000203c46a54001800e351406c8ca50002353c00490af1a923f2c005c0d9194a42bc3954001801203646528001042608340978d49036a352a000c005018a0364652804f000e35140009005207e3f7c3a687110d92002c6a582c50b2a1d0c096805f00c23552005c00901b2329400580331a9206d400280b303f9002e00480d9194a013c00280c50002007c0368e891f91000600480071a8a0014059807f0002002c6a680fd1a9206dc09781010d923f0c09b8d1d1a9504de16281ee825f001405980d9194a08340fe8d4a8203001406280d9194a007c0368e8900c903f600480071a8a0364652821301fa352c162883c81fb4644004c02d1a96354c07e800900020b040038d45000a031406c8ca50202353c0728d5906de051c6448066820303f403f8d4d000a031406c8ca502021b443a28d5f04320a5c11f8d2c820303640ad40fd8582001406280d9194a013c3a690050d921c447ef812d01fa04046a7412d800e351400280d9194a007c0368d5901ca353c3d083131a8e39045ce40fd81b202b4652402d800e351400280c501b2329401680f183521652016c0071a8a036436b4007800e00b46a5400781b232940d48005000e03946ac81f508ca35541f6827b01e1001e6aa8d4f005a352c13780d9194a08340fa846501fa1b247dc8fc3000e37940f8801306a1001e07e86c91a9e00b46a5826f03ea119406c8ca506d2356c6f28485000e357207ec0d9194a353c0168d4b041a07d42328005018a03f46ae84851ab60da4096806881fb09bc06c8ca5041a0fe4078c005018a06ba016c01f00da1ba409b400787f23ee400280c501b232940278355001a1d32002cd55003e01b400287e5000a016401683f3000e355a016c02d01e2352c13780d9194a083406a81ae800f03f46ac80d9194a01b47f1839f005a03c46a5826f01b2329410680d51a4e35846af82890af6353465e87251f861d943648351000e3722002c0fd1ab200b40788d4b04de0364652820d01aa35140028575025e35846af81bf07f2008a097c02d01e2352c6a280fd1ab209bc06a806d07f60e44232847715ae3572002cd45005a03c46a5826f01b2329410680d5009e04bc6b0858107f60e4441486dd0f2e1d340028123247d04be6a280fd1ab200b40788d4b01b232941068d5f0af60dac4148b830f1a008e0118d5c81fb00b40788d4b04de0364652820d01aa0d941f68de50d8103c6078802d01b23294552826b050e353407e812f0e7a)) (q (ReplayFast.packedGroup 6 0x2f0e00b91a6959f005c5674b05802e2c12375c0170dd52efe00b918c9753005c8d14a33802e28ca20ac01708292e7600b8f569703005c6394b53802e2f0a5a8c0171e69030e00b80c28057005c0154b4b802e3c5a5a2c0171e3126f617682f11379251e0d18946943f301c31a8bb092971d1c72d48b3895a224226dc38d1079063e04d8b8b031e0e3426d468b8d162d1488b48a38bf6026c133489f8cbe315244dc7651b85225e2d38599143d22463a38f14911b005c08291db005522263278291802e0a42078c1451dfa03c2441c33315f921fe4a58b4a90d717b47954863893e3d4a425c017022e4692421c1f922e520ce07a8138902b0c6419d4763884e1d8a086c10d0579204608d8bc10c9a4892401c11b1782193422e44d78a06148426b47758bee0f72241c6590a1a3152167c59d1df106ee28d86a88343143c5fc405782fa0b3a00bc057002e0bf4408414b87da0d32086c64d08c102ee08d8c828173026c2fd8268816f043488c815c80b7178c3ba40598bc6150c0dd40578346005a026c11b1e76489200bc0b70392210c02c889b00b621fc2c8860b113e013432c801700ae0aac05c862121be0e2444b849522c902de00b805b00ae137c421405980b2005c02d82d310c601346d78842809b228c359801723a21a2200bc83310fe01640a588a3016e223400b851d0a42224421d8b52802f21fc0a588a30cb220cc45980b7111a2d4424a8f610fc21cd43ec877f096e22242818815002e200c02d8059009a20b47a9827f07fa068424880bb090621ac1838d1b10c502ee44488151096330408482b508a6342c1998896816f05dc05d80b708ca148c29a83051112046c5c084fb0a0a22444418435208d2e0636b87e10e6a127c291882d04fe05dc401804d17020ff406b874d19823fc20a5d149239e052a459c87f0836220c282840d0cb22e0444484a71ec23d4c3ec851d0a46223442588b31d96226c44b85990e8d2e0632c887f17023d4c28e8523111a12dc6324b81896620525a9cbf105bd2d4602b8b9c906720cc0ce88149473141c5df4a3785de0bc44cf4a21944228dc5c085a916a528de2d1859d16a128865108a370b3628e23ffcba91a721ffc77a495b8c961904323864d0b26256c92c4a018b4a16ac5004ba997524092643c417226130ae25e86870d461a946154c838a2e118a63fc63d0c7e12f47a841b58a9e06d42b64c5b82f605e40004657808a01da006c657001a316a638c07b010235ea62fc07d1fd92e2678b8460835f394c7364165835e05921e9c3d107a51fd6225803d067d0b26349864f020b110c220802a808b04148ff82d118be011479f80b318fa16dc0da8057057203d4638802b209e457a082d1ff1efe47fc64482c9008a3cfc0598c7d01c616dc0da8057209e320c0228f3f01c6015c2db91ff016631f464482c9171206d4827838118fe041464a432186421fd25c4d1ff19120b240228f3f016631f407185b7036a015c643904f1dda0e0478b8b89192b00ac8af84c29713011479f80e3016631f46438381036a015c2db904f23fe32241648eed1e2e0ad45c4918f09852e263248b88991347fc0228f3f016631f407185b7036a015c643904f07020a947768f1705720fa42614c87808a3cfc07185b70c55320e78b8c7f9dda18aa63ac3131fa5079e0f3875c98e303d4847813898bf0b348ff45d58bde156411885d498ab194484c4c4b9c9236141228e5093b327644c88599131927662ce85a713b130be6ec80009847308c0c44c1b86be306a611cffd103909b603f826d2009252e23290e10942252a60dc7e9006a48ea604c07f00f6365a5d0c5f917412ffe2848333201a05125a5d0e112da12c45a54b63832a10147be802722b929de320864b0b1d29b65368b630bce29da536c5e50bc629b20e3c2310ab2071a0b7c17302de04142494bef832a05c25f6ca9d0bc62a525eac4a71171159e2d285e30acd2f1e32d85a10cf92e865d0856a977b08bc2eb4bab8266041a5d2cba50b4e16ac5804ba5a18228425d0cbcb03be15ca5cec38910fd2e6e50c848e8def1bdc5cbc2fd060e268a5cac0c719312e26083884e970b141c4d74b8396fe0bf44d84b7f8a0649225bccf3f070d2dbe58e85ff163d2dae0d18b34967b1744327427784f609dc73348cd919a2bd60d189bc95a712145c68c2e954b1904323864d227905b60b684f4950f10b429384788e8f178c3a345478cc2151a0acc4b302b12a06331907694d70e945d24a358cb63152068c0d1242918362f4860c8fbb00943ee4a2d841a31d24f0c3f3172d0e6e1dd839a814f0fb405349938bf63caa0fac67303e9262612d8f6a92cb031c9034963805e486a478c46b1ff1230e25b8bec8f5317cc3d448698a1e2f1a41fc37f168120f62f49222907301ec6b9481d83263e3a40cd0431679202e2fa8da6900b20648bf47e7881220123f2c5e314d51f8e336858e861b035418647dd803246da3e4c96521c51f0e3498f0c8f8317a46d047b58a2243ba3d7c4fd14591ea635990548f43169451a415b89d6056a3ccc04b1ed9032e0658fe7010d1e5e1ae89888f1b0464089884e8f0b429c2b4477b8ef606740d189ca8ef73ccc49d47758a0a0ccc2538bfe8acf19443618bbf0eaa18cc2b343bf8d3640f439883bf09a91dce29f84d5081a0e3455b47718bea2bc23b3c5171a19) (q (ReplayFast.packedGroup 6 0x182c313406f854a0234500867500de04c408e8115109e06642968381086612dc79c8d7087030a9408e8115109e19d40cc852d096e0e02098c06f054a0234500867509c606642968433096e04c2271c06f011a2804324847f88be118425b850f0a59099e0368c9c8263193c350845c80df0a940468a010cea01bc1338131033211fc22a84590c9e1a4434f90a50042138c1d9451b8be61454271447f8262280403786791e5e01143c14457833e0a860ce892e840b0bd44d94131811a15542a98ce71402099c25b806f0cf204c42c4862b226a3cba098c551054a19d433c8d5b05b604c4102862a84cf01bc1c08a0083331a4c21a864e80df02345008199096e01bc102c5fd105a099a0ccca0100de186430e860b0832106c152808d0cea30941d9802108fe193c22b808d08fe353c0468675054a280420c841b00de182c61283b30042184c102847f0c9e10dc21c82a102e60ae40cc82cd0f0511fe32485550aa6339c22f406f94021064206808d0cea16440fc806f0cb21634324855308fe339c23084f91386148c43144e3870a06cc1f343e987d20e2a23fc6490f1a4892222cb4b17e10fa6021845e85432efc64142058832108406141f5a33a1fda0ddc6a507b902365008675011a10643088ff50c56496405a8cbf08321112046c08d0a3a19d433c81bb02ca07d432591b30b1907d633c81bb098628041c086790376130c0b2820503f207ec046851d140219d420d8421018614b40ca851b236616341f48551109e07d415043e99abe354c2c641bb854a2804102808d0cea06ec1f4858d0c161f0c29980b109c619d42c68d9708fe0e021f4ca01037608142c4862b0aa207ec1f480b109c74454222c2d11e7e0e121f4c58920c618aa0ddca01040a07e40fd808d0cea106c21080c3026a14ac0ca82870766008422281af0b1a187430c81bb07d236a40248188888b280420d808d081a1474634849516b219647a94205811a081415286750d8a0b6a102ca010b2232e430987e70186108489c8485070102365008679011a130c102841907010b4600d81f4840b19e40468a01098608141c042679aaa0bf457685a713f904c62aa82a504ce445409881f5109d099e09c8b5301ea078c79742058cea0a1c1528a01084219e404684c302ca19d410282d103f22f8c310851b088a138c5bc82670055138e32782b920b215fa222ca010cf20234261841b08420b4410281fb01862f8c28d86190c3a0a9433a82cd088a1a4c32781990d26138c354444587660084327844516f300745bc4be38cea1632168c783040b0a9450084210cf2023426185550aa6081428d82b9109633b2102c08d1402106c21085531fee155432482a50cf2130c10281fb0b120b34061851b109e07d41508d5f09de0b4228dc01916f10b461508d5f033219e416881731aae41a2168c5530aaa212c0b381911e5e01244274205811a280420d85531fee0a942c8861d0c3244e42a985550c86192433c84c31c1613dc354851b1096308c0d9838683eb076c15e8047101502365008675011a106485986111ab618ac2aa85531ae6081465f408d9402362c33a82d100de16240fc81fb0c1607d432281af0f863c7461a8da31b0a120421e8425092a3ab476980451b5205cc0cc80c3011a19446cf8be29b530fa415e4da387be36860d983849b3f1dfc5ac8a690dc60af4084884b089e3102022c045070930d66c581fb14021084061867505a201bc2c48d850c1607d424087c31da630d46c581fb140219d4168806f0b121f0c20d8b5903f2361430581f50c8a06bc24a85fd0cf20fa479781db14d22f4c64f87d706221fcc6cf85a713ee2f661778bd89b3f48bc59641f585a21f0c7699185092646ec06182cd0d3e00842108ced1eea0eca037c1f903f63b4c0fa8fa70056192403742d18c9a0b442494d97a2763bb26c2c48d026a36140614d8b94023b4c2c887830c261924427806fa30a030c210806f0709081616682049b0b10841c04d55941a169c5924ce7823a35525d2c19509e9149e4d98527136928065d282fd1402339a6bdc2f50b15099e7908cec811b17d404681db04cd35ce32484929ac3196427d85211ea5357e35386a50c5135763cc84608fcf14ac3f34d5b8c2216426acc1a312cd355e07b8172860b148c1824d55822a00aa6a9c55123c9354608b84e710860b225dfc119177d0fa6152811709ce0fa46a7c1f90f053536089801696b714142818b5a9a97213c1644d49820a0f82416c523093e20b21f4c3e9216d351e21e8c649a8b03dc08f4d338f5e05e445c4d2785ee426a692c6911841346e177909a8ba70eb42e94d0b813614640c64d078d263d72644cc8908b933ee9008590831f14640c74cf5990208ea673c1a3123533460e690669983141c62a4b4f8b422d3a65ec225224d2af62198c64937b11840868439086e076c0ea802a935b26b44de8abc994b006c11a49e388c2278c6414c9d83aa2d2a64cce0b031532565c3818a9913046c326914c9713140415e4017802e2e22643c0171a4931ce00b8c868593005c1644105802e04120d7c017035d1e6600b87989743005c5d0478d802e1e3235ec0170d7909be00b826e873f005c1cf4205802e08121f4c01707d1213e00b884e98cb005c8b544e7802e139a1f0c01707c109d600b827497f3005c7f14bf1802e43c25e5c0171795) (ReplayFast.packedGroup 6 0x2cea622c2ed05e6291a5e1ca5705de2afa2fccb4106be34622b6c5f90ada192c5e14c2d83922d925eecdf7029a34fa5e1d11317852ec62f0924296af2d5c7eb4a5195c229425abc211249528865ab89a2873f3e841cf910f0c9601b24bac64d12e92246253889087030e045104a878cc62a1a30fc0cf0c3d210e2aa884294d714445354b7f8a9a493a3b9c07d18e11c3e27d877286ab144438741518a060d52087c151021d16b628885ac96f3035471f48518a222142402d15d10091f9628487e4960b2c146554b65914645d45c54b598ef617744e3c9c7033e38424e3c9c70346235a5abc1a3118d29167628ecd06b23b52102cc45040a29125a7c2f305da23d2583cb0714b20bbc5604b0785e60bb45244aa983462492527ca4f05ea0bb44644a6391960bdc47b4a6193460bdc51e4a4f91960bc448c4a45988a2b0a521ca4314c60bbc5654a4385e60bb45284999933226fc17b8a5693330bcc17a8998943b287455f82f1137d289e5138acb05e2272a513c2f505da26e250ec2f505da26ba44ec01d013222722c4c199076202fc61685889427059476c4a01996a179465349e58346461a4ecc4c51db126ce0e48f22934f1a4c21d8c64931f0ad4230497f8a062aaa4bac2a719ce411a4b3c4fb15c5253606c873c808b152488d83b3008a101c2c844418aa6110491049498a061414511480396b2440c88344a3929a128c5ab47dd84be311a3a1c4b70e851e8625384b31219036606c806f0cf229e45bc47298b32259a362c97505e60bb452745af8fba27622cfc503163503665bc80d90be201bc33c85af22262f0c5a78027143906a629081a8851b280453089c6825b17cc20d851516fd03664018ab901b2125409687a082cf1ca42cc85a7142504b62f88ecb17ba291409640d990062ae432c859f0d8a17c4765864921fa0a340b384f90b1603620b3c16708c11b1655c86c50e5228040378301134e290a454c8a9130a0bcc4bf428d88360a3206ccc9f129216844c380d9144e179c4f24987930e177c4c7480380de328c2c58ab9160e26cc1469031157201bc64f8489060246542d0880315510a3614689d3245526ce55c859f083626ca583c58b00de19645838bb093a701244e948638966218a4a4c949100603645b24c89823632226a9c6791a7b0b7c0264d2982360682005c00b121133b62828503154d32e617788f699570adc15f8117175132764258ba90571320e1828ac29477320c17982ed1475320e53f82ef14792ec65d88a43177d31a6486850b118d2dfe86b83e6960f2dfc1808503160d30d62828507130d2ae66378b7894870c0464f8a41957229042ee8a42957317842f28ab898470c1c5604be3860e2afa5dfc72b21022cda5c4c22513bd2de603791950b4e32d25b5c2a717112d168868b4496bb130c1c54b598ce6405a4d3c06f0a0e269a583c06f22ae2aaa53cc2df203d059e08a81669007179c2ef8a7881b319447b080d90fb116ae28b811b1b0e200c22e843916a1167e2d5859e8a63495c2988d289607037c81745ab8b5601bc8ca4adf99562a72530c2f714bd29362828ade943b0b7c58245f78bee3caa454c2f705ea277a3eec2ed05e6293238ec5a50db5167e03786da8b2b03d46fe41bd991a06f22b7c0f9023d122645491ed0bbe298a146c5f11d96153424442839696116a108c54d148900b631e864b05ae03d409c80bd005906f60ff828304c50116022856e82cf2f742b586490c8618f46ae40d98dc635942f091ec80df01bc2f88a1d0b3e0364765854f0c922f74673846121fa077427c845f092a4894581871c81b301bc8e08a1d00de167c33c81bd160617c45ac81e103ba07645a7802702ce130c530884b01b2382c1c381b3031103662f88b4f004e1f7414680d903660e2206cc00701b20842146c5f1169e009c3ee8421245a3cfc108c52d000e2c1c30991411d2236ec69e8e19019208442ca416780de17c42cf8b5903c207645a78027143a2c0c2d78677087e04cc16b82b5020e29843ee8167051a10642998ed294c301bc50e859f16b207740de8b03136726cc38ec58b0ca20c2c5e98c9f0b421f644a4899d16221c745304b59a1fa01ba5a7cbcb0ad526ce4d985030a0a1684511428d969e0a343154b4fa3320b6a309c1ff233243420dec1bd0b42129c25988e8851b0a3416d402d8a9e07fc016458f8cea184c0fd858e96073b2c2a691c1083648ac2f881dd091206cc760448987be122465f8d9a93a7027480a91c6933b067c9014949933a179c4e948cd856a43f22cfc06f143a19e4048859f160625240cd88cc960716ac18549499606281a477cafb0615167e2cf85a10b5625222cfc8e50b3e23ba576cb510a9a1baa564c48920f60f7a522c54f19cd1ed63da8534943b31bc0374a0185e60bd44cd49d994be0bbc56349b38a0614145ae497594c20bbc564495d8966127c4b448978a66417c200862690c7129c4ae46198bc64732037c06f0fce186443185a116d5218e0d18a108fcf16642d388ef0346284a3d0c7a10b32169c25988ee8f4312cc30c4729966a1684508458b8b1635ec17882f714891b1633c85990b4e27640cf8a128c3323b42d089748b1b10cc2494589914e10140cc44f588761ca2271c1bd0b42166425988ec87031e8444b87a1169e28720ccc4350a1e05b407b84f4826302c4896408d8bd2)))) (q (q (ReplayFast.packedGroup 6 0x392c10390731d7932866fd814719d13276072842299132f2c7654c71a3820362634c11d157926ee4dd89cd05e22b32427c84f2361291615e8519168a025c0c845f99d9a3b142fc8a4498a3006c04e47b78ca61eda5c4cb890055311e6e28ccc93770bd417689ba988b30bc6eb4c2d808e047a611c4c3070d284e2618a12971304145c4436385220d8c01545d38522174c01541998332339a319c63314c516162a18584980f140c5604bc38a0e23125abc60b0aa23e9a5aac1a31699166e2cd837c969b24f40ce89cc968717cc20d91de947f2d545a183931699237628490948e372d5c46e437d86fa28fc66146cd8e361b3225ac3310d562a4400f8cb514023be432c84b521712b5624a8ad509390a0e08e8282974326bc0cd891c95072a0c55fc30706022afa541ca8305fa2a52529c191014202c40ba471b85de0bcc56646cd94a60bb4532452f8d26408a224c6cd0a5e301c38d84489343155c1b1c36313412e3e6228bc286db0db41838c1115852e261d6832484c7491413147a38bca337227bc4f109ee1a9c4d8907b0f452d5e0cf893c968b2ea41b18b4494c7194c7c3494b9296298a5a4c521126926764ce893883330eb40cc4b458c9626845d44b3b895a128a4d0c3a713410b9e17384f0960b0eac5c74adb8c8e2b2e03b8fb105792a9613082690bde44f2545ceb91d1a081c72f4a37995607540ed8c9c87cf1a84349869f0d220f9c0104537946e14dc4dd4a6b8a422512530c433196518065fb81dd0c96443a1bec14d028e372a1b3cd1506fa0d9c3004a478d22154440d405780ae2bfa41dc6a51d490d7e6e8883b06be29066bb8dcf0001206e40d8d4700550dee348855124b904361bd810c805b15240164a3f8282334a51cc60b19f62d7a510c2f70e7921fe2868d26893b127443f49179752245a24ed0e1093923ce28a83e4899f133c47949ef93de15e42bd8ece93df39c42bb8e7c93b7276c679857719fd279669f81471c350f461e88e9c93b715e469849b187a23fda1f3c3e707651ffe013801d023d14c629887fe8c030df430044b18c9218fc5a2449d896212744b649619f6201dc15f491799ce0ae2479c8f31d85242e15b82b900963cf2479cd1706be3b2246fcc4f109e2fc234ac6952076424c1c68b48918f12cc4794883950a2a2c4488a828ac71e9c3bf85630c6e11420c7c8b90212063a405cfd919dd1fae2a28c2d10991e861978882811f2d4c04780c28907177c523405b8a0a2b6a005c00b00b6237c24184a712c1120e005805b092a19e4405877a8017016c00587a10016237c484805b092a03644d887eb1216177c48b88c705ea120a4d8c00b11be016c24f890e80170c0446f800a92eb17842ef88f891fb127c47e494b85ea0bcc4624917892a19e440548f3894e24c2469c49f11a50e7e0ee839e91bf12cc02d480b8a2e322202dc05b10162a8444fc1a3122d202e02d880b12760be4494480b8346016c04fc3071595016e06c865100b6202c48488df0d021f6439c809f11e60bcc2f082931362470c489889f118e31a46b2817f121609540e48b56913f016c40588df1212027c33c82df113d027e06c805b1016242433c82df013e231c17a894b203e244a4a5c8c70bba346204fc05b101619e416f80d913b62794489809f12ea470c2ef894b1215279634087d90f7a17742a290110392464c5b2890d0e8e242a4edc05b1016242417689069017202c4ed819b0ded202e06c805b1016276c4d18a61147a178468c49db9016016c33c82df01b227944ed889f93de178452085df113e28fa4f7c0d913de013451d91c3113e33b24f7c0d9009a329c17989b112fe470a4edc9db05e617848e1804d0a0627ba4f2c80b00b619e416f89eb147a03644d88a9d160a00a411d8a7f044a3a7a4d8c5e11941202e4d8880b00b6066c51049b180b6202c0ce89a292eb33b44a5d0870121202e0d1805b0cf20b7c06c880b203e2a72405c5450bba19e416f868120221f640e487bd1e5e464c0848a9717fe31c2401c54924b9077e7ec8fb10321016e18080d90cf20b7c02d81df203e197c37b819d14c623dc2f08a3883bf19e416f805b009a29e40ef897303b2036476c8e9f0986200c6648e7b0602202a44fcb7f1609202e59d81ed171227da0efc5f10cf20b7c7bd409f8a2e43f45d081d703be353202dccb501b2177402d809f1016162c44f894b05f226c24a5c5dd1016036402d809f0cf2197c79181c90b16227c17c9247129629ac4ba9170929714144fc81cd148d202e04f805b0bba197c06c867b0fb21e9c426858b1a3226540e68984813f016c2ee865f0cf20b7c06c809f1e46072479782b705f20a9c154894b10160e44023802b14d6491c44f89b38346293a04fc05b0bba197c33c82df01b219ec3ec87a7109a072479782b7054e0aa440580470056252c04f8a6b21763154527819d0ded252e2fa80b3053e2a94131405b8602197c33c82df01b219ec02d87d90f4e1dfc3de884d0392464c79781091366328c0e68a591296295a4d9c0d9109a07248c983b9184632ac62888b90db6283c2208c4680b7036433c82df0cbe26cc2a285dd0cf61f643d387bd109a07245b289e5125e016c49849e58cbe27944a58be2936726cc8c94d198a0e470a651ca0b12962822638cb65152931960d18902988f2f8c2f9841b156e0e342e08baf0bfe) (ReplayFast.packedGroup 6 0x116422a887d23ae23ba520cfe11fed240e29886da91ff0d9c36d48f991fe23e41c98902946728cc16f84c1137928ce36d8fb109820d9a4dec6b3057a190434349b18a2e26f2479cfb1036601e451982bd0162144c6e348cd9fc20eba3eac7d50ded118e22f84630c7e0abe3528686849306cc67d807880af015c37b41d183a243a42608a4083a3233430082df14821a148e0824903c20abc2f88c131d9619242a68bcb14c607444d884c111e60684753813d02e2041a3f8c0b30fe1298e84f88b718310d7e1af86f694830b7c3598c0489571bdc00f86ab19f20db41a3810b095637b2519c1b30321281e50388e4945f32dc1be8aff0432083c0a08cc4940f068c5034a27833a2bd2173c63f05cd287673883f91cf11bae32b82d485af3dc402581d9143a1baa097c12f1ee2045416b8ab48fab29046e8835918b632446e9435b94821f541ad8dd0943b153433b8a331a2a00aa4d9c5211ec622e2156c2ad13650da62a5836894130454634499f8cea0b5230cc6530c3123a6118802a8f1f140c51742bb8cea2d7c696878e825f0a9415d8f71025e075455a45018a06282a224c65308910aee15288e90a020aec0f182d785aa31f416b80bd027123a61528ab51ee2045c12782d48a031404097c2d705aa04bc4194001800230bc1268de091cf239c19988e8920b24140ce899e9403025c61e48a78a0a2d9a173c64d05a9046670588a705cd044e0d0811902260a445c440598ca6142402c49d18a062c820fac1f5150121ae3da886a85cf143c17342639902098a4a8cbdf06d202ac8fa8131032a321a173c43505cd25163298c3a895f19e425784fb12a225143f687c8931b140c4c649c18d2635224dbc231111926ce21f8baa8fcf025459d47d18d220c8441e42e185c21f4225ac0bd017e185a15fc64d035d06c64c081b100161a4433c82bf1e62187439789ac857f26040d8800b0cf2017c1d389ac836319e44c0800b0362106c36d85a51a7a28e425a41b1857e002c4c085190fce15445af860b0c560da488a8281218606c40c645ed8bda0e9c55b42bf8cf2260400590850fb21e9c2f6855d05be0afc0e489ab11622d7c3558a01187d06a629681a91dad26b616f8a369357146486442bfa2e20afc08b8b44896b157425a8cf893531924148816b23e9263627d8b18911b144c7d1888c883b146466e42f988760be220ac41d1ee90e860618415074104de33c84b3026d262e2f28a6293031bdc0ce801e8f6b0ea428885ed08763f6c6498bdf032a1ed41f18093018609d45de47b58bda18745de8c728c67141c39e4589813230f2293d22f19fe3e7a22bc3a90bda10d43f6886923ea06543da42f986d22f7c2fe918a83df157454185e308ae16642d380d903de28e417c44578a4e002c0cc81c90bc6419c5278a39033a115a293c1990392178c282863288af26a418389b685f3059c17a898c83df002c4c58980837f2c3c0cf89d0833343f44e38457143a115c17c82a5057a270408e81ef135a162c52782051e361f643eb87930f7a1fcc0cc8a270bea2b841318029044216245d78393037d066617682f5040a162c08e8fa10d3217bc1488263046206640df852721ba33fc78841ef88ae0be415282bd138204744d6869700de162c5278205223a1f643c987bd1356289c2a285f515c2098c01482210b1217141c981ee9357162c08e85ef04c608c40cc819d1356271417290b0935b115c4d989ad13820be422b8a09054a0af408e84330cee162c68686a70d42098c6408ae195c2369a504c2a5057a04747d0869105223eda4e0c45705f201bc52788b3188126b617c867708ae0a9415e806f138210cc7d0811d1112293c4d68a2709660cbc82549c185f2115c34c869700de1e848799009134b24c40ce89c088a30ccc22844579412269422b4a09934a26fc467c1a3119d269628282f90bc61436037873c85f30be428682f50ded143617c850d05e22e5a286c2f91356067452742f9941214344d282f9174126960cf89a4941314344f6cbe315291436282850d0bc6169c39e450d8a1a27b450482f913f114362f1850d0b32002c87e8c7f1317067c4c68b571bd6262a63fc00b1303059c5ab8deb14191436615850d13020c1c4c14c2b8bc61cf22b3c4af0acd158e08485628cd31674334456d83ba15b25d9cc7f18550d461ae835092d7127c259896a84df009c088826e906f2ecc6b083bb106d18ce3198c548ad30ccc2b44cdb895e18ba3d1ccdf0f46336a68ac13305ad33fe2fe91c895c3011c5704b3b8a2e04640c848a7832e229a251c4a3167612644a74cfb81c209a2679c36d0db60d1c3554ae184c60e44528c0b30479120e17e8a5115c2120a64fc4df1e9e393a271cc5509c6327a5c2c50517092226348888894e32f04874873294a7078c50ac18b0322012452949df93be178450a474b8cba1d2a514c6a523c926560ce899491fb23f453849e788360e0a132c1b30b6e09924c8ceed233102164c88a29010a279a676c8b5160614c22adc1b90ab5318618e8c6113c133a60ea81db055e0b2266ec11b1379299e282850314cd1f7602487dc964712cc591408f8bea023a666ca11141222445054b69a0322da2531c1cd14c508061008cc92465234e25988d280b30ccc02c4cc380da0adc0ea8916996712cc24f892099570c0459648fd896623f2651ce931cc2)) (q (ReplayFast.packedGroup 6 0x2594364807b00d239d41f68055018a1afc26480dd077a39cc2758e2302f6069c0b182fb0e99037606280b1104202244f080f681b70fb41e3841281a3140407280db01ba33bc7348327051e034473d428f81b6037473486d10e8a0aac147454f88ca121430f8dfe864f0c9c677450180d20dae1638e74829700bc02e80e500d239d40588c39200240d44b28c8b0dfe05340658e771bba03d441984650cee12040a583170f322ad207bcddd01ee39ca163c53b1cf103960348e7501bf39c41ac8e6e80d3039406f80e31cd236346778069058e28b45ca42c781c63e4416380e3070e0daa07bc17702f6388c07b881e86d7039407182ab00d22392163ce710d9e1b9c3648fcd00d2038c677804f01be36340728e69018a0b1c1f98a1d1ce60dac23284851bfe04a4220c7fd1c450dae0ad8e2306262aba163c6c900f62de2034c0e319de013c06f8d8d005e01ec0728e690162054c37f814d1cee37744198485143a0dac163806886d7038c7c8435386d639ea034c0c5145a01a2193c6ff029a12142ca8ddc858f2de436441b59cee14e473c40cb99de1bfc0a682c71bb901960da910280b7016c183805b0602301a02dc05b0b3e0bf43dd805b81963dfc02d806f0dd1016e02d8b8309f20194119c5f301222dfc20d8ecb1356153c2cd884b2355019628086eb0c4a11045c1805b114e0ea4032823f134217cc27c81cd04fa1b741198a4500920d4c2eb861d135508ce0b488a7075217cc08b884b03021af41198c73064d1b7602d83a900ca08fc5c184f90dba324c02484c302ca3982312c6250a060bf458f46eb80ca1ba432c8f2508811ba647f82fd13a1140637482fd0a011ba628189fa8c4b140c573459f8a062a121b1c09b18790d4e1b181b706a50196032805b951e0bf402d406581961a4c5c1884f0b3e026c7da84f9184201940ea80b910fa30522cfc11717e9032e4c682fd11dd01965c1884f01361bac032817700563054312841b0c3a3e6405c80771d76131c39790a1047a34fc7498dbd1d7a09ac017820d019511062818ae50b3d01965c188f30ada01942818b7280cb2e0c47988570136019434984f9088230841528fb50f1e167457c86750dd2076c0ea8d4a8dd319d4152809b17ea45ec6a8444191e62e0c42b80650f1e16743748441135923fe2818ae891e72e0c27c806f01b217bc479898d151e15b404d83a90b3e0f8c2d2841b0db523ce5c188f311fe15b45ad48ff91e6169c4a448f380de2e0c2b681b1060225fa427c84f05fa2f9a453c16b088647d23ddc503152d016e281805a812b17bc13487bb012a26da375c4f90d66229c92686930dd623be28189668dd713e4926869305fa2632323c6470c760b7437786eb0255229e5c18a6f1a0e299a427c50314911fee33686868fcf11144ce47d580aa0204630478d8c864812399ceeb1ef91ba64538503083a2dd2356c5211dbe33fc88546a389f61a6c39891688d3b01245af46838a461fec540460f89d64782226c31b078211348ac8088820f1924325810680030004622459b9796493a2a6c947160113de16e817089cb036473f44e18d6618a21daca3900150ec62f88ef1076247041da43b189c20ec43158fd51d950ec62f88ef121fa095c34984f709ca18548e983b103ba32fa27bcecb0be23bc4324854b221228a427b44e18be247047788ff6899b285c17e8a0489633b2c2a6854b1fee0e12079c5f10d6603ca255c05501020fcc80242438d46090a231c07711e511160ce9202886f067c52f441f9572111400584178cea018608d80610a2e157433c8f2f064a078c3998a14864b046c4d84061888a01843498435179e002c192922117e1018603083258c92190c3258bcf0f1a2fd42ae87cd178101860308437083e105c1928bcf17e206c220bc061088a10dc20f8417076e0c840d8441f88362f3c20f8075061110de0308bcf0be610dc03086ad036110de34e83091e9e18c2030c5f300c243340d88b4b03f2164a030c4370be6111420b83b700c22d2c6a781b0888b28e43e88444874f20f41d384458aa2182c34882bb10861f9c222445f850e19d451c404988c622c4024804b000e117a231d1c112e5117e0db823504ae25cc30785e90c5110e624f8f5a880f125c2918503084e2a0483e87f70efe050464d43f98caa41c21e4c6530bce1e9c39c86e31c020f2412a436f8fb21f5c3c987f30a4d0ac6337868c852f1acc88841d186b21ba20b9cfcd1f7211dc1fc84e106e905c616f81730cda05c432180211d5e164c203828b246a45720b8c29705be05c40b982b103a2489423186490d0a0dba0e8c95b178105c614b82df02e60744342843906de19241589047034201dc36d853119da3a9c0b8835e86df19b4258836e88730a5c0b9895b05790ac626081d0852f0ad415882df02e619b40e884c11f42047442741d185be16fc0b9c1730c8e2b2c67984cc82e70b7c0e886b30d060ad40b99147052e1dc41bbc51706b7078c0d08a14852f1304341807711fd05ce34182b503a20b7c0b9807709820a5c36d859b0a6105ce34182b500ee0b7c25582971802117c21c81730db60ddc581835b0ded12ae34182b509561b6a341ca33102228cc36d86831f6206cc03c80b101c606840b887d48d071a0c48182df14661b6c0e882970b373a9c09e801f0d56166c65a468392060b7c47f86831466) (q (ReplayFast.packedGroup 6 0x137c2b08e8480d739bc062801d06ae00bc41f8cef1ce20fcc03581631b86306c6c687610556137c7a380db202901ae062801d1ce20fcc41f8cef1cf601440408e6f06ae11dc73c806b02ee01c6200803500a200bc03480cf241a439c36480710e9a09ac06182fb032a3174711406b818a007473883f31cde20fc67780351cf602041ab806b0d923ee490489ef16f2033206ecdff01ba11bc73840dd9bfe39cc737801d06ae00bc7388dc30eba1d8480d8f470252388c06e81770302363401d80c906c10376017801d06ae39c46e187611e8e04a471180111a8901ae677802f00d6259415584df202a363206dc181034d031673a80dd1cea01a40bd814f058e031408c80c5138639bc24a801d02c2036c0c38d8c81b700bc6f486d30e0e035c1ab80db1ce1061e0cf80110ffe00bc7378de90da21d1406b8069008e3e145d4823f203e0adc4c490151cce41847344161805e37a436586e50d9201c47e68035009e00741ab8011021201a461b88d110122a6c6c680470722047c6a283b901ce388c09381610cd6070c773414f805e39bc0088069187205dc54d8d8d0302061c29d8e79018a053c261401d80220a5c00e41c38e920c6c1cd8823067a0cec35a8545085222e41518638829f0d0c609401d803a0044263401d9cee004475d82b11cee2504008c01d1cee004406841198b2a37fa00ec0111cea111c0348e6f023200741dc814f02f71ec4677414f82f600bc0a74119802239d40e183b90231070e0088e751cde05ec223802f00d24494677814f806a053c6f4417b86b239c208cce6f00d2046200ec01d1cde004473a802f00d212dc4a78119878e363408d8390803b39bc0088e75088e00bc232801d06ae39c418c817b038633bc01a81191bd1070e03487b082f739bc738835700d20f0c1e383bb078a3634023839102ee0604711817b1e7e33ba0bdc465005e30dc01a8de9206e1b24038853b1cf216546ff847318ba48441768f2c803b39c47378459002239d41ac801c8233381c365401d805e01a461c893f098a0f1c6c68047249a0282008c02f00d2004400e8119146239e443481b5107e3e4453541238a7239da08cc01d1ce605ec08c8c25024505ee1ab8e6f0636111c2328d0d0fa6363401d83c106761d4c7dc8dc31ce1046600e845508b212dc09181c310d10076008806907fe108c00e8e77096e05ec79b802f02320b4c00f417b803a39dc41f802f002201a41ff84231cf612c425e84b7071a05ec06c8b6912b225f4282896d097a103429186831f2e17f42c88af882f70eb4091c02f0a5a048a00ec01100d20ffc2118495184a0ebc50c911b0052009c00e845b1ce22e740bd846508de11ac6ff8dfd1cf105ee3e98d8d06ae0ffc0178e7b03ce14e473c8c17032e388c1698dff02f62e5c60f41e78b6639c403480c304ea09ac73e89ef07f6425a0e1cba515ad069e0948e2282c730c44b240118772058c73b802f1cde3de4612863f0c9210cc07d82e7027637fc0d3801119de010c2cd8e7b0d1a39c42c9846f12d21ca44b6401186ae39dc1dc8447006a322c36486cb1f9a1b9419d801117d611b42968e78834f39dc0178b411ce2133c4a14163888e20fc6778e6f1f1a033c01a802f00ce053e73886cb0dca2052091d1411cf103363108e688197033436f8088805f01a40178cef019637fc0a087b11bb9032e0178cef00d2032c6ee814f024639da0a5c0690247265c86a8e7902460dfc07b412380d201e2065c02f19de01a43af402f824601740a98e77064e39e40a68ddd0dfe39c450e81c3005e032c48584471cde3e4401a8e2300fa03d4067804f056e07240a59015222a095c6c6823f04ee05ec897414b863200d403e80cf009e0174734827116f2401485a87532002340c40a833f069a0d3c2f1846508e211d409d894505820ba418640cb817a03d406781770236032c09d84c30ce20b52065c05d1f2239bc7118a1d1ce203d40278c3908ca120424381a71b1a011c0a58889227900be0e1805d02a639dc1938a1d024605346ee86ff01ea033c0278c39019604e433b8465090246840178d8d008e2f2c7388c39056e26243e6825f1cce39a47378f9102c609b2017cc3901ea04e48d084810cee388c73c80cf005e05ec71182b718721e641918e6f089a39ca0e1c05d02a639dc1938a1d024605346ee86ff01ea033c0c98fdd1b1a39047058481170e03d402e802f08ca19dc7388c39056e012c57687cd1cde3e4411f81e70fd1048e152812282c740043f441238246363402e81531cee0c9c0a68ddd0dfe47cc2328a1d02c5069e711802f00f639e4027844d0fd239cc8008e3b200a399c138827f1cd2186c73e41639ce201741598e6f1f220c641a687650da6137c4b141238c96190402e81531cee0c9c0a68ddd0dfe03d4067804f1872011c09181931c460a948f981630ade12dc7c886da82c72874738846500fa011c61c8177030e052c0e1802b062e3e441a69001200a09c413f8e690c2a39f20a5ce711cce2bac71d801120023e441a64123854a032a07bc53b1ce9039609189a281c32e346ff40dd8a7a39da062c54f1ce101a60628e7700d2034629e8e74818b39c40688d8d01ba39bc02a80691cea0fb41e380e11cd201ec07280691cea0314138849081bb034473885011b1a33bc01780691cea03940a5854f064e1b6438587150ed6) (ReplayFast.packedGroup 6 0x35c06a8086808339e40078e7d0812008c73b800d1ce602040088ddd00d241fc3a687450e2201c46c6804100d605dc0bc809d1c4608fc0ca80c3050a39a4189829880d7003473980810e9a1c44017806b0a7a021e73486211ce901c60088ddd005e05f40628070801f003c737404f809e3f1c645400f801e007602a8e70801f00347398081004639dc13f801d19de00446ee800f01be363406483c12482432a007c0231cee003c06480d51b1a39a473d80870ea63ee40664087801a39cc18d80111bba112c01e87f5067615841dc87dd1c79003e0068e73010209fc00e8cef063600446ee844b007a00bc80290cb174e1bc43ab90130e220cec1dc83c11b1a010445a906d02ee08fc03587c71cd2003c63682291ccd00760278373019e3f1c00e4023804639c40688e6e8047008c73c40718022021c6ee4023804601c406dc0c9019e202c6c6407181c210040068e731ce20fcc18e802300e239bc06d87130df200446ee8055010200bc03490cb04d6047c6ff80e9024e030c0ca8e2305fe40ca08fc1971fa103860068e731ce20fcc18e802300e239bc06d87771cea035c43a40db984e0034739806901b639d4200842307722bdc1cc40db984e036a038ce71001a39cc00880711bb9008e738800d1ce600446ee8357004601c623284851b86053c6ff402386ae00347398e7107e6015404080111bba00bc0348e6f004610041bf8cef1cf6033c87386c90e9a09ac0618195032e388c6ff817900e1036e57b8822804739bc0068e731cea0eec06b8e711cf6008c711819503a21de43bb9001184e057441189ef0992448a011ce7501ae00446ee802f004605e4075803d101d008e0068e7307760742006c00d1b1a00446ee817d01c239bc01e8023005e036c1dc8b7d19de3e4402340df86ae3f62006ce7101be0f5473a80111bba39bc017800d1c4601f40758179023e0584034826b04fe09dc1388e7d1cd2173c12c8c51046d0586008800d01be0f5c0c5414b8b9e3ca208fc3ed00aa035c01e81e4801b052c08f80df07aa39d4737835907da035c011802f00d20654061826b02b61194242800d1bfd052e06f83d506d5047e06f83d5029639d206fc11f1cea037c0a5c405058d037e08f8e751cde008c0088ddd0296037c23284851ce237fc1f683590fd2053e7a48cce81bf39c406f8cef20da08fc45a81770082047c73a83ed00aa052c06b80111bba056c711818b00fa03ac28983b315d6399c2e78c6d1cfa39a413f8c7481bf047c73a80df029600446ee815b0ede388a0a5c11f06d504a60a58dfe823f036c011411989920eda068c35d1cf5031e1ba84770e021d943f4408782fa0382011c1b5002237740638e2302f239bc0088ddd1cee031c71180eb005e1f1c378853d1cea008c0cb8086818f03440638d8d036a0f5427581950dfa183a063c1231cf211040918e79002237740be80e11cee021c0cb80230de2031a011c7150045043e618806681a3034473b40e19ce239d40088ddd006e0fb473783c706b2032a06ec0111bba03a40be8037005e1f2c66740db87fe01a406e80db19dd037606e8e7100223774017805d021e1b243678fb90dce04640bb817d1b1a35b42758f911cf205cc0704119805e39bc73d87971cfa031631080c4821f033c07ac0111bba00c4738802f06a6019a06ec0111bba00bc06e8cef0062033c07a8715206a3e4403340f59ce2037467780cf002237740188e2302f212541ff840d071a00bc034842306ae019c2de8e6f0d9240d428f8fb91f9a008c09487e91bfe065c50e40dd87fe01a406dc37f0845031e0088ddd02f203ac0178e770f8e39ba011c06907fe00446ee870b0586008c7348b810de5008e0348bf9018e39f4738807d00aa0fec01140c7805e0a14062c06b1cd102260878e6e810f00446ff8ddd01d600bc73787c70dda3f3490e8e7080d7035443d404991e244643e3403b86e239ea00ec035191500460178069003a0d5c0628e6f00d6036c0bb801107720f546c6803b008e33bc41f875f1cee39c46ff846f0092022436c86d51fbe05cc09484411cf10126062801100d60f540648d8c808f259406389f2802339ec06280471b1a036c0bb8e6f003a0d5c0178e710632004473b883f19de25943b486c9047e3ee46268e7d0c4239a412682451c7a012473340119cde007403580db00d2011c738831900aa36340648e7b007601ec0bb8357005e12541c387b30ebe37fc2378011091a1ff471180ed0252307c35d86f90e023f0480d87652422021c62684c9044639f488f85cf1ccd00460088164808f036c0628e6f1872011c3e9818107b61aa443e8e231cf61874734807d1cfa035413983511ce1036e03580c500d2036c1ea839081b701a40bd8d8d01b60074017805d1cde03140358011083612c447388ec81b700741ab802f12ca1b2473d8fb900ba031473782ab0c4239f4066c7971ce101ae737801d06ae00440348e7300d603d43af8cef1cf6036c08f8047009603346c640db9cde01a4035875f19de00d4739801d06ae00bc0bb80db1b1a259406383c113e5036e03580db1cee03d486a8e791ce6031473883f31cf601a43af8cef1cde00bc3e981811c4613cc06784d10fde23ac4f786210555036e034806b0ebe12541c3801c80d737fc7398e6f003a0d5c73d806b1cee037402380430096363467780cd9c7a))))) (q (q (q (ReplayFast.packedGroup 6 0x145c1a28fb6822b178c3d385090666158c3c241079256054484287d90f4e23244c082a5020e24740cc85e310fe072447a884d187e07540ed8929148e249a083ca4f119224ac0a890850fb21e4c3bf8107123e142c90c909b0bba23d44948b2310d634cc49141079256260446481510cb233042198677054a17742f2892911ea1a440368fb7111221ac08a8133023e041a0a8c0d90b322d5c493406182a201840bf817d02f617748dc88d7033e24da0bec17b0bba05f42b680d082fb0544030817b0bba05f428c867912020244874841b0eea0e3447b823319ad05f62ef85dd12ea46e44a9417b830e05f40bd832500b505ee0a887bd02f616cc3d380d9030e05f43f5884d0392194437188110316224448f82ed1261062e48e82ed125d05f62d980d902a219440be818b149e1b8a0c5c507119105f632c8a4f198205f20c3c15100c205fe47a82fd11ed05ee0a880610ca205ec480817f21d2016c3718b4f11ed05fe0a8806102f619445e1894b0dc505ee8dc8925237205ea0a8c6590b66036477240618ca205445d8806102fb0bf446540618b6619442f0815105de1b8c02d8d2900c105ee17e893682a319445d887bd0bc219642d980d902f603843eb87f3119201840be81510dc6247c21a869521d2249c20b892482f716cc00540618bc203640bd865100c2248c27d86e302fb0bcc48c40618bc2194417783070dc6016c25784fb104e24442ff897121d219d4030896e82f7148449182fd169100c6179803082f324b417e891a82e7282c2d390850fb218643eb87f3188205cc2fe882d1d6a48bc58b817919f22c6415381d5038e07043e141739416169c84287d90c3231042f785d502f205cc75a41798a3a148c2908b171632144c58284f5111a2d4c0ed809482e733e402d8a0b0b4e42143f087350fb2186462088c707fa0a9456085e30b661e4c4458887213a09fc17284111d621c243048fbf20ce0cac1dd83370392072c26c8fb3045a2c6407385d282df238c17e88e082cb00a440241638cba19ec3f0873521b2148c303860522ce14fa0b0c5f10af9057621981b90505011686d8044829f1a4c39941438cba10e207fc50908a1027607f809c827315546a7412d8d2206ba094c3570bf1048e21e848e823f2fbc0b7410f83c2322207bcad51d7503d625481450666456a075c60302e20132074c5dd0fd50386037908481bf050c70b40dd8efe1e4c0204049809248aa06dc435034230f42d6818123e9033e2fd80b9185a09a2027c201009d00c63ec82930062426a064c4b920ad0126359841b0091029608a811d1911028e2a287b680e724ac17e893c805b00b40378981005a01bc052402d80e643a403991c121fa3b2c3248495019e1a0425b8a4f03c207740168973025a0ad40518345034211fc27c914101923aa48e18dbf049623e2039c07301a324dc17e8924819f01cc00591c1217d01ce03981b103de029625e8d3c80e7029403984950ef617745278d1911960bf446440a5814a106c2f9855d13563054066c515096e204408d824f208e32643e740a580e6125434087d90f4e029420f88110cb207244268957238a25ea052c6810fb21e9c0cc81c9109a255c46d85e3189224ea039c4950d0212dc052807308ae0e34064c0c5018f248417e8932818b1f643c98f1312460bf449a40a58bd2125434080c5083e029428b87d90f4e178c408804d023607244c79251187e192421a836f12e103163ec8a4f0c32029649782fd12390276165813a8113190c5fd408796c2189a038c5e10e7901ae65f860c80d319cc24985b50c8a192440d406781b20c2202ac667069646f2027c1ed001901262f89136805b3b2c0168f70808f28044d482f8808310a40c7403d80ee092201dc06f006b016c39e40318bca1f643ef87a70e720f243938e0104aa087c01a817f008d00be09982da8047008c0178d4304263992017c219042a33aa011cebf1a1e085c72b401d9d1a3c242c08ef480233a3c2bd8ef6801f33e4254801e801b003c07b800d1ce600446ee802f1cde00f400e802300620d5c1bf8cef1ce2033c0339035095500c6737800d1ce600446ee803b1b1a0f04410901b006239c201dc0231ce200ec4608f90807700740088ddd1cde00f40068e73005e036c2559001206a019c6e1803b19dd00c600e800d1ce6003c1fa808100aa036c865401d803a00c46778e710077003c2358477025239da018ce6f001e39c401780a5001a39cc1fa87ef04e239a431089ef1cf5007605280111bba39bc01e800d1ce600bc00e8cef1ce23e4408740238246003a00ec01d1bfe003c28e800d0022377401180e701d6388c0c9881d171a467c09c402384e239a40118e6704f2188473e402384e239a4737800f001a39cc0088ddd005e188473e8e710046012473b88c11b1a0f0473d882117461e5a011c0111bba05dc0be900b1b19007673780111bba003c667801d19de03746c68fd900223774074800d1ce60fd40178357018e39c200ecf470d9e029407a400f801a39cc00783f31ce1003e73780231cee00ec0078e7d004639dc73c800d1ce602040088ddd00d200746778031019e013c13b8c87032a388c0bc8088803b003c73e80231cee39e40068e7300223774034806b003a010413882771cd2321c2db81951c7a388c07581791cf639bc2b0831b0b9a1fd437d86f480d7) (ReplayFast.packedGroup 6 0x1a9422d8445005904be2fa8c2110ce11644ae81a8824701d458881a312a90406152812e81fb009c66181e281db43844ec40dba1d2016a057c0db015e00fc32c89810db614142f185170b4a0cbc207867d0fb21d441e7808321f102be01f80af01b622442d385a5140d02be05780fd036203b207ec0fd007e1b6a07ec0af00b60c442b340af80b600fc0d8800b0cf2129407e8b09152e2bf42f187a10cbe103c0578f61163a1f643a884db079503f60d889ed0e3a224201fc0fd024600fc0d889ed0202461a01fc03f01fa04ce0d889810cf22c2c69e8b1722c62242091cd53130103f64c08d53007e06c407e85a70246128c51283790fb21dfc0d885a700b6194409982ed0dc6157c7878a22826706c42d389f88247169c02d86510bc6048c08086d70fb21b8c17689fa824728ac2f1805b066627f417684a7143d040632e810109322f6a07ec05b062230ac06d403f8016036c07e803f02662d5c09141338bc6166402d81b10aba1cf417683011105048e01f80fd01b60c0455688910b4e27d207ec9810ece025c07e8a5901b605cc00540fd81b6178c19980af001622442d389f7060e2d5c54f40ed86022a9a06dc1b11505033624f86810fc21cd42918cdb0fae1e2486c827f150e050c7b983410ed9025e091823f0cf2036c07680fd0a2e157408d8191012e02ec06689e281fb03b409180db0a2e08fc2ae867902360a9407e8f2f14e2294a076c0db1aa6048a06dc9810bca1964037823f0b16315409180ed0aba01d40998985137e42ec79280db139504ce076813305fa260a099c659024603b417e8f25248e2e1406d89b882470574076823f02460bcc1778c83160d048e33c823f0266260400581230c162d7c34e920114ee45c20aec15d02660bcc463815d02660bbc17989f702ba04cc03786810fb21e9c11f91551a02290c5ab86c4826701bc099415d801628e4091413380b6179439e41238362048c32c805b0bca157427141238bca157417981230b32419c0e68ccc8247157458e8b1102ce2242076c1771302179417b806f0c6501d603a898100de178c32c85050b16315203ac075086e266a03ac5e7077242b414686510dc61f640708cb480a3298400d8980807f1d9c4c0401b836a0a940e1801b007e12dc33b84331a1a230c61286a1009606e4028855b0916048c7a58f390f8a0e0a028c4b7086635c43a18c4f026604d47a28532807f0c940da82a50386006c01f815d00ea3edc2a081c900a101d61c08077061100fe00d81db007d01460a489c716b2139201fc03f054a014455e8677005d01462198677003600fc1528c4f1f6e014428a850f00ea1a943538eed05720b344238f4b1462189a03ac1b900960ad448b4051854a00fc2198a0908c100fe00d84330d4201dc4c7812a8037006c3b3801b096e10cc22d801b11861fb40da867708661a9c35081c080370a9415e85f5054a01b433b8433007e014400d8f7719cd006e00d906480a30a9400d867705b600fc1528fb70aa600a40de403f803601d40da82c108ca0e3c265831f007e01440e38029062e369c8358597061e3f9407686f90d6e06ac0d683951f8a0e5a0e3c693038e19dc2c641c79e86008200dc1c302ba06d419281c70d261a840e8801b113a2b820e8c64300ea04ac18482cd0f060e020e3c325036a19dc21981c10a2a3de42428ad3038e01d455a82cd03a221f4332830a83a30a5418541c183822b820e3c5151139070e1528bf7054a1e341088fb682bb070c5f284b90cee191c0ae86ee838712e433b82ae8383006c13140759fb233ec03a41b58bde1a4433b8433054a01b48dd837b0ab207040da888902660ab43fe82db0d2232344c885d683831a4421991bb0aae156467341b59da610cc152806d0cee22220a4cb550e3505164f281490289069e32b812a8327150c2ce898a82a735ac2378dac828b054c66940ff828a18dc07f418f8d42077c2bf418b8b023a2a0c3c333226603fa0acc187092a036433c8159031625ac8b685ab2372234c47e85e11441062e4b58159092a02ec2ee818701b21cf446982f11965061e02d84950cf212cc28284fb093e253c61487c882ff3944735820b151503964e1819d01c905f625c84bd09ed05ee0bd88c5033e23da0bdc1a313290546250900e818b0ccc17782f1018a2db4539832513a903161768333163a34a417682f11391018648c80610602241a030cf7f0061011e3368286806300c4490892b02a2011c03090d9125217f45f0838d0286248c1b483b0808f24940bd8151008e1f64018892b123232cc030819f125223240be80c506c624741888618818b2464495803112420c0c29182c1008e248c062842d176a35841f5874b01ae317a0bec03102a2011c4958cb3033e2324030892902f61f643d388f5169e1794844817d0c32016c49383a7123905f6680816e82f7241c180891882a324ac037801e820f0ec45f04047a10a24aa018c92b006201844944031806247044924031820e2984495817b020e054484287d90f7a1e9c01888f5008e03a4494404782f6041c01888f5123e24ac0a890850fb21e4c3bf8047124613f459180408063247c495816f02a242143ec87a7039a45bc018891882f7041c4958151123a05ec49590850fb21e9c494884d1f5a0724408891e82f7041c4958151210a1f6400f8691123a0a9408a891f0236)) (q (ReplayFast.packedGroup 6 0x145e88be9188631ec6478085006e014c0f4831b07824402022c0dd182a1e745e4402995a214b47858f0301b228fa012c5250c0a3ad2010c5e10b85001600280210fb203840354021804a0084002867900520114028811b1062066c01840518f2601f4040805110e613740d088768053018439c802100f601fc87e81c9008a214c4228840804b0094014404585fa0082012c04501821e4c03e8081175a031407680fd02ce00942f783a903aa076c4c9810523ea2f7c0ca87b50262254429a8275035a26242eb40fd82460082076c0210246020403e8793175a00840ae802501da03f43268355057903f61d4851123ea05b44288103057903b61b18024818b46e4060c793004a01f404080610a9643f40e480c5175a030442c885d06d202ac1448c6a8183072439c802100f601fc179825105260302062c739004201ec03f885b05e60944149884880c3040439c802100f601847c980c180420bf44204045800a00843288045018a142407680c121fa217c17983f681831ce40e480c100c103b601091b901f9031639c88af21fa072406091b910b50306010807b00fe0bcc54940458ea20304014c02105fa21c2012c025000a002c0228028804b00840128005001603143df87db01c1031601080c5105203b407e80050016152487f858f000a0364040807f1f7a0ec475040ed8be603b42a0856b020103b60628829010201fc2e385fd01da040601080fd85fa21e2076c0051722002a062c08100fe3b1a060c08100f6178c5fe40bf8cea03e4190802a808b03845db8bb8804300140608835008a072405f80c5113202bc03782a5057a2f04116810902220384445805b0d8e0a443eb8021029d03160e490fc817f01140e488a1017e1f643de8bb921fa2262022c0c1106a001433c808100fe031445080d901da226405f87d90f7a43f48dc809103c225cc6448e311d423b1c0b58045105102fe05f881681db213460e8bb8818b00148e08899015e025c42a80c1106a0014037807d0102205c32c80e109661f643c984d9112621b40628363110903163a88005018220d4040807b0a0a02a43a385e30c32150c44583cd083e031205fc005096635fc340806f10c9001605f80c1000900863e1888e800b001401088348183067440b40bf833e0014010c1a31011001600288a5034620ba002c06b05ba01ac002807d010201ec6d280211c6501ae05f806a800b00140358005017f0bf40764005817e00143fe86710b2e01f403d911702220b7415286ef1aea3f845a88988817f00143fe807d00fe012c03582dd1c5101ae035886c80970bf4025406b860e2192030c85503462032025c1a300c100a64508025834620aa010c181222d001600280210302012c88b80288043008402580250051012e18090ec8053219417e8860804b01ec03f82dd1b290086002802100f641bc696814b004a08e402580bd02d613b467a866f0ce219b409f8829005204043578db11ade11dc1b640298042060407e4025804a1724010814b0d6618a41ff81651dc100962e880210d661f0411a802900d62012002c021000a052c01080051a5a01f401282390476030401481c518ee1f8c41480bf0a46061205fce391c4a160471b4025800a008403e807b0b92174405f8d81004a174409786b3151a329205fc0050b92008405f84e105022d82097c3d5181d02fe00285d10b92008403e807b0a7635f4012c6b30c5a1f04861400580fa01fc7178839004201f403f80050a7638b41ea8c0f245a48a483689e91c3e38ac6e68e3119aa15840a68824800b20e403e807f000a14ec7164021825e06a401080bf0ee62074012808100f636d40a9866f091a124c25d843f02ea3a9c29d8db282a7008403d8081017e1dcc0d4881d1ad200946da818508ee36aa097c081017e01ec0108bcd228d02fe01281a9004202fc03d807f178a451c03f807b107220746b38d9d178a04bc6048477030902fe01281a9004201ec77981530cde19c433688290b7202fc080881d032d054e0d48ef302a602fc62b880700961a4459e415383523bcc77586910bde054c348914682a700940d4802100f602fc40e812f030a065c0a98d2b029e1e6c29f840d2091065e0c2807b0d5e36c423b8d6e817f0094010807d00f636043578d82804b06a4010807d00f63d0401280b1017e06540cb87731a1606240c68d631af214b42328b9b097644941e88ca90c3e35f2012c1a900423eec7a0808100f62f343b9817518ae13a4012864f0a6606b603d808100fe366406084090e4a20a45c981ff1b1d06a634985132499061644782fd10e505ce15a8a36804317d48f180210b2e1acc3b8805b0136053c3be81731156224c43b88ad05da195437085df0bc622fc5f988ba82e71acc0b9886d11160c1c214868b10c905ce17e81a3102500863598020829f053c0b3c89302bb0bf443b414f8f2201f404084d8825f207433785b50926233405f880682470bf44374021830a3494010924c820336446e085811b59012e7758f2702e90086040807b00fe1a4c2cb8021178a012c5e640218b2e286c349809b020208f401080c1076504062cb808100fe314c87b8b6318b103f64b9823b054e0af2076c86d06022182025cf27029d00b67bf8af900de03b47b8804b054a03f48f481011efe2be4016824f02462d0c82982d8805b47a431d863f025e) (q (ReplayFast.packedGroup 6 0x21342a287bd01ee03a45258a0f03ee27fa07bc9b5017f16cc32c80d90cfa1f643d3884d039202fc3288177033203cc27c873d1ebe0bd456240f3883636848b040ed80ea266201bc037005103ae199844881cf218c04b88fa81bf06ac1048abb165d035e1f880ca808b12a402240d58a2617ec04d83a507c903165a68325018a204408d8517006e0d6a062c7671656046c28b80371672194c20e81a10d9a299459985e50d450116290804481831a1c347866f09ed02fe014800a800b127c00240b58852148438740a980521b6a053c9010bc225da00ec0df1a710046008801c812b016c37140658052015e8e0800a80931acc03280491efe05848dc805702be17c405a85f7014d01967bf816100ae1acc04a80a9213e102403281250a6902a604a8f7f02c2015c3598ad70802049403240959efe05848dc86b30be202f41d88095015102d605e80a9896a021a053c0570d6617c444b406580ae03cc0af86b30be2108c64e8e0c80af3dfc02b405393b6014a02bc05723721acc2f8857318de470485788b700ca04941b686ab0a463a5a032c5f10ad6470402b91b9197e1acc637905d0c7a1a240328573056a16dc64e84f70a2214641ec811f06be030204accaf237246fa045c09f1541015e2f886b300ae300a044c3b1237d015e02b80658d6617c4044856a80af17c435986291efe01943188b7d011612ec25c9111232a2bec15a8c6f0be215ac8e0883b016a0f6402b408b8be21acc3148f7f00ca18c45be816101162bec15582b5238212d409e8a2f003d022e35985f10c523dfc0b0863116fa100c33c855d02de022c1ab85730ad6470431e84b50c2e1a2409e826b056a0df465b85b101aa1d3c3a081a30535022e7bf84c101d60c2a008c0110af215dc741408587a618b2040c29f247900f6144900319c900ce4b481a3164d00963ea8582802704a45908013024647040098a5902522c8402d8b1f0bc22c1c4a640138026072401240138026148c58b8521163214740948b21006604bc0868b6f163e04a4590865100b62c747e787d90f7a177489386e305c62b02019c86b0332025428984f5160a2d4a009c5f502522c840868b1d141616845e38eb50fbe1f842fe8b6f0e421c0c2ea8cf9010219dc01281c9037a43f458d82a51e5e0b6c49888c7021204840098155041228d2012c0a923722c6a009c10d163a04a45908a0b0b423ad43038025110e016c3308f5301ae021438c80ed0eca08fc01e808108ca2f1c3ef87271d0e029c10d821d00660d94073834d1f7e004c0e9408182522c840868b1d1416168475a8b6f15820c1c5e387e10e6a1f7c39385ff0c0e009411f866100b6221c58b91791ea6035c07680f7007a02fc04590351fbe04ac1ab80c51d0e0d2410d821d039200cc90990fd028e2c6c3a581cb08620202062cb2114162f1c3eb87890fbe1c8439385a1110e089c0808587085e10c4093814703d2031410f81cf039204be87e8b1a825704a45909179162e043458e8afd097e18bc066834716122c641ce83a91ddd04a67bf8cf8815333e40548f7f164102a60868b1d0a86157432d8599024602a45848029083630544d24123963629642f2810d163a3344505410d821a3dfc8c3410d821a31bc58d410d964202bc1528123156a043415e4123815e048c42180e10fb21e9c1528675012e296450585a70392076c4268b1f107a15445ab838d05922c5c0a18b18821b2c8409182b50219048e56080af01c21f643de805b0bfa182c58f85dd224e0b8c4a6410d9642231c057802910860434206841b1ac2066458c811702222702086cb210c5641cc05783850051021e043862882071f742b941018cba11f2035c2a500c201aa05ac64301690016002816281fb001446c40f7800a4622076c0051d61039e0028490802b001400a40c5800a1ada05fc00521950216002874c8103001435c403d800a3f4a014c03d01823dfc0148077010a3dfc037803d15b100a615280c50dde0af47d88029017e02441c08080817f00f40604029807a05e45138139018a0a9415e8bc10dde3aec263818f09ce0444116803d109627040d780bf0fa22e2c01440c58dde00f456c803d21fa15340bc809703462952060ca2702f1021601e81790182021424e8f691d7503062628a61098d021676c82b517b9020615282b70dde0af4042803d02f20a9415e86ef056e281c00d84c5093a0202042c03d02f2281c2638ebb0103328c1668144807b021416e803d0c8a1a8406084c5098e298400d8461056a0202060c08505ba00f435080f7190a15fc63c8359173e325a01ec0c1007a01dc1b3403d818200f42318366807b021416e80c1029202040cc85fb007a0d9a060c08505ba0a9426284c714c2006c7db80c1010343f404040c1898a131c03b82b5100214c421984610d4e29843f88b610102200c2a5883a810b3dc4060811b010a133c7bf84c681830214267812b156a03047bf82d7098903061858f71138e16a409440b5a28e131a042c077156902060a4807f82f6025c4e3407d816a0f9a03dc19d033e24d2036d14b0d8101ae0368b4a80c307540fc82311ffd014e67e8d2f0b02350a028c25d116100de05290e9073e15741ab88c3034214b44eb8b7b021a07640f08b4b002e411c35386a522a63e9457c86611d9632248e0831501ce184c53e80371d2e17f429b910a806f) (ReplayFast.packedGroup 6 0x212040c691054a0202042c69102ee0a9407087d90f260c1401f80818cee036c4448111055a055c0b580d4804b00bc0cc80e10fb21dfc03782a5057a08b4137810900b602043498039022a04dc227842507c2016c07087d90efe00bc09b84530672113c21586350c6e10946ea8679004a00c617e81a30061009626480e10fbe1c843ec87a700de1574666804f162219dc4448b13109a3a042ff81cb004900e601780e10fb2004c04282ed007102160d1891e81030a9415e8109006a03843ec877f0f4e1f6c037802f0ca202042f180ff09fe0c44009408181c21f643bf8137117243ec009403da0e606cc13440398c3243ea017c1b101c21f643de87a700de01fc03282a5021a00bc01c803d210e1dea01ec5dd0a8a21340e482bd16ca1ffa01cc1b1054a01fc03780e10fb21e9c01c884d03920af43de85dd0a8a2d94032810d16d600bc2fd8da7013200ac07d81b3012619e420d8081071a0f5c5d7822104560a7401e9227074214ac5ae40818212214402d80350a1a31046198a4e807b04347a189e71da6130a01cc06500fe06c4017867900de03843eb87f30ef60a94120809b007a02e47a781230102228c04d85fb1b4e428428c80b902ee0d5c16083b90c2a106c4218039010a0fc41f78818807336e469c8e8d0072082465d4085810a00e406540859962364c13d80d301bd020605c809b0a3205dc1ab83b9071e185420d8d891cca397c01c80d6807b026c28c81d5159d00be017806500fe043433c84c3007a0194086807f0cf2130c0d882a50bf60af404087b113cd00f601e8b5f04b6091a01ec0cf08361a442fd80ed04b6090c1ef803d010903b61328382819f16dc4f3402f80ca106c03f8c15021a06c4152867716ae00bc1d180ab019e0a745a981ff026a0b6a067c10d015619dc20d82a5019e076c09685cb0c55033e34882bd019e08ac2e880f8805f01fc03281b108362d5c33b8c15021a0a942fd83dd07be0264076829d202a09645b586bd03fe00ba076c6a50f71039e0d1804e812f1624164409589de00d203fc0950aba01fa04ac13901ce04fc0768651012e1cac04a4097812e04e4073813f01da194402d86e30bba319209cc129027234a401a41398aba039c53480af01c21f6c07686511179039e0738139027e03b404b861923d5039e2f480af027e1e4c0a1841b021a03843f087350aba051407380b59eaa00d417e80b50025051604b8a49094e02d47aa8034828700a4057413f8fb20384057413981da02bc04b80e114ae18643ec4129821a0192076c12901c21f64152806f00ca03b434b86790b162c1c32c8115171e04fc25681390d8a419c0e482bd0be6106c0848ab70cfe0e3401a8e811eaa290a09cc0ed160e19e409f84ad0b1604a407087d9054a01bc32c877f0f4e1a6409c82bd045a0424088867f089e00d4212869307c104fe0188b4f197104e62c581c9109a1a745214129825228ea076c55d00ca043407681339022046c1bb412f858233e41998abe8257178c2b44129858202ba093c32d0151048e350869f0d22369c50d818c81bb037459c408fa3f208bc04740e98852140c1df40dd834625e206ac7af006902ae0ea8b6a809f048c023cb2b007f19e44e1812701c201bc3ec87a70f7a013c592803f002645dc3a38b0b15860a9450680dd006a011c52d80e90482026c06a8b2913523ed447480aa808f1e9c0e68d01008e00ca06ec4fd1a36037452d403f809e00fc592412782662c94027c679141a049c0058a9905be17ac7d2804f0065049e33c89c321d245dc8dc8a5b00de016c09391c30bc247045944127a372296c1778ac2807f270c2ae812710222834086803f0392421458587d90bc6011c833803282473dfc1b6403f80de00fa023c7930f4e048c42680471651049e014807a808f011c59590850fae1fcc2f485510d22025c0578a5b054a19d4327842500d645dc261852714263984674803482471ef43d386530b52169c0548b2b0cda2eec023801300b62ca42ee8bd70dc62c2c20d87a90be617f42e0838d156e0812032c02900c904868828f1e821b106c28d40db8c920afa05fc51100690196032807b815e32d2038c52f006b00d47bf81f305fa0c045448f7f006900ee0d1816e806b043401a800b007647046558ab2807704340578035821a1964091812100763c94086803502dd00ee0918121021a01ec01d807101b602fa01dc12302421784086807b158a2bbc17990e900750486090812682470484091812794ba0bf45254123821a048c8e08097017d048e59882fd15e50486090832500f50486090807b210e00a2090c12123722bbc086806f02420a9407087d915ba04545714121a37201ec086806f00520bf45969087021a24d400988b31619047e0148170821b2ccc0d1807282030cc405440f78be248ac20d8ecb21b62dfc2a589d304862b2205fc0bf15dd019e5fd827d00cd01ee07b807b0346235207bc9c5033a24d2038c5b301b20bbc03840bf85fa2cb201ac5dd017e03dc08080350346271201ac5b301b2196433e87d90f4e21340e485dd0f7a03a44088a0f05da00d2080c5b301b2196433e87d90f4e21340e48c6703322044080833303462c32080c1a3002503de2d9800b0cb2036433e87d90f4e21340e482a50bba1dfc07b819910220af40848add01fe2b8a07bc5b30cb2036433e87d90f4e)))) (q (q (ReplayFast.packedGroup 6 0x37600980390caa037407440f58a4202e2075c0eb01db00c401f40eb80ca03ac2b6800281d7146417680390a2e004c05c80db066601cc2548781071a0e4c41e802e81c301cc07081a3007d03861728a7481b701d403d806f0b3a02e428c851701be150c06d804a81bf00c401c40dd895201ca06dc0f500e5030e06280cb018502ae0558ae081b301d4001859d0029035e4f8859d156102d600280b508b902a637087910d5a3b7c330838d107a01d2031c063015103562d180a881a716a4054403589e200d2068c3a90069033e1d58034819b05a401a40cb8a5200d2062c52b006902e62898034816b143c01a40b1887600d2057c6930069029e2f181868113106404440a1892e0282048c0490121006600c826e814b13f44d940a18a0607d204dc4970d05026601480568087038c79f8b7d0f8a010c4de409783662df41ef408f881e02a2044c6110c4d02160b58034805f00c40174081833a01ca001c00301b900de001803680ff000c0624073800601ca03dc003029101d60018af880df000c266406b80062412033c0031375019600186cc80c3000c536405780062a42025c00314f501060018a7c807f000c566403980062c52017c003167d00b60018aa2804f000c53240178006273200ac003142d002e28284a901d5001621a80348007005c8dc8015002e002c0028679005e218c0168bd30fb21dfc00180350072009c79781091816356401f4039800a00bc4318bd30fb21e4c0168015002e05dc00581db03aa012c5638305060e00fc0408a9c80072f4c3ec87930efe000c352801517aa14842148109024100be00a8325002d00b60028cca8007005400b800b0bde14bc01a86911e622bc400280030fb2012c3bf8b0f0026336441b4003802a005c00585ef0d222bc4001802d000a19e45e38b7117a5009e2f7852f0a262c1427a802596a6023a00bc01700f6015c00bc00b238200140178017000a005400585e910c60094032841b01c21f8439a87d90f2602d2012c0050b5e005c07087d90ca2016c37187a3004a179c0d18a5e804b00140d18b0e802f04a40058015238204ca00ac015002e00140128075037d009600b81990112002a00bc015000a019407b89c6802b00148dc89c680070ed415280030576002a001c00b0bde00942a886750d22193c21280e1002a000c013805b0072154433a86910c9e110c0308017138100e63eb87f30fb21e4c002803516ee13541c690451731009e2a886750d2201ac32740038016009400a85510cea1a44327842501c21f5c3f987d90f260014030806b012e016c01a8b7709aa0e348228002804b2d5c00540178482076c0cc40158016182c86d8106801700542f8800b002a46e400b84f9004a009c28691b90b16290c5c790e90a2600e4583402789061222012d1b900ca146407b4017802a46e4032802701ee009c00a90fd03b200948dc80170b1646e4005850d00de1222013c00b054a005487e81d9004a46e4020806720da195c3e28acf032202c401382b505b1019e0338041002a43f4032810f084204446378ff30c56040c0c84067808200548dc90fd004a028408780670222001a020c01521fa019420a87c5008101be33c803080833b040324015802a00144e3401580ca01bc843807f00de00140168015005f2aa456340158016038401787df0e421f643de87930efe0d5c33c800502ee036417e8b37112a2c3c32c85df10220a940098cd900823cbc1688305006a00fc0848111134e1f0c768844f166a150419a8329085617fc81d85470b0607a444d8014805f0014017407f80de0c9402d806f0bea0754005809300fe021401a81db020a0a9434980e10fc21cd433c8099081a106c29f851d2302290433b8c22813301bc2fa81d5070a024e3e28a5104c9021607087d90f261dfc03f8325010a068c020c4fb000a004c59b804121ea2c3a042c00501a101fe002849502b23da4431406f8016019400280e10fb201fc08685af00dd01fe03f80e10fb20014328805b0b5e1b8a03fc005014e068c5df406f800a194453486e3005f141452682fd161d00b6017802d237243a44548065021a43a461a8c710e7a47040b7819d130d00b6016802f800a00ec508402d80b646e401789fb13ba129c037802d0bc24704501406f805e46e44ee82f313ed00be8dc8bd9005d00e687a8034805f196402d8c7118aa46e48e0803b13bd00b663891c2802f016c0528016804b078487e400580fe00bc01280050c9a00b41338198805b0094192807e800b02bc00285e3004a00bc03f855d00de038400d87d90f4e0a9404281990392159461f8541012600b433a8039133d024e01280050bc601bc07087d90f4e02140178199039215942a08c3f054a263c350864f0cea1f9a042c5171022263c8f44039834e193a002c093004a00bc03f808514c2107c01c8b0b162242143eb87f30a4620b48f385fd162617540898881006a43140668004810b00bc042809385fa00bc012807f033e0c944d7403980de02ba012c0af01c21f6c3288039004a024c2f1805b18821b0a049c025002600bc01c819f139d009601c802500de03843ec87a7039200bc0958093033e233a049c02f004a01bc07087d90f4e072401c812b010b0a844df403980de03843ec87a7004a072401c812b109a00bc0428b130346255a042c02500fe076c0ea80390096) (q (ReplayFast.packedGroup 6 0x4c05280111a6a1a1400184d300521bdc05c86a90be60124541803119690046001805b005201040d181470212004c052819d0012465400886f700c61dfc05c879d0a7e1474291836d097602c40518e148023000c0848029232a33e40318c9b06da12ec1c540098006010401e81b3001a1ec403e80b320e60ad408480290346067400980a5232a1bdc05c818d0022480410181fd04c219b47bb8ca709d202c40048c4b06da08542918eb68023003483982b5006e05fc72f820f1c85001e0208003003a0004014805b19f2007c00384bb06da101c2fe803518c6164400886aa806b00fc003c0030052000400385230069001e0018029000206cc00f8df302161bdc00387fb0d56198429f879f0f361d643f986b1024a3c1401486ab06da005421384790406062a01fc0030052007c00084bb06da41e4203401d805200fc0209195003e007469c8d351a1208541078ce319ee34741458d3b188e1abc2dd8d36803b00740a68de2803b018c10c8213041a000c0148f071cbe3a346fa84bb1f0204f400e403f807e0106014800e807f00a402d803f19f2000c014801f170e00340ce86f7192a062405c85190a4202943ca87dd1506053415e81271a6a12ec04e403f988e00f6014801e807345240014037806e3a3410b821519ee41cc0bf4037841608241038d3920e63ae201ad14906d900c61998d1e805b006c016402f8006006c25e802d823e0032015c003001a05f401040299efe000a013c00304063fbc3248eae801b000c7bf80030092000c014800d000232d48ca8027003633e400f810100c63442013c575004e0036001800d0056000c6f39143003e0ae4154813b02823822006c00322860db465a8109001a260408d801f00b633e424d8c0b084e1df43c887890e1a00b474f81a314fe148c17182eb03e23b6c82688dd0ec606040c180cd02b62b5c54185db07c500b6001802b803200a681c86aa801b2604001919524020034084914306da32d408b811b003e327c458805100b633e424d8c9b0392095c0db8173084e1e1c155870500ba3cfc04981550262038c2f681a3058a3aac54a820f014d009e0008029232a33cc00f80631a2500064b080031fb200a408f807708c63ec403c8adb24be006c33780b3057a1934552920f003e33e437b8ca702160002012c02123e6448422e402180061a9406080030d4e1a9401086310d0e18fc1f48f4f0711008600186a50d1e006c08f8043070d006665a859d2329005e024800380e6068c04c807f0005005605e8f64800703b403d8073002a008400b80030082016c29082fd0026011401c80dd0666038200ac021002e000c00a804a802f29e42b6801901d600a200ac0570052005c00a802105fa00e420d80d100be01ea00bc0150042009408080310072106c60a8081002d009602b8015004200a4012806705da421c01c4025854a195402d80410d3600dc39681c90059005601085f500820ee428480150172019c00c80030666009401b81c900ae0a9405582bc804b008400a83b90032000c06d83330082142405c806707f21c7c352883d071a0f2c206808c803307746578026802b008400c802f002a2fcc001401585fa0ccc2ae8019005e00842fa80af0d52010400a8057005601d406c82cf00b21eb4033872d0d82011c01a8024805720f45af8675200d006628483b9004216cc013800306660bf400c81c903aa076c5eb87e5009a1e943d680670fe61cb402b80b1015e0a9433b80730952114c08480f50056237c7f080752116025200cc02105fa0ee42d98027000602bc01f80d9007a1f9402680670162006402b82a505a20f8201fc3b90b66009c001854500ae0a9415e8073021212a45ff403d80420bf400a83b90b66009c001833301b2082c10a821700ae02bc2fa82a5156a0b4415e8073007a12a46788d051a4207e40fd920b053e130c0618068805b0af403981090952114a013c5f501890086018802d00ca17cc020802700261954030800300b61a6c37087310e2e31bc03a8661004200bc2a586ad019100860108225007d018603d802d00ca01ac01780610106009c01f82250be6146402d802f0e460e341f2406b8026195400a8027005a01942f9804100b6064c03a883d0aa202a406840618a8a009c00a81cd002600b42f98041007e0894129873b0e6e1d5438b8c0d0b8a32f4080838d0bfa106c0dd925a805b01ec01682c100ad00b60168655009500b6032805b009603b4020869b0e621cb4371878b01e60bf4016807300720104074806f00c212a426b80af010a01ac001800b839a002a035caed21f90186039804f22ee198c2138c9b0282148c23d404180d602440208060810b021405640c583ae07742b68ae10c0100d633b80b1054a076c4448111010a2eaa012c0b1006a032c0628024806b02e404a8035019e0334012409180d6037c2f185df00062fcc017406b80ae00a403580030bca0244079c031004d024620d8c1500f501ae8e0802f0bc20244075802914f201aa075d1b901ed0246048851901e503260688be10a9617641448c6b0ae1028e5c38034809b004c027806d007100de051802e8037032400d82df009a260200dc01b006e2ecc0144037806e006e01487670866006c33b80eb023a01ec32387cd0ddd03d604282ac81d7230c0144041a3820102074c0b90a32145c07580f50062) (ReplayFast.packedGroup 5 0xd601491f3029a377a016c001002a00e401783010026010402740258076000401c80150026101c0274023800200a400a8ce1199247c4011802d070d006601480250025001601480050031007e01489390602245200cc0170002006401a80450096004c00f804e8097068c0224049802e007e014801e808b006401fc001002e00bc01a803f00260124027403f800200d4022803e80930104023c0290015011601780170052002c02080438602243a020c00122fa026a01fc029004b0c04012402d8076000400b80350026013c014816f003f002c2034019803200dc018803d0d55006600b80370062006469f4001802e00040149195196a007c01f80d300c6348a007c02900590016002800e807f00140214007800a001a006c00d011100be002805a805b001467c4013800a004a015c00512bd0096002890c80430014555401b9fc20462008c00500260c0455540058052006c01680110042009457b800508b50096012801b004f148c1b64025803600b4008801f004a0db42508e19034602ec072400b802a1aac0058301007a00bc65a805b0bfa28e4006800b0d5e466c045802b0c5200fc14e90a3004d00fe0068045010d00ae009803d092a00342f985f5025e2afc65381cd181a01b43d6804f0e6a00fc047853e80172b7c20585fd002a1cfc01e802f00b6125451c8653001a1abc00f8cf900562a842ee800b0c520104313400b8be617d45418a3b0015010653f801f001a1034311853f033a1eac3ce89a305ca1e4c3d780708057068c00f400b801628f200ac029009617f40238041007200540248017001a1a442f486a9195a0bf400c8c11003e2a0c0158543094203c4542404b8bfe005444f8048808f012400a85ff113e17f400685750bd2011c91b804a80930054024802913d5012e3578e968093005433085750bfa00a48cb89090bd2003400b8627246e2a7420680030ca6150c2ce8a7f009600fc020804f00922fb454a84a10a0a2d1c17090508097018c02940158bfe0b0418080150002466c06a86af003e022c03180471a81005618085ff013e0c0401c804f002e003416085fd0d2217a4313840d002a308427c86af0032007c0248150802b0b042fe800d0bd215d491b8039002e021c357919b003200540f68e948093013c21684270026004405a91f300923bec2348e12809311cc2338e1a804f00740138590808733e40808cb48007010c001404782be000a022d0d3000501063d48002807f0494001403d8b7e000a01bcf6f000500d625d8002806319c4001401d8cda000a008c4bd00050036359800280130ad40064007800e00f400180090082003408481a3033a))) (q (ReplayFast.packedGroup 3 0xce43bf8759181603bc8de819f016d0046000800f0952125c01c80c6801700a4008800b002e244a005c0170015004600880172179001600981a30009004e00080050072004c024804e800b001401f803c8023005c014800b8022000401c80098092039a002c001000a002401c80330092002a00cc017008d002e0d180128013005c0008005007200cc0158009007e002c0188036800b000400a8005003200e40638009805e0102002c001002e00a40168039004a00142ce80d700920082002c001000a008c01c8029001247cc663814d0052009c6fc4009800a009401a820906fa00246504035800200e401a81471c05) (q (ReplayFast.packedGroup 2 0x3f2000c0010072039c0634003800200e40078009000a000401c80290016003c003804f0032007c05081b3066624bc4ad8002800f000401c8029000e010a001c005000200f422f801d000617cc8b08097001a1a8400d80be800f0014001800700320044005800f005e198c29184271502028483e87f70ff2) (ReplayFast.packedGroup 1 0x7800b0052004400180150cc200040248523084e2a040b7907d0fee1fe42ce877f0eb21d6c60580550cd2161448481eb034a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35415 : (runProg 6 (evenMask 217) (s35415,get4 s35415 0) p35415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 46] [57] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h31 h48 h63 h64 h69 h76 h84 h90 h93 h94 h96 h98 h99 h112 h116 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u15 := (R u31 (R u16 (R u7 Z713 7) 16) 31)
  have u80 := (R u16 Z758 16)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35415 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3903 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z967 u84 84),(R (R Z5109 u84 84) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2012 71),Z6216,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2837,Z7224,Z2837,Z2837⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4425 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5419 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2219,(R Z6632 u99 99),Z2219,Z2219⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z7610 u98 98) u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4778 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5592 u96 96),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u62 Z2358 62),(R Z6822 u99 99),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3430,(R (R Z7832 u99 99) u116 116),Z3430,Z3430⟩⟩,⟨⟨Z683,(R Z4906 u84 84),Z683,Z683⟩,⟨(R (R (R Z1865 u98 98) u99 99) u116 116),Z5855,(R (R (R Z1865 u98 98) u99 99) u116 116),(R (R (R Z1865 u98 98) u99 99) u116 116)⟩,⟨Z2632,Z6929,Z2632,Z2632⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4018 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R Z5136 u84 84),Z1023,Z1023⟩,⟨(R u120 Z2075 120),Z6352,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 Z2914 120),(R Z7318 u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4455 u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5439 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u48 Z2249 48),Z6708,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u126 Z3198 126),(R Z7676 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z493,(R (R Z4817 u76 76) u93 93),Z493,Z493⟩,⟨(R u65 Z1703 65),(R Z5615 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z6859 u98 98),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3503⟩,⟨⟨(R u48 (R u16 Z776 16) 48),(R Z4952 u93 93),(R u48 (R u16 Z776 16) 48),(R u48 (R u16 Z776 16) 48)⟩,⟨Z1899,Z5968,Z1899,Z1899⟩,⟨Z2675,Z6988,Z2675,Z2675⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4135 u84 84) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,Z5216,Z1077,Z1077⟩,⟨(R u121 Z2126 121),Z6432,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2957 121),(R Z7494 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4702,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1341,(R (R Z5511 u93 93) u96 96),Z1341,Z1341⟩,⟨(R (R Z2290 u76 76) u112 112),Z6745,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3326,(R (R (R Z7741 u28 28) u98 98) u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u16 Z547 16),(R Z4839 u76 76),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1767,Z5653,Z1767,Z1767⟩,⟨Z2507,(R Z6881 u116 116),Z2507,Z2507⟩,Z3547⟩,⟨⟨(R u65 Z853 65),(R Z4981 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,Z6040,Z1931,Z1931⟩,⟨(R Z2740 u61 61),Z7035,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3806⟩⟩,⟨⟨⟨Z158,(R Z4315 u93 93),Z158,Z158⟩,⟨(R Z1123 u94 94),(R Z5242 u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2187 u98 98) u122 122),(R Z6508 u99 99),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7562 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4754 u76 76) u84 84) u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u31 Z1448 31),(R Z5538 u93 93),(R u31 Z1448 31),(R u31 Z1448 31)⟩,⟨Z2325,(R Z6799 u99 99),Z2325,Z2325⟩,⟨Z3382,(R (R Z7799 u98 98) u99 99),Z3382,Z3382⟩⟩,⟨⟨(R Z621 u15 15),(R Z4864 u76 76),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1823,Z5739,Z1823,Z1823⟩,⟨Z2576,Z6900,Z2576,Z2576⟩,Z3647⟩,⟨⟨(R u90 Z910 90),(R Z5067 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1973 u98 98),Z6128,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u62 Z2781 62),Z7107,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3975 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z973,(R (R Z5116 u84 84) u96 96),Z973,Z973⟩,⟨(R u71 Z2023 71),Z6240,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2848 u56 56),(R (R Z7255 u28 28) u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z269,(R Z4430 u96 96),Z269,Z269⟩,⟨(R u71 Z1171 71),(R Z5423 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2234,(R (R Z6648 u99 99) u116 116),Z2234,Z2234⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7621 u116 116),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z440,(R (R Z4800 u76 76) u96 96),Z440,Z440⟩,⟨(R u63 (R u31 Z1568 31) 63),(R Z5598 u96 96),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨(R u62 Z2365 62),Z6834,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3443,(R Z7848 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4911 u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1869 u99 99) u116 116),Z5890,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨Z2652,(R Z6957 u116 116),Z2652,Z2652⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4031 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1046,(R Z5146 u84 84),Z1046,Z1046⟩,⟨(R u57 Z2089 57),Z6380,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z7333 u28 28),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u7 Z310 7),Z4506,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5459,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u48 Z2255 48),Z6715,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7685 u116 116),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4822 u76 76) u93 93),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1717,(R Z5621 u96 96),Z1717,Z1717⟩,⟨Z2438,(R Z6864 u99 99),Z2438,Z2438⟩,Z3515⟩,⟨⟨Z811,Z4961,Z811,Z811⟩,⟨Z1905,Z5988,Z1905,Z1905⟩,⟨Z2682,(R (R Z7009 u98 98) u99 99),Z2682,Z2682⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4151 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,(R Z5225 u93 93),Z1082,Z1082⟩,⟨Z2145,Z6448,Z2145,Z2145⟩,⟨(R u121 Z2961 121),Z7507,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z4737 u76 76) u93 93),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1369,(R (R Z5516 u93 93) u96 96),Z1369,Z1369⟩,⟨Z2295,(R Z6756 u98 98),Z2295,Z2295⟩,⟨Z3351,(R (R Z7750 u28 28) u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u16 Z553 16),(R Z4844 u76 76),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨Z1779,Z5670,Z1779,Z1779⟩,⟨(R u121 Z2535 121),Z6887,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3609⟩,⟨⟨Z864,(R Z4986 u96 96),Z864,Z864⟩,⟨Z1942,(R Z6072 u98 98),Z1942,Z1942⟩,⟨Z2755,Z7050,Z2755,Z2755⟩,Z3824⟩⟩,⟨⟨⟨Z164,Z4362,Z164,Z164⟩,⟨(R Z1128 u94 94),Z5262,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2193,(R Z6528 u116 116),Z2193,Z2193⟩,⟨(R u57 Z3033 57),(R Z7578 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4758 u76 76) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u31 Z1459 31),(R Z5549 u93 93),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨Z2334,(R Z6804 u116 116),Z2334,Z2334⟩,⟨Z3388,(R (R Z7810 u98 98) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z629,(R Z4871 u76 76),Z629,Z629⟩,⟨Z1827,Z5748,Z1827,Z1827⟩,⟨Z2586,Z6911,Z2586,Z2586⟩,Z3663⟩,⟨⟨Z921,(R (R Z5088 u84 84) u93 93),Z921,Z921⟩,⟨Z1977,Z6157,Z1977,Z1977⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7148 u98 98),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3994 u76 76) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z980,(R (R Z5121 u84 84) u96 96),Z980,Z980⟩,⟨(R u48 Z2045 48),(R Z6256 u28 28),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u120 Z2857 120),(R Z7275 u99 99),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z288,(R Z4438 u96 96),Z288,Z288⟩,⟨Z1187,(R Z5429 u93 93),Z1187,Z1187⟩,⟨(R Z2240 u99 99),Z6664,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7627,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4805 u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u31 (R u16 Z1609 16) 31),(R Z5603 u96 96),(R u31 (R u16 Z1609 16) 31),(R u31 (R u16 Z1609 16) 31)⟩,⟨(R u126 Z2382 126),(R (R Z6840 u28 28) u98 98),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3469⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4919 u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1877,(R Z5926 u99 99),Z1877,Z1877⟩,⟨(R (R Z2662 u99 99) u116 116),Z6968,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4067 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1056,(R Z5160 u84 84),Z1056,Z1056⟩,⟨(R u57 Z2099 57),Z6400,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u120 (R Z2930 u116 116) 120),(R Z7341 u116 116),(R u120 (R Z2930 u116 116) 120),(R u120 (R Z2930 u116 116) 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4582,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u90 Z1317 90),Z5475,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u48 Z2260 48),(R Z6729 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7695 u28 28) u116 116),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z531,(R (R Z4828 u76 76) u96 96),Z531,Z531⟩,⟨Z1726,(R Z5628 u96 96),Z1726,Z1726⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z6868 u99 99),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3522⟩,⟨⟨(R u1 Z828 1),(R Z4969 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1920 u69 69),Z6008,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2692 u56 56),(R Z7021 u99 99),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4182 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1097,(R Z5231 u93 93),Z1097,Z1097⟩,⟨Z2161,(R Z6468 u99 99),Z2161,Z2161⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7517,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4741 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1381,(R Z5523 u93 93),Z1381,Z1381⟩,⟨Z2310,Z6761,Z2310,Z2310⟩,⟨Z3357,(R Z7759 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z561,(R Z4851 u76 76),Z561,Z561⟩,⟨Z1789,Z5696,Z1789,Z1789⟩,⟨(R u121 Z2544 121),(R Z6891 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3620⟩,⟨⟨(R Z885 u26 26),Z5006,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1952,Z6089,Z1952,Z1952⟩,⟨Z2764,(R Z7061 u99 99),Z2764,Z2764⟩,Z3835⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4383 u93 93),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5283,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2200,(R (R Z6564 u28 28) u116 116),Z2200,Z2200⟩,⟨(R u121 Z3048 121),(R (R Z7590 u28 28) u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4764 u76 76) u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u62 Z1510 62),(R Z5561 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2344,(R Z6810 u98 98),Z2344,Z2344⟩,⟨Z3415,(R (R Z7821 u99 99) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R Z4878 u76 76),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨Z1832,Z5774,Z1832,Z1832⟩,⟨(R (R Z2611 u98 98) u122 122),Z6919,(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,Z3672⟩,⟨⟨Z940,(R Z5093 u84 84),Z940,Z940⟩,⟨(R u7 Z1987 7),Z6180,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7158,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4002 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z989,(R Z5128 u84 84),Z989,Z989⟩,⟨(R u120 Z2062 120),Z6276,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u120 Z2907 120),Z7287,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z292,(R Z4447 u96 96),Z292,Z292⟩,⟨(R Z1206 u56 56),(R Z5434 u96 96),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2245,Z6680,Z2245,Z2245⟩,⟨(R u62 Z3193 62),Z7639,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z484,(R (R (R Z4813 u76 76) u93 93) u96 96),Z484,Z484⟩,⟨(R u1 Z1663 1),(R Z5609 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2394 126),(R (R Z6846 u28 28) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3488⟩,⟨⟨(R (R Z754 u80 80) u95 95),Z4926,(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,⟨Z1893,Z5950,Z1893,Z1893⟩,⟨Z2668,Z6976,Z2668,Z2668⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4114,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1073 u69 69) u93 93),(R Z5185 u84 84),(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,⟨(R u121 Z2119 121),(R Z6412 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7396,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),Z4614,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5495,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2271,(R Z6740 u98 98),Z2271,Z2271⟩,⟨Z3319,(R Z7725 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4833 u76 76) u96 96),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1732,(R Z5641 u96 96),Z1732,Z1732⟩,⟨(R u48 (R u16 Z2461 16) 48),(R Z6876 u116 116),(R u48 (R u16 Z2461 16) 48),(R u48 (R u16 Z2461 16) 48)⟩,Z3528⟩,⟨⟨(R u65 Z845 65),(R Z4975 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,(R Z6024 u116 116),Z1924,Z1924⟩,⟨Z2729,(R Z7029 u116 116),Z2729,Z2729⟩,Z3799⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4211,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,(R Z5237 u96 96),Z1105,Z1105⟩,⟨Z2175,Z6484,Z2175,Z2175⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7529 u28 28) u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4746 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1392 u95 95),(R Z5530 u93 93),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2319 u61 61),Z6793,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3375,(R (R Z7764 u28 28) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z606,(R Z4857 u76 76),Z606,Z606⟩,⟨Z1819,Z5709,Z1819,Z1819⟩,⟨(R u121 Z2551 121),Z6896,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3641⟩,⟨⟨(R u90 Z899 90),Z5049,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1965,Z6104,Z1965,Z1965⟩,⟨Z2770,Z7084,Z2770,Z2770⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4399 u93 93),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),Z5303,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2210,(R Z6616 u98 98),Z2210,Z2210⟩,⟨Z3071,(R Z7594 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),(R Z4773 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u31 Z1554 31),(R Z5579 u93 93),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2348,Z6814,Z2348,Z2348⟩,⟨Z3424,(R Z7827 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R u16 Z653 16),(R Z4892 u76 76),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1836,Z5791,Z1836,Z1836⟩,⟨Z2620,(R Z6925 u99 99),Z2620,Z2620⟩,Z3691⟩,⟨⟨Z958,(R (R Z5104 u84 84) u93 93),Z958,Z958⟩,⟨(R u7 Z1995 7),(R Z6196 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2816 126),(R Z7170 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3923 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z968 u84 84),(R (R Z5111 u84 84) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2013 71),Z6224,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 Z2839 63),(R Z7225 u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z247,(R Z4426 u96 96),Z247,Z247⟩,⟨(R u71 Z1161 71),(R Z5420 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2221,(R Z6636 u99 99),Z2221,Z2221⟩,⟨Z3107,(R Z7613 u99 99),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z430 65),(R Z4780 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u63 (R u31 Z1562 31) 63),(R Z5593 u96 96),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z6829 u28 28),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3437,Z7837,Z3437,Z3437⟩⟩,⟨⟨Z685,(R (R Z4907 u84 84) u93 93),Z685,Z685⟩,⟨(R (R Z1866 u98 98) u99 99),Z5858,(R (R Z1866 u98 98) u99 99),(R (R Z1866 u98 98) u99 99)⟩,⟨Z2634,Z6931,Z2634,Z2634⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4026 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1028,(R Z5138 u84 84),Z1028,Z1028⟩,⟨(R Z2078 u112 112),Z6356,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u120 Z2920 120),(R Z7322 u28 28),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4462 u96 96),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u57 Z1250 57),(R Z5441 u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2252,(R Z6712 u116 116),Z2252,Z2252⟩,⟨(R u126 Z3201 126),Z7681,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z503,(R (R Z4818 u76 76) u93 93),Z503,Z503⟩,⟨(R u65 Z1704 65),(R Z5617 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 (R u48 Z2407 48) 63),(R (R Z6861 u98 98) u116 116),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3505⟩,⟨⟨(R u48 (R u16 Z777 16) 48),(R Z4953 u96 96),(R u48 (R u16 Z777 16) 48),(R u48 (R u16 Z777 16) 48)⟩,⟨Z1900,Z5976,Z1900,Z1900⟩,⟨Z2676,(R Z6990 u116 116),Z2676,Z2676⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4138 u84 84) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1078,Z5218,Z1078,Z1078⟩,⟨(R u121 Z2128 121),Z6437,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2958 121),Z7496,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4733 u76 76) u84 84),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u31 Z1352 31),(R (R Z5512 u93 93) u96 96),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6746 u116 116),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3327,(R (R Z7744 u28 28) u98 98),Z3327,Z3327⟩⟩,⟨⟨Z548,(R Z4840 u76 76),Z548,Z548⟩,⟨Z1770,Z5661,Z1770,Z1770⟩,⟨(R u57 Z2509 57),(R Z6883 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3548⟩,⟨⟨(R u65 Z854 65),(R Z4982 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1935,Z6052,Z1935,Z1935⟩,⟨(R Z2741 u61 61),Z7042,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3818⟩⟩,⟨⟨⟨Z161,(R Z4318 u96 96),Z161,Z161⟩,⟨(R Z1124 u94 94),(R Z5243 u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2188 u98 98) u122 122),Z6512,(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7564 u116 116),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4755 u76 76) u84 84) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u31 Z1449 31),(R Z5543 u93 93),(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨Z2328,Z6801,Z2328,Z2328⟩,⟨Z3384,(R (R Z7800 u98 98) u99 99),Z3384,Z3384⟩⟩,⟨⟨(R Z623 u15 15),(R Z4866 u76 76),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1824,Z5741,Z1824,Z1824⟩,⟨Z2581,Z6901,Z2581,Z2581⟩,Z3649⟩,⟨⟨(R Z913 u84 84),(R Z5068 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1974,(R Z6144 u99 99),Z1974,Z1974⟩,⟨(R u62 Z2789 62),Z7123,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3978 u76 76) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z974,(R (R Z5117 u84 84) u96 96),Z974,Z974⟩,⟨(R Z2024 u99 99),Z6244,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u120 Z2852 120),(R (R Z7265 u98 98) u99 99),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z270,(R Z4431 u96 96),Z270,Z270⟩,⟨(R u71 Z1174 71),(R Z5425 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2236 u99 99),(R Z6652 u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R Z3120 u122 122),Z7623,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z453,(R Z4802 u76 76),Z453,Z453⟩,⟨(R u63 (R u31 Z1571 31) 63),(R Z5599 u96 96),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R u62 Z2367 62),Z6835,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3445,(R Z7849 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4912 u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R Z1870 u98 98) u116 116),Z5898,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨Z2657,Z6960,Z2657,Z2657⟩,Z3718⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4035 u76 76),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1047,(R Z5148 u84 84),Z1047,Z1047⟩,⟨(R u57 Z2093 57),Z6384,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u120 (R Z2927 u116 116) 120),(R Z7335 u98 98),(R u120 (R Z2927 u116 116) 120),(R u120 (R Z2927 u116 116) 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4523,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1276 121),Z5467,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2257,Z6718,Z2257,Z2257⟩,⟨(R u63 (R u31 Z3229 31) 63),(R Z7692 u28 28),(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨Z517,(R (R Z4824 u76 76) u93 93),Z517,Z517⟩,⟨Z1718,(R Z5623 u96 96),Z1718,Z1718⟩,⟨Z2440,(R Z6865 u99 99),Z2440,Z2440⟩,Z3517⟩,⟨⟨(R u1 Z814 1),(R (R Z4966 u93 93) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1911,(R Z5992 u28 28),Z1911,Z1911⟩,⟨Z2686,(R Z7016 u99 99),Z2686,Z2686⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4154 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1086,(R Z5227 u93 93),Z1086,Z1086⟩,⟨Z2151,Z6452,Z2151,Z2151⟩,⟨(R u121 Z2962 121),Z7508,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4738 u76 76) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1370,(R (R Z5517 u93 93) u96 96),Z1370,Z1370⟩,⟨Z2297,(R Z6757 u99 99),Z2297,Z2297⟩,⟨Z3352,(R (R Z7751 u28 28) u99 99),Z3352,Z3352⟩⟩,⟨⟨Z555,(R Z4847 u76 76),Z555,Z555⟩,⟨Z1782,Z5678,Z1782,Z1782⟩,⟨(R u121 Z2538 121),Z6888,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3610⟩,⟨⟨Z868,(R Z4987 u96 96),Z868,Z868⟩,⟨Z1945,(R Z6076 u99 99),Z1945,Z1945⟩,⟨Z2757,(R Z7051 u116 116),Z2757,Z2757⟩,Z3825⟩⟩,⟨⟨⟨Z165,(R (R Z4370 u93 93) u96 96),Z165,Z165⟩,⟨Z1129,Z5264,Z1129,Z1129⟩,⟨Z2194,Z6532,Z2194,Z2194⟩,⟨(R u57 Z3034 57),Z7583,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4760 u76 76) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u31 Z1461 31),(R Z5551 u93 93),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2336,Z6805,Z2336,Z2336⟩,⟨Z3390,(R (R Z7813 u98 98) u116 116),Z3390,Z3390⟩⟩,⟨⟨Z632,(R Z4872 u76 76),Z632,Z632⟩,⟨Z1828,Z5759,Z1828,Z1828⟩,⟨(R (R (R Z2607 u98 98) u116 116) u122 122),Z6914,(R (R (R Z2607 u98 98) u116 116) u122 122),(R (R (R Z2607 u98 98) u116 116) u122 122)⟩,Z3665⟩,⟨⟨Z924,(R (R Z5089 u84 84) u96 96),Z924,Z924⟩,⟨(R u7 Z1981 7),Z6160,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2803 126),(R Z7153 u99 99),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3995 u76 76) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z982,(R (R Z5122 u84 84) u96 96),Z982,Z982⟩,⟨(R Z2053 u56 56),(R Z6264 u98 98),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 Z2858 120),(R (R Z7276 u99 99) u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z289,(R Z4439 u96 96),Z289,Z289⟩,⟨Z1193,(R Z5431 u96 96),Z1193,Z1193⟩,⟨(R Z2241 u99 99),(R Z6668 u116 116),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7628 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z473,(R Z4807 u76 76),Z473,Z473⟩,⟨(R u31 (R u16 Z1614 16) 31),(R Z5604 u96 96),(R u31 (R u16 Z1614 16) 31),(R u31 (R u16 Z1614 16) 31)⟩,⟨(R u126 Z2384 126),(R (R Z6841 u28 28) u99 99),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3470⟩,⟨⟨(R u71 Z742 71),(R Z4923 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1879,Z5930,Z1879,Z1879⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6969 u116 116),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4070 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1062,(R Z5163 u84 84),Z1062,Z1062⟩,⟨(R u121 Z2112 121),Z6404,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2939 57),(R Z7356 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4590,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u90 Z1322 90),Z5482,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u48 Z2261 48),Z6732,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z7710 u98 98) u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z535,(R (R Z4829 u76 76) u96 96),Z535,Z535⟩,⟨Z1729,(R Z5630 u96 96),Z1729,Z1729⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6872 u116 116),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3524⟩,⟨⟨(R u1 Z830 1),(R Z4970 u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1921 u69 69),Z6012,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2719,Z7022,Z2719,Z2719⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4199 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1101,(R Z5233 u93 93),Z1101,Z1101⟩,⟨Z2162,Z6472,Z2162,Z2162⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7518,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4742 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1388 u95 95),(R Z5524 u93 93),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2313,(R Z6762 u116 116),Z2313,Z2313⟩,⟨Z3359,(R Z7760 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u16 Z564 16),(R Z4853 u76 76),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨Z1790,Z5700,Z1790,Z1790⟩,⟨(R u121 Z2547 121),(R Z6893 u98 98),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3632⟩,⟨⟨(R Z889 u26 26),Z5007,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1953,Z6092,Z1953,Z1953⟩,⟨Z2766,Z7063,Z2766,Z2766⟩,Z3840⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4387 u93 93),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1139 7),Z5287,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2204,(R (R Z6604 u98 98) u99 99),Z2204,Z2204⟩,⟨(R u121 Z3058 121),(R Z7591 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4769 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u62 Z1515 62),(R Z5562 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2345,(R Z6811 u99 99),Z2345,Z2345⟩,⟨Z3417,(R Z7823 u99 99),Z3417,Z3417⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z4881 u76 76),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1833,Z5777,Z1833,Z1833⟩,⟨(R (R (R Z2612 u98 98) u116 116) u122 122),Z6920,(R (R (R Z2612 u98 98) u116 116) u122 122),(R (R (R Z2612 u98 98) u116 116) u122 122)⟩,Z3675⟩,⟨⟨Z941,(R Z5094 u84 84),Z941,Z941⟩,⟨(R u7 Z1990 7),Z6184,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7163,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4006 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z992 u28 28),(R Z5129 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u120 Z2068 120),Z6284,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2908 120),(R Z7288 u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z293,(R Z4450 u96 96),Z293,Z293⟩,⟨(R Z1207 u56 56),(R Z5435 u96 96),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2246,(R Z6684 u116 116),Z2246,Z2246⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7641 u116 116),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4814 u76 76) u93 93),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u1 Z1666 1),(R Z5611 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2396 u112 112),(R Z6847 u28 28),(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3498⟩,⟨⟨(R u16 Z770 16),Z4931,(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z1894,Z5956,Z1894,Z1894⟩,⟨Z2669,Z6978,Z2669,Z2669⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4130 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1074 u69 69) u93 93),(R Z5208 u93 93),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R u121 Z2121 121),(R Z6420 u98 98),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2954 121),Z7490,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4627,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5499,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2276,(R Z6741 u99 99),Z2276,Z2276⟩,⟨Z3321,Z7727,Z3321,Z3321⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4834 u76 76) u96 96),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1734,(R Z5643 u96 96),Z1734,Z1734⟩,⟨(R u48 (R u16 Z2463 16) 48),Z6877,(R u48 (R u16 Z2463 16) 48),(R u48 (R u16 Z2463 16) 48)⟩,Z3530⟩,⟨⟨(R u65 Z847 65),(R Z4977 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1925,Z6028,Z1925,Z1925⟩,⟨Z2731,Z7031,Z2731,Z2731⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4215,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R Z5238 u96 96),Z1108,Z1108⟩,⟨(R (R Z2183 u98 98) u122 122),(R Z6488 u116 116),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,⟨(R u57 Z3020 57),(R Z7547 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4747 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1393 u95 95),(R Z5532 u93 93),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2320 u61 61),Z6795,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3376,(R (R Z7766 u28 28) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z609,(R Z4859 u76 76),Z609,Z609⟩,⟨Z1820,Z5711,Z1820,Z1820⟩,⟨Z2556,Z6897,Z2556,Z2556⟩,Z3642⟩,⟨⟨(R u90 Z907 90),(R Z5058 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1966,Z6108,Z1966,Z1966⟩,⟨Z2772,Z7096,Z2772,Z2772⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4402 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5305,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2212,(R Z6617 u98 98),Z2212,Z2212⟩,⟨(R Z3092 u64 64),(R (R Z7595 u28 28) u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4774 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u31 Z1555 31),(R Z5587 u96 96),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6815,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3425,(R (R Z7828 u99 99) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u16 Z654 16),(R Z4894 u76 76),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1837,Z5794,Z1837,Z1837⟩,⟨Z2623,Z6926,Z2623,Z2623⟩,Z3696⟩,⟨⟨Z961,(R (R Z5105 u84 84) u93 93),Z961,Z961⟩,⟨(R u7 Z1996 7),(R Z6204 u98 98),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2818 126),(R Z7213 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3955,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z969,(R (R Z5113 u84 84) u93 93),Z969,Z969⟩,⟨(R u71 Z2018 71),(R Z6228 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 Z2842 63),(R Z7246 u116 116),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z267,(R Z4427 u96 96),Z267,Z267⟩,⟨(R u71 Z1165 71),(R Z5421 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2222,(R Z6640 u99 99),Z2222,Z2222⟩,⟨Z3116,(R Z7615 u99 99),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z431 65),(R Z4782 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u31 Z1564 31),(R Z5594 u96 96),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u62 (R u48 Z2362 48) 62),(R Z6831 u98 98),(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3439,Z7843,Z3439,Z3439⟩⟩,⟨⟨Z687,(R (R Z4908 u84 84) u96 96),Z687,Z687⟩,⟨(R (R (R Z1867 u98 98) u99 99) u116 116),Z5874,(R (R (R Z1867 u98 98) u99 99) u116 116),(R (R (R Z1867 u98 98) u99 99) u116 116)⟩,⟨Z2635,Z6954,Z2635,Z2635⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4027 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,(R Z5139 u84 84),Z1032,Z1032⟩,⟨Z2083,Z6360,Z2083,Z2083⟩,⟨(R u120 Z2924 120),Z7329,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4463 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5449,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u48 Z2253 48),Z6713,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u126 Z3202 126),Z7682,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z509,(R (R Z4820 u76 76) u93 93),Z509,Z509⟩,⟨(R (R Z1706 u98 98) u99 99),(R Z5619 u96 96),(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z6862 u98 98),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3506⟩,⟨⟨(R u48 (R u16 Z778 16) 48),Z4955,(R u48 (R u16 Z778 16) 48),(R u48 (R u16 Z778 16) 48)⟩,⟨Z1902,Z5980,Z1902,Z1902⟩,⟨Z2680,(R Z6995 u28 28),Z2680,Z2680⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4142 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1079,(R (R Z5222 u93 93) u96 96),Z1079,Z1079⟩,⟨Z2131,Z6440,Z2131,Z2131⟩,⟨(R u121 Z2959 121),Z7498,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z334,(R Z4734 u76 76),Z334,Z334⟩,⟨(R u31 Z1358 31),(R (R Z5513 u93 93) u96 96),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6751,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3328,(R (R (R Z7746 u28 28) u98 98) u116 116),Z3328,Z3328⟩⟩,⟨⟨Z550,(R Z4841 u76 76),Z550,Z550⟩,⟨Z1771,Z5663,Z1771,Z1771⟩,⟨(R u57 Z2512 57),Z6884,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3550⟩,⟨⟨(R u65 Z856 65),(R Z4983 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1936,Z6056,Z1936,Z1936⟩,⟨(R Z2744 u61 61),Z7048,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3820⟩⟩,⟨⟨⟨Z162,(R Z4319 u96 96),Z162,Z162⟩,⟨(R Z1126 u94 94),(R Z5245 u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2189,Z6516,Z2189,Z2189⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7566 u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4756 u76 76) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u31 Z1450 31),(R Z5545 u93 93),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨Z2330,Z6802,Z2330,Z2330⟩,⟨Z3385,(R (R (R Z7801 u98 98) u99 99) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z625 u15 15),(R Z4868 u76 76),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1825,Z5743,Z1825,Z1825⟩,⟨Z2582,Z6904,Z2582,Z2582⟩,Z3651⟩,⟨⟨Z917,(R Z5069 u84 84),Z917,Z917⟩,⟨(R Z1975 u98 98),Z6148,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u62 Z2790 62),(R Z7126 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3983 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z976,(R (R Z5118 u84 84) u96 96),Z976,Z976⟩,⟨Z2030,Z6248,Z2030,Z2030⟩,⟨(R u120 Z2854 120),(R (R Z7270 u98 98) u116 116),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z285,(R Z4434 u96 96),Z285,Z285⟩,⟨(R Z1177 u95 95),(R Z5426 u93 93),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2237 u99 99),Z6656,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7625 u116 116),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4803 u76 76),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u31 (R Z1574 u15 15) 31),(R Z5600 u96 96),(R u31 (R Z1574 u15 15) 31),(R u31 (R Z1574 u15 15) 31)⟩,⟨(R u62 Z2368 62),(R Z6837 u116 116),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3446,(R Z7851 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4916 u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1871,Z5906,Z1871,Z1871⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6961 u28 28),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3719⟩⟩,⟨⟨⟨Z35,(R Z4042 u76 76),Z35,Z35⟩,⟨Z1049,(R Z5152 u84 84),Z1049,Z1049⟩,⟨(R u57 Z2095 57),Z6392,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 Z2928 120),Z7338,(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4559,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u121 Z1277 121),Z5468,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2258,Z6720,Z2258,Z2258⟩,⟨(R u63 (R u31 Z3230 31) 63),(R Z7693 u28 28),(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4826 u76 76) u96 96),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1723,(R Z5626 u96 96),Z1723,Z1723⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z6866 u99 99),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3519⟩,⟨⟨(R u1 Z817 1),(R Z4967 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1914,(R Z6000 u98 98),Z1914,Z1914⟩,⟨(R Z2689 u56 56),(R Z7019 u99 99),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3782⟩⟩,⟨⟨⟨Z88,(R Z4166 u84 84),Z88,Z88⟩,⟨Z1088,(R Z5229 u93 93),Z1088,Z1088⟩,⟨Z2157,(R Z6456 u28 28),Z2157,Z2157⟩,⟨(R u121 Z2963 121),(R Z7510 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4739 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1375,(R (R Z5519 u93 93) u96 96),Z1375,Z1375⟩,⟨Z2304,Z6759,Z2304,Z2304⟩,⟨Z3353,(R (R (R Z7752 u28 28) u99 99) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u16 Z557 16),(R Z4849 u76 76),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1787,Z5685,Z1787,Z1787⟩,⟨(R u121 Z2541 121),Z6889,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3611⟩,⟨⟨Z877,(R Z4989 u96 96),Z877,Z877⟩,⟨Z1949,Z6080,Z1949,Z1949⟩,⟨Z2758,Z7056,Z2758,Z2758⟩,Z3830⟩⟩,⟨⟨⟨Z166,(R (R Z4371 u93 93) u96 96),Z166,Z166⟩,⟨(R u7 Z1132 7),Z5266,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2196,(R Z6552 u28 28),Z2196,Z2196⟩,⟨(R u121 Z3046 121),(R Z7586 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4762 u76 76) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1504 62),(R Z5553 u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2339,Z6807,Z2339,Z2339⟩,⟨Z3412,(R (R Z7817 u98 98) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z4874 u76 76),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1830,Z5763,Z1830,Z1830⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6915 u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3668⟩,⟨⟨Z926,(R Z5091 u84 84),Z926,Z926⟩,⟨(R u7 Z1984 7),Z6168,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2806 126),(R Z7154 u99 99),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3998 u76 76) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z983,(R (R Z5123 u84 84) u96 96),Z983,Z983⟩,⟨Z2057,(R Z6268 u99 99),Z2057,Z2057⟩,⟨Z2863,Z7283,Z2863,Z2863⟩⟩,⟨⟨Z290,(R Z4445 u96 96),Z290,Z290⟩,⟨Z1203,(R Z5432 u96 96),Z1203,Z1203⟩,⟨Z2242,Z6672,Z2242,Z2242⟩,⟨(R u62 Z3191 62),(R Z7630 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4808 u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u16 Z1620 16),(R Z5606 u96 96),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u126 Z2391 126),(R Z6843 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3471⟩,⟨⟨(R u71 Z746 71),(R Z4924 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1885,Z5934,Z1885,Z1885⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6972 u28 28),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4071 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1070 u69 69) u93 93),(R Z5178 u84 84),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R u121 Z2115 121),Z6408,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2940 57),(R (R Z7360 u28 28) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4602,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u90 Z1328 90),Z5483,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2262,Z6735,Z2262,Z2262⟩,⟨Z3317,(R (R Z7716 u99 99) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z538,(R (R Z4830 u76 76) u96 96),Z538,Z538⟩,⟨Z1730,(R Z5638 u96 96),Z1730,Z1730⟩,⟨(R (R Z2452 u112 112) u127 127),Z6874,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3525⟩,⟨⟨(R u65 Z840 65),(R Z4971 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1922 u69 69),Z6016,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2722,Z7024,Z2722,Z2722⟩,Z3793⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4203 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1102,(R Z5235 u96 96),Z1102,Z1102⟩,⟨Z2166,Z6476,Z2166,Z2166⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7520 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4743 u76 76),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R Z1389 u95 95),(R Z5526 u93 93),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2316 u61 61),Z6767,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3372,(R (R Z7761 u28 28) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z570 u28 28),(R Z4854 u76 76),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1791,Z5703,Z1791,Z1791⟩,⟨(R u121 Z2548 121),(R Z6894 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3633⟩,⟨⟨(R u90 Z895 90),Z5031,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1954,(R Z6096 u116 116),Z1954,Z1954⟩,⟨Z2767,Z7064,Z2767,Z2767⟩,Z3854⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4390 u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1141 7),Z5299,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2206,(R Z6608 u98 98),Z2206,Z2206⟩,⟨(R u121 Z3059 121),(R Z7592 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4770 u76 76) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 Z1516 62),(R Z5572 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2346,Z6812,Z2346,Z2346⟩,⟨Z3420,(R (R Z7825 u99 99) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z4889 u76 76),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1834,Z5781,Z1834,Z1834⟩,⟨Z2613,(R Z6922 u28 28),Z2613,Z2613⟩,Z3689⟩,⟨⟨Z942,(R Z5097 u84 84),Z942,Z942⟩,⟨(R u7 Z1992 7),Z6188,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7165 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4010 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z995 u28 28),(R Z5132 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2069,(R Z6288 u116 116),Z2069,Z2069⟩,⟨(R u120 Z2912 120),(R Z7290 u116 116),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4451 u96 96),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u120 Z1212 120),(R Z5437 u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u48 Z2247 48),Z6688,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u126 Z3195 126),(R Z7648 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4815 u76 76) u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u1 Z1672 1),(R Z5612 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2401,(R (R Z6856 u98 98) u99 99),Z2401,Z2401⟩,Z3500⟩,⟨⟨(R u48 (R u16 Z771 16) 48),Z4932,(R u48 (R u16 Z771 16) 48),(R u48 (R u16 Z771 16) 48)⟩,⟨Z1895,Z5960,Z1895,Z1895⟩,⟨Z2670,Z6979,Z2670,Z2670⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4131 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1075 u69 69) u93 93),(R Z5209 u96 96),(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨(R u121 Z2123 121),(R Z6424 u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2955 121),(R Z7491 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4630,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5509 u93 93) u96 96),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2282,Z6743,Z2282,Z2282⟩,⟨Z3322,(R Z7728 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4836 u76 76) u96 96),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1735,(R Z5645 u96 96),Z1735,Z1735⟩,⟨(R u48 (R u16 Z2472 16) 48),Z6878,(R u48 (R u16 Z2472 16) 48),(R u48 (R u16 Z2472 16) 48)⟩,Z3545⟩,⟨⟨(R u65 Z849 65),(R Z4979 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,Z6032,Z1928,Z1928⟩,⟨Z2735,(R Z7032 u116 116),Z2735,Z2735⟩,Z3803⟩⟩,⟨⟨⟨Z141,Z4223,Z141,Z141⟩,⟨Z1109,(R Z5239 u96 96),Z1109,Z1109⟩,⟨(R Z2185 u122 122),Z6492,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3021 57),Z7557,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4749 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 Z1424 90),(R Z5534 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2321 u61 61),(R Z6796 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3378,(R (R Z7797 u98 98) u99 99),Z3378,Z3378⟩⟩,⟨⟨Z618,(R Z4862 u76 76),Z618,Z618⟩,⟨Z1821,Z5712,Z1821,Z1821⟩,⟨Z2560,Z6898,Z2560,Z2560⟩,Z3644⟩,⟨⟨(R u90 Z908 90),(R (R Z5059 u84 84) u93 93),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1971 u98 98),Z6120,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u62 Z2777 62),(R Z7097 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4405 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),Z5308,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2214,(R Z6620 u98 98),Z2214,Z2214⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7596 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4775 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5588 u96 96),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u62 Z2354 62),(R Z6816 u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3427,(R (R Z7830 u99 99) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u16 Z663 16),(R Z4899 u76 76),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1838,Z5802,Z1838,Z1838⟩,⟨Z2626,Z6927,Z2626,Z2626⟩,Z3707⟩,⟨⟨(R Z964 u84 84),(R (R Z5106 u84 84) u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1997 7),(R Z6208 u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2825,Z7216,Z2825,Z2825⟩,(R Z3895 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3974 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z971,(R (R Z5115 u84 84) u96 96),Z971,Z971⟩,⟨(R u71 Z2019 71),Z6232,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 Z2843 63),(R Z7254 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z268,(R Z4429 u96 96),Z268,Z268⟩,⟨(R u71 Z1167 71),(R Z5422 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2225,(R Z6644 u99 99),Z2225,Z2225⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R Z7616 u99 99) u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z436,(R (R Z4799 u76 76) u93 93),Z436,Z436⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5596 u96 96),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R u62 (R u48 Z2364 48) 62),(R Z6832 u99 99),(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3441,(R Z7844 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z696,(R Z4910 u84 84),Z696,Z696⟩,⟨(R (R (R Z1868 u98 98) u99 99) u116 116),Z5878,(R (R (R Z1868 u98 98) u99 99) u116 116),(R (R (R Z1868 u98 98) u99 99) u116 116)⟩,⟨Z2637,Z6955,Z2637,Z2637⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4030 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,(R Z5144 u84 84),Z1044,Z1044⟩,⟨(R u57 Z2086 57),(R Z6376 u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 (R Z2925 u116 116) 120),(R Z7330 u116 116),(R u120 (R Z2925 u116 116) 120),(R u120 (R Z2925 u116 116) 120)⟩⟩,⟨⟨(R u7 Z306 7),Z4478,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5454,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u48 Z2254 48),Z6714,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u126 Z3207 126),Z7684,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4821 u76 76) u93 93),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1714,(R Z5620 u96 96),Z1714,Z1714⟩,⟨(R u63 Z2413 63),(R Z6863 u99 99),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3512⟩,⟨⟨(R u16 (R Z779 u15 15) 16),Z4960,(R u16 (R Z779 u15 15) 16),(R u16 (R Z779 u15 15) 16)⟩,⟨Z1903,Z5984,Z1903,Z1903⟩,⟨Z2681,(R Z6997 u28 28),Z2681,Z2681⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4150 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1080,(R Z5224 u93 93),Z1080,Z1080⟩,⟨Z2136,(R Z6444 u116 116),Z2136,Z2136⟩,⟨(R u121 Z2960 121),(R Z7499 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4736 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u31 Z1359 31),(R (R Z5515 u93 93) u96 96),(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6753,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3337,(R (R Z7749 u28 28) u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u16 Z551 16),(R Z4843 u76 76),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1773,Z5667,Z1773,Z1773⟩,⟨(R u57 Z2518 57),Z6885,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3551⟩,⟨⟨Z859,(R Z4985 u96 96),Z859,Z859⟩,⟨Z1937,Z6060,Z1937,Z1937⟩,⟨(R Z2745 u61 61),Z7049,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3823⟩⟩,⟨⟨⟨Z163,Z4350,Z163,Z163⟩,⟨(R Z1127 u94 94),Z5258,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2191,Z6524,Z2191,Z2191⟩,⟨(R u57 Z3032 57),(R Z7568 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z387,(R (R Z4757 u76 76) u84 84),Z387,Z387⟩,⟨(R u31 Z1458 31),(R Z5547 u93 93),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨Z2332,Z6803,Z2332,Z2332⟩,⟨Z3386,(R (R Z7802 u98 98) u99 99),Z3386,Z3386⟩⟩,⟨⟨Z626,(R Z4870 u76 76),Z626,Z626⟩,⟨Z1826,Z5745,Z1826,Z1826⟩,⟨Z2585,Z6905,Z2585,Z2585⟩,Z3661⟩,⟨⟨Z919,(R Z5071 u84 84),Z919,Z919⟩,⟨(R Z1976 u98 98),Z6152,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u62 Z2792 62),(R (R Z7135 u28 28) u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3990 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z977,(R (R Z5119 u84 84) u96 96),Z977,Z977⟩,⟨(R u48 Z2041 48),Z6252,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u120 Z2855 120),(R Z7273 u99 99),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z287,(R Z4435 u96 96),Z287,Z287⟩,⟨Z1182,(R Z5427 u93 93),Z1182,Z1182⟩,⟨(R Z2239 u99 99),Z6661,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R (R Z3123 u116 116) u122 122),Z7626,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z462,(R Z4804 u76 76),Z462,Z462⟩,⟨(R u31 Z1608 31),(R Z5602 u96 96),(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨(R u126 Z2380 126),Z6838,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3447,(R Z7852 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R Z703 u94 94),(R Z4917 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1876,Z5910,Z1876,Z1876⟩,⟨(R Z2661 u116 116),Z6965,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4043 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1053,(R Z5155 u84 84),Z1053,Z1053⟩,⟨(R u57 Z2097 57),(R Z6396 u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u120 (R Z2929 u116 116) 120),Z7340,(R u120 (R Z2929 u116 116) 120),(R u120 (R Z2929 u116 116) 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4567,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u90 Z1316 90),Z5473,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u48 Z2259 48),(R Z6724 u99 99),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z7694 u28 28),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4827 u76 76) u96 96),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1724,(R Z5627 u96 96),Z1724,Z1724⟩,⟨(R Z2449 u112 112),(R (R Z6867 u99 99) u116 116),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3521⟩,⟨⟨(R u1 Z823 1),(R Z4968 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1919 u69 69),(R Z6004 u99 99),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2691 u56 56),(R (R Z7020 u99 99) u116 116),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4170 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1089,(R Z5230 u93 93),Z1089,Z1089⟩,⟨Z2159,(R Z6464 u98 98),Z2159,Z2159⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7512 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4740 u76 76),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1376,(R Z5522 u93 93),Z1376,Z1376⟩,⟨Z2306,Z6760,Z2306,Z2306⟩,⟨Z3355,(R (R Z7753 u28 28) u99 99),Z3355,Z3355⟩⟩,⟨⟨(R u16 Z559 16),(R Z4850 u76 76),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨Z1788,Z5693,Z1788,Z1788⟩,⟨(R u121 Z2542 121),Z6890,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3613⟩,⟨⟨Z880,Z5002,Z880,Z880⟩,⟨Z1950,Z6084,Z1950,Z1950⟩,⟨Z2761,(R Z7060 u98 98),Z2761,Z2761⟩,Z3833⟩⟩,⟨⟨⟨Z180,(R Z4379 u93 93),Z180,Z180⟩,⟨(R u7 Z1135 7),Z5269,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2198,(R Z6560 u28 28),Z2198,Z2198⟩,⟨(R u121 Z3047 121),(R (R Z7589 u28 28) u98 98),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4763 u76 76) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u62 Z1509 62),(R Z5560 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2342,(R Z6808 u28 28),Z2342,Z2342⟩,⟨Z3413,(R Z7819 u99 99),Z3413,Z3413⟩⟩,⟨⟨(R Z647 u69 69),(R Z4877 u76 76),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1831,Z5766,Z1831,Z1831⟩,⟨(R (R (R Z2610 u98 98) u116 116) u122 122),Z6916,(R (R (R Z2610 u98 98) u116 116) u122 122),(R (R (R Z2610 u98 98) u116 116) u122 122)⟩,Z3670⟩,⟨⟨Z938,(R Z5092 u84 84),Z938,Z938⟩,⟨(R u7 Z1986 7),Z6172,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2807 126),(R (R Z7156 u99 99) u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3999 u76 76) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z986,(R (R Z5125 u84 84) u96 96),Z986,Z986⟩,⟨(R u120 Z2059 120),Z6272,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R Z2877 u127 127),(R Z7285 u116 116),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z291,(R Z4446 u96 96),Z291,Z291⟩,⟨(R Z1205 u56 56),(R Z5433 u96 96),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u48 Z2243 48),Z6676,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u62 Z3192 62),Z7631,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4809 u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1659,(R Z5608 u96 96),Z1659,Z1659⟩,⟨(R u126 Z2393 126),(R Z6844 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3472⟩,⟨⟨(R u71 Z749 71),Z4925,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1888,Z5942,Z1888,Z1888⟩,⟨(R Z2665 u99 99),(R Z6975 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4082,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1072 u69 69),(R Z5181 u84 84),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u121 Z2117 121),(R Z6409 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2945 57),(R Z7380 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4603,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5494,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2270,Z6737,Z2270,Z2270⟩,⟨Z3318,Z7724,Z3318,Z3318⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4832 u76 76) u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1731,(R Z5639 u96 96),Z1731,Z1731⟩,⟨(R Z2453 u127 127),Z6875,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3527⟩,⟨⟨(R u65 Z843 65),(R Z4974 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1923 u69 69),Z6020,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2723,Z7026,Z2723,Z2723⟩,Z3795⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4206,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R Z5236 u96 96),Z1103,Z1103⟩,⟨Z2169,Z6480,Z2169,Z2169⟩,⟨Z3018,Z7521,Z3018,Z3018⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4745 u76 76),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R Z1390 u95 95),(R Z5528 u93 93),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2318 u61 61),(R Z6777 u116 116),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3373,(R Z7763 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z599,(R Z4855 u76 76),Z599,Z599⟩,⟨Z1818,Z5708,Z1818,Z1818⟩,⟨(R u121 Z2550 121),Z6895,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3635⟩,⟨⟨Z897,Z5034,Z897,Z897⟩,⟨Z1959,Z6100,Z1959,Z1959⟩,⟨Z2769,Z7083,Z2769,Z2769⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4391 u93 93),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5301,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2207,(R Z6612 u98 98),Z2207,Z2207⟩,⟨(R u121 Z3060 121),(R Z7593 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4771 u76 76) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1520 62),(R Z5577 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2347,Z6813,Z2347,Z2347⟩,⟨Z3422,(R Z7826 u99 99),Z3422,Z3422⟩⟩,⟨⟨Z652,(R Z4890 u76 76),Z652,Z652⟩,⟨Z1835,Z5790,Z1835,Z1835⟩,⟨Z2619,(R Z6924 u98 98),Z2619,Z2619⟩,Z3690⟩,⟨⟨Z943,(R (R (R Z5102 u84 84) u93 93) u96 96),Z943,Z943⟩,⟨(R u7 Z1993 7),Z6192,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2815 126),(R Z7168 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4014 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z996 u28 28),(R Z5133 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u120 Z2072 120),Z6292,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2913 120),Z7308,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4454 u96 96),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u120 Z1224 120),(R Z5438 u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u48 Z2248 48),(R Z6704 u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u126 Z3197 126),(R (R Z7650 u28 28) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4816 u76 76) u93 93),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u1 Z1674 1),(R Z5613 u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u48 Z2402 48),(R Z6858 u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3501⟩,⟨⟨(R u48 (R u16 Z774 16) 48),Z4935,(R u48 (R u16 Z774 16) 48),(R u48 (R u16 Z774 16) 48)⟩,⟨Z1897,Z5964,Z1897,Z1897⟩,⟨Z2674,(R Z6980 u116 116),Z2674,Z2674⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4134 u84 84) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,Z5211,Z1076,Z1076⟩,⟨(R u121 Z2125 121),Z6428,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2956 121),(R Z7493 u98 98),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4635,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5510 u93 93) u96 96),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2289 u112 112),Z6744,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3323,(R Z7732 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z545,(R Z4838 u76 76),Z545,Z545⟩,⟨Z1736,(R Z5648 u96 96),Z1736,Z1736⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z6879 u116 116),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3546⟩,⟨⟨(R u65 Z851 65),(R Z4980 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1930,Z6036,Z1930,Z1930⟩,⟨Z2738,(R Z7034 u116 116),Z2738,Z2738⟩,Z3805⟩⟩,⟨⟨⟨Z156,Z4231,Z156,Z156⟩,⟨Z1114,(R Z5241 u96 96),Z1114,Z1114⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z6504 u98 98),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨(R u57 Z3022 57),(R Z7559 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4753 u76 76) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5536 u93 93),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2323,(R Z6798 u98 98),Z2323,Z2323⟩,⟨Z3380,(R (R Z7798 u98 98) u99 99),Z3380,Z3380⟩⟩,⟨⟨(R Z620 u15 15),(R Z4863 u76 76),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1822,Z5715,Z1822,Z1822⟩,⟨Z2572,(R Z6899 u116 116),Z2572,Z2572⟩,Z3645⟩,⟨⟨Z909,(R (R Z5060 u84 84) u96 96),Z909,Z909⟩,⟨(R Z1972 u98 98),Z6124,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u62 Z2780 62),(R Z7105 u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4422 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R (R Z5418 u93 93) u96 96),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2216,(R Z6628 u98 98),Z2216,Z2216⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7605 u98 98) u99 99),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4776 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u31 Z1558 31),(R Z5589 u96 96),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R u62 Z2356 62),Z6817,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3428,(R Z7831 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u16 Z667 16),(R Z4904 u84 84),(R u16 Z667 16),(R u16 Z667 16)⟩,⟨Z1862,Z5809,Z1862,Z1862⟩,⟨Z2631,Z6928,Z2631,Z2631⟩,Z3708⟩,⟨⟨(R Z966 u84 84),(R (R Z5107 u84 84) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2007 71),Z6212,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 Z2836 63),(R Z7217 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3899⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35415 ok35415)
