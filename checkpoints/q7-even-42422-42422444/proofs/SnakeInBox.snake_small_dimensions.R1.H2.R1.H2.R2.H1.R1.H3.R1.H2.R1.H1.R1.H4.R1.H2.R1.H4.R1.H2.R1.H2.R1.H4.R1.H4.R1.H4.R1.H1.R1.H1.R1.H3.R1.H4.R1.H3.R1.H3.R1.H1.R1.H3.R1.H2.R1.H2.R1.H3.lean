import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s14550 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 747678911399362572) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 2039961) (lf 974899) (lf 9150404801462079504412)) (node (node (lf 14026940553) (lf 127556100816928) (lf 14026940553) (lf 14026940553)) (lf 44535120453701) (lf 3195149) (lf 8265105214304626065460)) (node (lf 18143888187405) (lf 16577650887) (lf 3408241) (lf 8855337980866691924032)) (node (lf 1351817) (lf 128108474425541) (lf 117656804606038) (lf 137999850618906))) (node (node (node (lf 4630585349) (lf 8191075026037589147668) (lf 4630585349) (lf 4630585349)) (lf 12819284126) (lf 991351) (lf 1116978477548650524)) (node (node (lf 10182728842672787832836) (lf 15570813094) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 14027415749) (lf 3244321) (lf 100061598400566)) (node (lf 14966579355) (lf 6376087579) (lf 3359103) (lf 9150620994035402981440)) (node (lf 1062952877763674252) (lf 127008828350631) (lf 9150287705672744402968) (lf 16846274730))) (node (node (node (lf 1630343) (lf 1044957169273520148) (lf 1630343) (lf 1630343)) (lf 13624729795) (lf 3080313) (lf 7379562415175108132908)) (node (node (lf 118209782210711) (lf 936857586895552582) (lf 118209782210711) (lf 118209782210711)) (lf 16040714443) (lf 3440955) (lf 1008906378532306998)) (node (lf 8265006124671624741008) (lf 1843297) (lf 1026904286984699928) (lf 9150611998930776129622)) (node (lf 12282388643) (lf 132506789388489) (lf 1008889885857628184) (lf 8191029983444245594120))) (node (node (node (lf 11611119757) (lf 1044942875756363798) (lf 11611119757) (lf 11611119757)) (lf 1876165) (lf 17248952513) (lf 8264961099116549947444)) (node (lf 1253525) (lf 6107619411) (lf 3440993) (lf 1008923970718318650)) (node (lf 12148056227) (lf 7181475939) (lf 1116992772206690358) (lf 9150666049822886068324)) (node (lf 1396180759362289686) (lf 1941677) (lf 1116976278525394968) (lf 999890385868931080)))) (node (node (node (node (lf 1204359) (lf 747685508469227532) (lf 1204359) (lf 1204359)) (lf 172627285393434) (lf 1666396739890462770) (lf 1116978477548388380)) (node (node (lf 1812127763) (lf 1044942876427452448) (lf 1812127763) (lf 1812127763)) (lf 1477224663142137864) (lf 3195157) (lf 98963160776756)) (node (lf 88521223348365) (lf 2040023) (lf 3391859) (lf 8412679173491640680512)) (node (lf 11544125578) (lf 1062977070778040484) (lf 136348770959450) (lf 137999850700836))) (node (node (node (lf 10000343173) (lf 936839991890935828) (lf 10000343173) (lf 10000343173)) (lf 12953575585) (lf 974951) (lf 9150611967044938924060)) (node (node (lf 10537345173) (lf 127556503519300) (lf 10537345173) (lf 10537345173)) (lf 15906513037) (lf 3375413) (lf 8265006136212335362102)) (node (lf 1318945) (lf 745501) (lf 3473791) (lf 9150548940839411433544)) (node (lf 925761) (lf 9076870068535266394278) (lf 810731499703140376) (lf 1130525565817438282))) (node (node (node (lf 7379382255801213173892) (lf 7305631311597431685142) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15235375299) (lf 2056429) (lf 8265042159511796252716)) (node (node (lf 7896026205551489900678) (lf 15973810366) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1712209) (lf 3408193) (lf 9150593966940080570422)) (node (lf 15235063971) (lf 1585320401457250336) (lf 819740903148535836) (lf 1026943867054456922)) (node (lf 169328347856932) (lf 16712081641) (lf 8265006119719660945432) (lf 7305631303900850290696))) (node (node (node (lf 1302673) (lf 1044957169407737878) (lf 1302673) (lf 1302673)) (lf 47833655337027) (lf 3227907) (lf 1008905279020417076)) (node (lf 50031738724379) (lf 1728709) (lf 3391845) (lf 1026943867054456890)) (node (lf 11611185285) (lf 15504023779) (lf 900825487650652224) (lf 1130485978969063432)) (node (lf 9076653868811560468630) (lf 1974385) (lf 9150620972045170425880) (lf 882809989696618504)))) (node (node (node (node (lf 1335435) (lf 130853024923660) (lf 1335435) (lf 1335435)) (lf 12685058221) (lf 2023603) (lf 8412580074508629049372)) (node (node (lf 10403094675) (lf 1044957170078826528) (lf 10403094675) (lf 10403094675)) (lf 114912455598217) (lf 3211543) (lf 1008905279691817012)) (node (lf 846764701413228692) (lf 2040033) (lf 3424633) (lf 1026926274868363328)) (node (lf 3020201997) (lf 1892455) (lf 1080989263955099748) (lf 138002266636362))) (node (node (node (lf 13221601413) (lf 7305793440084505690132) (lf 13221601413) (lf 13221601413)) (lf 1153027620231151776) (lf 16712130791) (lf 7379508371979579588652)) (node (node (lf 12147925125) (lf 130855172620358) (lf 12147925125) (lf 12147925125)) (lf 129755929673868) (lf 3522869) (lf 8265042165009354391606)) (node (lf 53330676293657) (lf 6510338139) (lf 774702707851493400) (lf 8855446071655795523656)) (node (lf 3691421747) (lf 9076870067985174806694) (lf 8264952076524132401176) (lf 747678911130927112))) (node (node (node (lf 1663115) (lf 891803995751366678) (lf 1663115) (lf 1663115)) (lf 125907571876035) (lf 1941693) (lf 1008900880974168108)) (node (node (lf 18143619768329) (lf 1044949475913236548) (lf 18143619768329) (lf 18143619768329)) (lf 16174948559) (lf 3162439) (lf 900825483422728250)) (node (lf 12013887651) (lf 123710025113761) (lf 963864887317676076) (lf 1117019159478976602)) (node (lf 12148170917) (lf 24294285410) (lf 900803495471939608) (lf 765702105733562376))) (node (node (node (lf 1302663) (lf 8191246166121964421146) (lf 1302663) (lf 1302663)) (lf 1468229559387750471) (lf 3514795) (lf 7896071253637961613364)) (node (lf 711654513434574986) (lf 1761367) (lf 3424615) (lf 1117015860944044090)) (node (lf 15369281669) (lf 15504007331) (lf 963880280480464968) (lf 138000118906888)) (node (lf 16711688375) (lf 132507057856721) (lf 8264916049926136627228) (lf 8191237149027105013768)))) (node (node (node (node (lf 7158066364012550996100) (lf 8191029990041315360788) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 105565935550622) (lf 1859795) (lf 963856088204754972)) (node (node (lf 7748434236364146507923) (lf 936853187104210980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8560226109437932765320) (lf 3195163) (lf 1080962874132480052)) (node (lf 10805829783) (lf 2039961) (lf 3539321) (lf 1116998268757950528)) (node (lf 103915460010125) (lf 131407277777095) (lf 6641530511643681980440) (lf 16846274726))) (node (node (node (lf 7231862348606289805445) (lf 8191246162823429537812) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 13356277955) (lf 2039929) (lf 9150404810258172526636)) (node (node (lf 1252030384833749010) (lf 15973466282) (lf 1252030384833749010) (lf 1252030384833749010)) (lf 14966989007) (lf 3506487) (lf 9150485880549023481910)) (node (lf 7084274890716363292816) (lf 123160269340830) (lf 900803497418096664) (lf 9150666034429723279432)) (node (lf 3959873587) (lf 132506789404873) (lf 9150395792063801491480) (lf 8191020976244990836744))) (node (node (node (lf 10537279629) (lf 127556100734998) (lf 10537279629) (lf 10537279629)) (lf 1646789) (lf 25636552798) (lf 1116987273641803820)) (node (node (lf 10268893333) (lf 1044957172628963398) (lf 10268893333) (lf 10268893333)) (lf 15101206673) (lf 3178833) (lf 1008916274136809530)) (node (lf 55528894275619) (lf 141302345375905) (lf 1008905281637974068) (lf 9150621011627589025888)) (node (lf 12148056213) (lf 1974509) (lf 9150548914451132366872) (lf 104464745824264))) (node (node (node (lf 9731940489) (lf 891803996422455328) (lf 9731940489) (lf 9731940489)) (lf 8486466154191170060422) (lf 3211529) (lf 7896107282434980642868)) (node (lf 18143888236565) (lf 12618104422856248672278) (lf 3457387) (lf 1117024657037197370)) (node (lf 127005875298467) (lf 195719848542244) (lf 109960223342664) (lf 1130517864806744072)) (node (lf 1482905) (lf 1153054011731837136) (lf 810733701947621404) (lf 8191291192222633558024))))) (node (node (node (node (node (lf 1106053) (lf 8191020978444014092300) (lf 1106053) (lf 1106053)) (lf 1116998272919437464) (lf 811091) (lf 900805692213379100)) (node (node (lf 14027071633) (lf 7305793446681575456800) (lf 14027071633) (lf 14027071633)) (lf 40136939708425) (lf 3244301) (lf 963869283418030132)) (node (lf 2214830101) (lf 9076798001593970114710) (lf 3457393) (lf 9150485886046581620800)) (node (lf 1908901) (lf 125909316706469) (lf 1035945571099918422) (lf 138000119054362))) (node (node (node (lf 1409392645) (lf 747687708029386772) (lf 1409392645) (lf 1409392645)) (lf 1581121) (lf 8121147495) (lf 8412724189696705167388)) (node (node (lf 10268876947) (lf 891820489499525188) (lf 10268876947) (lf 10268876947)) (lf 13624713357) (lf 3277089) (lf 1008906378532044854)) (node (lf 12819095703) (lf 6107521051) (lf 3383707) (lf 1116998268758081600)) (node (lf 8707709974640019669132) (lf 135805726941383) (lf 774702704831594520) (lf 138001998397510))) (node (node (node (lf 145137145552900) (lf 1071978767037743124) (lf 145137145552900) (lf 145137145552900)) (lf 14161600707) (lf 2105593) (lf 7896071249239915102252)) (node (node (lf 6715326495144419672198) (lf 127556637933638) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 14966972615) (lf 3473723) (lf 1026920777310224438)) (node (lf 8265006124671490523280) (lf 6510338129) (lf 1035911486239457304) (lf 9150621006130030886998)) (node (lf 12282388627) (lf 16175145189) (lf 1116976278525132824) (lf 747682209665859592))) (node (node (node (lf 6346382602072256233604) (lf 7674737329858134196246) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1613957) (lf 17248821441) (lf 9150404814656219037748)) (node (lf 10805780617) (lf 1761491) (lf 3490145) (lf 1117010363385823290)) (node (lf 15369281699) (lf 6778806339) (lf 109960223064122) (lf 1117019159479009382)) (node (lf 12282388631) (lf 16108085478) (lf 8412724187497681911832) (lf 127554490007560)))) (node (node (node (node (lf 1335431) (lf 7305631306099873546252) (lf 1335431) (lf 1335431)) (lf 12953559221) (lf 2056439) (lf 7896071240443822080028)) (node (node (lf 3422740499) (lf 7674737335355692335136) (lf 3422740499) (lf 3422740499)) (lf 13490512069) (lf 3227925) (lf 1116991671688183860)) (node (lf 103914654638221) (lf 1761433) (lf 3252619) (lf 963875880487796800)) (node (lf 94569476931722) (lf 1044961022799544484) (lf 1026943869403299936) (lf 16845717670))) (node (node (node (lf 13221568645) (lf 127554490105876) (lf 13221568645) (lf 13221568645)) (lf 17248559295) (lf 974935) (lf 9150620974244193681436)) (node (node (lf 10268876933) (lf 130855038402628) (lf 10268876933) (lf 10268876933)) (lf 15906414733) (lf 3391797) (lf 9150449851752004452406)) (node (lf 35736342732825) (lf 794653) (lf 3506559) (lf 1117002666804461640)) (node (lf 7583834157) (lf 8781695141208057757862) (lf 7379508360984463310872) (lf 138004683014238))) (node (node (node (lf 1155211) (lf 8191075027137100775446) (lf 1155211) (lf 1155211)) (lf 1613893) (lf 2056381) (lf 900814490588217388)) (node (node (lf 1253401) (lf 8191246189211708604484) (lf 1253401) (lf 1253401)) (lf 62128917192777) (lf 3440961) (lf 9150611981338590085174)) (node (lf 11476983971) (lf 15101321425) (lf 85770967138332) (lf 1080987063388209242)) (node (lf 169328347856916) (lf 16175145161) (lf 8412580072309605793816) (lf 7674566185375712411656))) (node (node (node (lf 1695889) (lf 7305631313796454940698) (lf 1695889) (lf 1695889)) (lf 56630687899719) (lf 3260675) (lf 98963160514612)) (node (lf 1270064574820999186) (lf 1728661) (lf 3424613) (lf 1035951066443415610)) (node (lf 15369347237) (lf 15369789635) (lf 963875882702389312) (lf 1130488177992351752)) (node (lf 1499317) (lf 24696987728) (lf 1116976278525526040) (lf 891817188951375880)))) (node (node (node (node (lf 1335443) (lf 1044943974596919308) (lf 1335443) (lf 1335443)) (lf 12685058205) (lf 2056419) (lf 9150449837458353291292)) (node (node (lf 12013707411) (lf 1071978767843049504) (lf 12013707411) (lf 12013707411)) (lf 13490495625) (lf 3227927) (lf 9150593965840568942644)) (node (lf 846764701413228684) (lf 1843353) (lf 3449251) (lf 1035933474257322048)) (node (lf 164929764360204) (lf 1612353544697692230) (lf 131950455947370) (lf 138002669289552))) (node (node (node (lf 11074183301) (lf 7674728321559367811092) (lf 11074183301) (lf 11074183301)) (lf 4765294659) (lf 16577781975) (lf 810742498040643628)) (node (node (lf 6641530511650192507012) (lf 127556906172490) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 129756332327052) (lf 3359031) (lf 8412616117599299239990)) (node (lf 1297089471455658008) (lf 6510338135) (lf 810731504870522904) (lf 9150593976835685220424)) (node (lf 3959857203) (lf 136904835916005) (lf 8412526029114077249560) (lf 7231790284410349322248))) (node (node (node (lf 1155085) (lf 936839992025153558) (lf 1155085) (lf 1155085)) (lf 1614019) (lf 140754267504828) (lf 1116987273641672748)) (node (node (lf 18143619751945) (lf 130857454567492) (lf 18143619751945) (lf 18143619751945)) (lf 15101206729) (lf 3457353) (lf 963875879145439290)) (node (lf 15235113123) (lf 17248821457) (lf 1008900883591462956) (lf 136347495776346)) (node (lf 12148170901) (lf 24294285386) (lf 8855337958876459368472) (lf 7674584199774221926408))) (node (node (node (lf 1695879) (lf 747687708834693152) (lf 1695879) (lf 1695879)) (lf 127007083520195) (lf 3547567) (lf 864790090541957172)) (node (lf 86871888846986) (lf 52232641372183) (lf 3457383) (lf 1117018059967332410)) (node (lf 8412526040113556504708) (lf 1035953273856082082) (lf 1008916276754251848) (lf 138001461084168)) (node (lf 1499289) (lf 141303419314385) (lf 9150359765465805717532) (lf 1044942874816839688)))) (node (node (node (node (lf 872488965) (lf 8191048004439824875540) (lf 872488965) (lf 872488965)) (lf 12886466742) (lf 1859763) (lf 9150548916650155622428)) (node (node (lf 1220629) (lf 1044949473765752868) (lf 1220629) (lf 1220629)) (lf 1663051) (lf 3244315) (lf 1116991671688314932)) (node (lf 12819112095) (lf 16711753881) (lf 3187075) (lf 8412724209487914467392)) (node (lf 846771849111306380) (lf 131407277777063) (lf 702645110793535512) (lf 16845881514))) (node (node (node (lf 1122439) (lf 1044943975133790228) (lf 1122439) (lf 1122439)) (lf 13624713411) (lf 25233924214) (lf 900814488306401324)) (node (node (lf 1252047977019793426) (lf 891820491110137924) (lf 1252047977019793426) (lf 1252047977019793426)) (lf 16040730831) (lf 3522871) (lf 963870381855916086)) (node (lf 8264866511433774596240) (lf 123160269275294) (lf 963853892201398296) (lf 1008923970718351446)) (node (lf 12282405043) (lf 16175145191) (lf 7379517368183718068248) (lf 5903633718300100444168))) (node (node (node (lf 11611021453) (lf 7305793441184017317910) (lf 11611021453) (lf 11611021453)) (lf 15369576645) (lf 17249018097) (lf 9150666019036560490540)) (node (node (lf 88520954912905) (lf 130857454583878) (lf 88520954912905) (lf 88520954912905)) (lf 16174948497) (lf 3244369) (lf 1035937872303685690)) (node (lf 55528894341157) (lf 1153045214564843680) (lf 1116991672695062580) (lf 1117015860944126048)) (node (lf 846776247694688404) (lf 16175177901) (lf 1008889885857890328) (lf 882796795557085192))) (node (node (node (lf 10805715085) (lf 936839992696242208) (lf 10805715085) (lf 10805715085)) (lf 8486466157489772093574) (lf 3227913) (lf 8412616116499787612212)) (node (lf 18143888236557) (lf 14430134471) (lf 3539307) (lf 900825484630753344)) (node (lf 1368229) (lf 1603336999258325028) (lf 1080973870792310856) (lf 1130525561388253192)) (node (lf 2039989) (lf 1153054011731804368) (lf 9150395794262824747036) (lf 1044949471886704648))))) (node (node (node (node (node (lf 1335429) (lf 747680010911006732) (lf 1335429) (lf 1335429)) (lf 21072666674) (lf 811059) (lf 85767947239452)) (node (node (lf 1543675923) (lf 7674728328156437577760) (lf 1543675923) (lf 1543675923)) (lf 44535120453641) (lf 3260685) (lf 9150548929844295155764)) (node (lf 10477894764999764770828) (lf 1843415) (lf 3482023) (lf 963875879414054976)) (node (lf 1908873) (lf 130307766132933) (lf 1117010364392734806) (lf 138001461231642))) (node (node (node (lf 2483200005) (lf 882796796362391572) (lf 2483200005) (lf 2483200005)) (lf 21475368992) (lf 8121147479) (lf 1008892085552283676)) (node (node (lf 10537312403) (lf 936856485773312068) (lf 10537312403) (lf 10537312403)) (lf 15906513093) (lf 3457325) (lf 1116992771199549494)) (node (lf 14966579351) (lf 52232909840411) (lf 3408255) (lf 9150666030031676768320)) (node (lf 1062952877763625100) (lf 135805189808295) (lf 9150359763266782461976) (lf 16846225598))) (node (node (node (lf 145140366778372) (lf 747685509140316182) (lf 145140366778372) (lf 145140366778372)) (lf 15235342531) (lf 2040041) (lf 864785692495446060)) (node (node (lf 7895918115861830975622) (lf 127557309022288) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16040714439) (lf 3522875) (lf 1080963973643976758)) (node (lf 11476967587) (lf 6510338081) (lf 83571944275992) (lf 1117010363385987158)) (node (lf 1482805) (lf 16712016101) (lf 7896071238244798824472) (lf 747685508200792072))) (node (node (node (lf 1187979) (lf 8191246163922941165590) (lf 1187979) (lf 1187979)) (lf 15369543813) (lf 1157561459784024256) (lf 900818886352912436)) (node (lf 1319065) (lf 1728707) (lf 3514795) (lf 123151745499194)) (node (lf 125905692565667) (lf 6778806307) (lf 123154362794042) (lf 9150666050922397696102)) (node (lf 12819292327) (lf 16108085454) (lf 9150593950447406153752) (lf 130853024890888)))) (node (node (node (node (lf 1597575) (lf 891803995080278028) (lf 1597575) (lf 1597575)) (lf 12953559213) (lf 2023651) (lf 864776896402423836)) (node (node (lf 5570224147) (lf 8191246169420499304480) (lf 5570224147) (lf 5570224147)) (lf 14027399367) (lf 3277077) (lf 8412724202890844700724)) (node (lf 103914386137229) (lf 16711950551) (lf 3375481) (lf 9150548936441364922432)) (node (lf 11476942986) (lf 1062975421309026468) (lf 1035951068658057312) (lf 16845881510))) (node (node (node (lf 10000375941) (lf 130853024989204) (lf 10000375941) (lf 10000375941)) (lf 12953559201) (lf 974903) (lf 1116978477548781596)) (node (node (lf 10537312389) (lf 936857585284939846) (lf 10537312389) (lf 10537312389)) (lf 129756332376260) (lf 3424565) (lf 7896107283534492270646)) (node (lf 53328528777241) (lf 1826911) (lf 3539327) (lf 8412724213885960978504)) (node (lf 167133284139052) (lf 9076843046387410583718) (lf 7896017195049270280216) (lf 747674513084350472))) (node (node (node (lf 1269899) (lf 7674584207470803320854) (lf 1269899) (lf 1269899)) (lf 55530236715075) (lf 2105581) (lf 963864884297777196)) (node (node (lf 18143619768341) (lf 1044943978355015748) (lf 18143619768341) (lf 18143619768341)) (lf 184724396580936) (lf 3522881) (lf 1116992771199942710)) (node (lf 12013854883) (lf 17248821471) (lf 963856091224653852) (lf 1117015860944044122)) (node (lf 1387137825643986964) (lf 9150666052579048063176) (lf 9150449835259330035736) (lf 8191075019440519381000))) (node (node (node (lf 1302667) (lf 891803996019802138) (lf 1302667) (lf 1302667)) (lf 1468220762355195970) (lf 3449251) (lf 1116991671687921716)) (node (lf 1270064576834265106) (lf 1613973) (lf 3457381) (lf 123152416636986)) (node (lf 12148056197) (lf 15369789603) (lf 105562176700480) (lf 1130491476527284232)) (node (lf 1581239) (lf 132507192074449) (lf 9150666008041444212760) (lf 936853185225162760)))) (node (node (node (node (lf 1597587) (lf 747680011447877652) (lf 1597587) (lf 1597587)) (lf 12684992669) (lf 2056403) (lf 8265042150715703230492)) (node (node (lf 14161191059) (lf 882796797436133412) (lf 14161191059) (lf 14161191059)) (lf 15638077641) (lf 3277079) (lf 9150611980239078457396)) (node (lf 846763051944411276) (lf 2040009) (lf 3473785) (lf 105560230543424)) (node (lf 95119232770189) (lf 196820501061730) (lf 136348770959466) (lf 138003608813662))) (node (node (node (lf 13221666949) (lf 8191237155624174780436) (lf 13221666949) (lf 13221666949)) (lf 5033746499) (lf 16577781943) (lf 9150395803058917769260)) (node (node (lf 1237015) (lf 999913477626380368) (lf 1237015) (lf 1237015)) (lf 14027448523) (lf 3408183) (lf 8486403093894271664182)) (node (lf 123708011454621) (lf 6376087639) (lf 819738704125280280) (lf 9150611991234194735176)) (node (lf 3557187619) (lf 15638257893) (lf 810731502924365848) (lf 7305577260705321746440))) (node (node (node (lf 147336437276676) (lf 882809990636142614) (lf 147336437276676) (lf 147336437276676)) (lf 15369543875) (lf 25636552798) (lf 9150593961442522431532)) (node (node (lf 1261025489527685140) (lf 8191291226307494019142) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 16174948553) (lf 3490121) (lf 105559156588602)) (node (lf 8338730055520019054755) (lf 15101206689) (lf 94567328989228) (lf 1117024657037197402)) (node (lf 12685058213) (lf 199018786078794) (lf 9150485864056349065240) (lf 1071946880394756104))) (node (node (node (lf 1695903) (lf 7674584212968361459744) (lf 1695903) (lf 1695903)) (lf 7896134315035445444742) (lf 3383707) (lf 864790091615698996)) (node (lf 86871821664394) (lf 65426780905495) (lf 3391851) (lf 1117019159478976570)) (node (lf 12282290339) (lf 1876069) (lf 1026930675263766600) (lf 1130512367248523272)) (node (lf 2039991) (lf 1153054011731837160) (lf 810733700873879580) (lf 8191246156226359771144)))) (node (node (node (node (lf 1409359877) (lf 747685509006098452) (lf 1409359877) (lf 1409359877)) (lf 12886466718) (lf 1728691) (lf 1008892084881145884)) (node (node (lf 29139004465171) (lf 108864403193926) (lf 29139004465171) (lf 29139004465171)) (lf 181425458995266) (lf 3391773) (lf 9150666023434607001652)) (node (lf 14966595743) (lf 1117015867253129368) (lf 3219847) (lf 9150593972437638709312)) (node (lf 1062952877763674276) (lf 135805324288199) (lf 8264843990133075312664) (lf 138003608846430))) (node (node (node (lf 1237127) (lf 8191291198819703324692) (lf 1237127) (lf 1237127)) (lf 14161584323) (lf 25233924214) (lf 1008900880973905964)) (node (node (lf 1252047979033059346) (lf 936856487383924804) (lf 1252047979033059346) (lf 1252047979033059346)) (lf 13893198023) (lf 3359035) (lf 8265105215404137693238)) (node (lf 8265006124671624773784) (lf 1008928926440472734) (lf 83571944144920) (lf 1117010363385856086)) (node (lf 12148170915) (lf 15638257865) (lf 9150404799263056248856) (lf 747680010642571272))) (node (node (node (lf 10537246853) (lf 7674728322658879438870) (lf 10537246853) (lf 10537246853)) (lf 13490495621) (lf 17249018081) (lf 7379517383576880857140)) (node (node (lf 10268876937) (lf 130857454780510) (lf 10268876937) (lf 10268876937)) (lf 8855446076609906933904) (lf 3359063) (lf 1080973869248479290)) (node (lf 55528894275589) (lf 1859683) (lf 900819990092513334) (lf 9150666047623862812768)) (node (lf 1499191) (lf 1941733) (lf 1026904284635807768) (lf 891803994811842568))) (node (node (node (lf 14026940557) (lf 999890387479543840) (lf 14026940557) (lf 14026940557)) (lf 8486466157489704943750) (lf 3260681) (lf 8855337974269622157364)) (node (lf 15944730714125) (lf 14967038151) (lf 3285391) (lf 8265042170506912530496)) (node (lf 1368201) (lf 1603336999258325028) (lf 1117002667811340360) (lf 138004279656456)) (node (lf 1581209) (lf 1153054011597586640) (lf 7379517370382741323804) (lf 1044957168468213768))))) (node (node (node (node (node (lf 1597573) (lf 7305604284502109274124) (lf 1597573) (lf 1597573)) (lf 172627285393434) (lf 679987) (lf 1008892084880883740)) (node (node (lf 5570207763) (lf 8191237162221244547104) (lf 5570207763) (lf 5570207763)) (lf 44535120437257) (lf 3178773) (lf 1008905279020679220)) (node (lf 103914386186389) (lf 1761481) (lf 3359091) (lf 8265105220901695832128)) (node (lf 127554490237064) (lf 1062977070778040516) (lf 136348502523994) (lf 137999850668064))) (node (node (node (lf 9463472261) (lf 891803995617148948) (lf 9463472261) (lf 9463472261)) (lf 12953575613) (lf 8121147447) (lf 9150593952646429409308)) (node (node (lf 12147925139) (lf 999906880556613700) (lf 12147925139) (lf 12147925139)) (lf 14027366541) (lf 3244337) (lf 864791190053584950)) (node (lf 14966841503) (lf 794715) (lf 3441023) (lf 8265105225299742343240)) (node (lf 532525) (lf 9076870068535266394310) (lf 6715425574329711493144) (lf 1130517868967493702))) (node (node (node (lf 13490004101) (lf 7231844335302459260950) (lf 13490004101) (lf 13490004101)) (lf 14161633475) (lf 2105595) (lf 9150449846254446313516)) (node (node (lf 7896026202252887867526) (lf 127558248546398) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 16040845519) (lf 3375425) (lf 1116992771199811638)) (node (lf 12013838499) (lf 53332689952801) (lf 1116976279532273688) (lf 9150666042126304673878)) (node (lf 29140480991253) (lf 15638241481) (lf 864774697379168280) (lf 7231844327605877866504))) (node (node (node (lf 1187975) (lf 1044943975268007958) (lf 1187975) (lf 1187975)) (lf 1630279) (lf 3162371) (lf 98962086772788)) (node (lf 1269787) (lf 1728659) (lf 3375461) (lf 136347495645242)) (node (lf 12148121765) (lf 7181492323) (lf 136348502523962) (lf 1117024657037197418)) (node (lf 12819292311) (lf 16040902862) (lf 9150611964845915668504) (lf 127554758443016)))) (node (node (node (node (lf 1204363) (lf 127554490040332) (lf 1204363) (lf 1204363)) (lf 12953559197) (lf 2023635) (lf 8265006121918684200988)) (node (node (lf 10134659219) (lf 1044943975939096608) (lf 10134659219) (lf 10134659219)) (lf 114912455614601) (lf 3162391) (lf 8486511179185817124916)) (node (lf 720662262378037388) (lf 1843401) (lf 3408249) (lf 1008911876090445888)) (node (lf 1417261) (lf 1062977070777794724) (lf 1117015861950873696) (lf 138001998200902))) (node (node (node (lf 11074117765) (lf 127556100718612) (lf 11074117765) (lf 11074117765)) (lf 17248559265) (lf 7986667575) (lf 9150666010240467468316)) (node (node (lf 12147990677) (lf 127556637737030) (lf 12147990677) (lf 12147990677)) (lf 129756332376204) (lf 3473717) (lf 900819987072614454)) (node (lf 53330676293661) (lf 53332690034775) (lf 702645113813434392) (lf 8486511190180933402696)) (node (lf 1466419) (lf 9076870068535266164902) (lf 810731501850624024) (lf 765688911593832456))) (node (node (node (lf 1400971) (lf 882796796496609302) (lf 1400971) (lf 1400971)) (lf 13490495683) (lf 2105533) (lf 9150548925446248644652)) (node (node (lf 13745439023113) (lf 8191291225207982391364) (lf 13745439023113) (lf 13745439023113)) (lf 1513271053890756680) (lf 3547567) (lf 9150666024534118629430)) (node (lf 15235080355) (lf 15101321377) (lf 1116978478555529244) (lf 1117018059967332442)) (node (lf 169328347742228) (lf 199018786078794) (lf 8412616101106624823320) (lf 1044923083607244808))) (node (node (node (lf 1695883) (lf 891806195043057690) (lf 1695883) (lf 1695883)) (lf 1468229558448218178) (lf 3482023) (lf 7379562419573154644020)) (node (lf 87421711769747) (lf 14094467220) (lf 3539301) (lf 1080987063388209210)) (node (lf 15369412773) (lf 15504007363) (lf 1116998269764829248) (lf 137999850471432)) (node (lf 12953510041) (lf 141303419363537) (lf 774704903854850076) (lf 127556100620296)))) (node (node (node (node (lf 1597603) (lf 7305586274501646270484) (lf 1597603) (lf 1597603)) (lf 864795044384964764) (lf 2056371) (lf 9150485866255372320796)) (node (node (lf 10403111059) (lf 891803996690890788) (lf 10403111059) (lf 10403111059)) (lf 14027399305) (lf 3490073) (lf 9150620987438333214772)) (node (lf 846764701413179532) (lf 1646745) (lf 3506553) (lf 1080969471202115648)) (node (lf 103915460059277) (lf 128108608643271) (lf 1117024658043895920) (lf 16846225574))) (node (node (node (lf 13221798021) (lf 1044942875622146068) (lf 13221798021) (lf 13221798021)) (lf 5570650179) (lf 16577650871) (lf 7379517379178834346028)) (node (node (lf 47832447000599) (lf 15570813098) (lf 47832447000599) (lf 47832447000599)) (lf 14027448519) (lf 3424567) (lf 8855337975369133785142)) (node (lf 123708011454609) (lf 123160269340878) (lf 83571943882776) (lf 1117002666804592712)) (node (lf 3557187603) (lf 136905372803303) (lf 8855247886883911794712) (lf 7674512142180183867400))) (node (node (node (lf 147337511018500) (lf 891817189890899990) (lf 147337511018500) (lf 147337511018500)) (lf 15369543875) (lf 3129462) (lf 9150620983040286703660)) (node (node (lf 1261025489527668744) (lf 1044949476047454278) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 16175079633) (lf 3162443) (lf 1116998268757737530)) (node (lf 1351717) (lf 17248821409) (lf 900818890580885556) (lf 9150612004428334268512)) (node (lf 12685058197) (lf 16175177957) (lf 8265105198911463276568) (lf 93469629546504))) (node (node (node (lf 927828394321723526) (lf 882796797167697952) (lf 927828394321723526) (lf 927828394321723526)) (lf 8486430125394151096454) (lf 3178761) (lf 9150449850652492824628)) (node (lf 1286173) (lf 12618104422856248672326) (lf 3441003) (lf 136347495776314)) (node (lf 15503646887) (lf 195719848542276) (lf 1035937874518523976) (lf 1130514566271811592)) (node (lf 1581237) (lf 1085498367919587536) (lf 8264952078723155656732) (lf 1044943974328483848)))) (node (node (node (node (lf 2483101701) (lf 7305631310497920057364) (lf 2483101701) (lf 2483101701)) (lf 105565935550622) (lf 1126035161941164210) (lf 1026906483659063324)) (node (node (lf 29139004497941) (lf 114361961332816) (lf 29139004497941) (lf 29139004497941)) (lf 113263322349706) (lf 3211553) (lf 900819985864540214)) (node (lf 12819095707) (lf 6376087627) (lf 3416479) (lf 9150611986836148224064)) (node (lf 1062944631225090188) (lf 131407143526599) (lf 8412417942723020161048) (lf 16846225578))) (node (node (node (lf 1368199) (lf 1044949472692011028) (lf 1368199) (lf 1368199)) (lf 15235326147) (lf 25233924214) (lf 1116987273641410604)) (node (node (lf 118209782145171) (lf 127556503715908) (lf 118209782145171) (lf 118209782145171)) (lf 14966972619) (lf 3391803) (lf 9150548930943806783542)) (node (lf 8265006124671624773776) (lf 122609909481630) (lf 1008889888475185176) (lf 9150593984532266614870)) (node (lf 12148170899) (lf 136905372803301) (lf 83568923983896) (lf 855766401699463176))) (node (node (node (lf 11610988677) (lf 8191237156723686408214) (lf 11610988677) (lf 11610988677)) (lf 125907571875973) (lf 17248952545) (lf 819754094268170292)) (node (lf 10268876937) (lf 1728595) (lf 3490135) (lf 1117002666804314170)) (node (lf 11611185315) (lf 6913040483) (lf 963870384875814966) (lf 9150621013826612281444)) (node (lf 170432221601842) (lf 15906676909) (lf 1080947480969560088) (lf 936839991085629448))) (node (node (node (lf 10805715081) (lf 127554490204192) (lf 10805715081) (lf 10805715081)) (lf 1646665) (lf 3178765) (lf 9150485879449511854132)) (node (lf 1946378253) (lf 14967038103) (lf 3375473) (lf 900825485704495168)) (node (lf 1908903) (lf 195719848296484) (lf 1117002668079775816) (lf 137999850586134)) (node (lf 2040001) (lf 974947) (lf 819740900128636956) (lf 130857454075912))))))
set_option maxRecDepth 524288 in
private def p14550 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x144c275449d8a3e1272234c50b08d1122e285848a88cf146c23344cf8a36135a266c4cf0999131626784c48963133c25844e389ca138a26fc4e509bd135627284d489e7141427c44ed8a0a13ca269c50509a5128e28284ec8813148c204446b89fa128a204c50708110006235800088d311a4000446788ce0002147c041051d136604184d8831b013c0c6418b809e062a13bc04104ed030e01e80c2819300f4064404980760122031c04b00c5031e01e80c6818b00f406240f1809a03c213cc04104f109ee020827a84eb010413a40d981b2252a3b5c2410eed038e01580e28ed3005c3bd451d802e1de2268c0170ee9129e00b8770894b005c3b7448f802e1db2246c0170ed1122600b876a890f0aa4229447b87ba114a1f4c01d0773253423c851d091202821dbc50509490e6e22f83fc86b3118c47c432187c20ab2167c327026509f6020827c85230b541564271802e1dca136c0170ef9099e01582908313013c22584491276062207ac18507f902d627e848c802f0d6400b80b50f0a013407a41ad891e146c24380a080ef09b449b8476802f0d643d28799002e06b413880b50f4601dc3cd41ad84ce005c0d682bb059d06b63c98017832a005c05a826f0442079405a81ad0f1601dc3c7426f8f4a1e320d6c2c50f1d005e0ca81ad050a0b2400b844708920f941f383fd07720edc474872a835b06b405a89470f4a06b63cc80b50f1a087411182c100de0a143c5818d031205140c787910f12007c022847708f6146c28584d1094e09bc0d6839112c509c615d82c50f4d005e1908271002e02d43bf833b067e0d2c17e87a686b302d44a143218efe0d640ca82c9088e11241904359832a0b24138877f088e11241f283e707fa0e643c742718efe09c40ca8017016a0cec223844907ca0f9c1cd834b07f909c60ca827104ce1dfc167c41308160f941f383ad07da1e4a138c017016a1dfc19d8341067e0bc40ca828507ca0f9c1f4839104e10a7e028829e84e309c41ac82ce8eff005c163819486430f941f3839b07f901de223844907ca0f9c1cc807707f9005e00b83210f550c8e00d8056802f0c8419180170f390c8e19083230f5109be11a828504dd01de027818d0016112c224804f0312063403b814500fa069200bc04f031a005c160829e8247034405d40b5832a02d44ad80b50f421e7a05ac0b502461e3205ac0b50efd1c9e05782ee8a13147c2848408816b02d43c3811b0f1902d63c6812700ea06541f383e50f2e1e5409480b50816111c20a895907320ee43c9835b0f1e0c0c1a382f3050a1c9a4b4c01f0085259e08f878d0f42047c3cd495b80ea0e6c1f3494b811e079a3d0c04f0f4124fe04480b8897f147c25f44c78a22132a25ec4c70979144628985108a57137c272852a8f0703340e547818366072a2aac7830f0215543cd87a10f191e960bf87a481eb03d4009818d0f3515562258449009e012c0d085548f03256c3c0894b127e012c22584490f4205ec0ce495d82ae257248ec91d03912596285847b0085258e1f483e292bf10ac19984588f07257c0c7892d1286047c3c1495f92be1e124b0c1b30391257e0c7879b009a06224aec1c90962133c28c88e292b7047c4a142078372081a4acc2bb07da0f92192c3250ed5252e4968195128601d41f383e507761e7a499c07912950246048893283df08840f7821c83cf00f409181e70185254e0d9895292af12844aac50b08f5254e0e4814f040d254629184bc929f01d411040db8052036a4a6c01d0085120628e84809297012c01380629293020c1aa81408927142c249494184aa0e1a49ac51b091d06562258449126a250402581950f3206743d0c14b031906564a08935032a1e824a3c1e5044125160728138928708840f6821c928324fc49a44998a3a126249fc44b0892068449ec1a51273013c49c493b834a24e60a2818c926f146c26840f3809a03ca49ac92d0f41046e08d8229043924ce08f89109263010c497c48f0a3611da496c04f031124ae09a835a9253149427ac51f09e9249e1c3892583060e32281c069044111be2378502924709841c3492185920ab2488c04d01e923a621088e889770f9c03a821c88e711cc25d414f922212f20a6c14d029e107a290c42108eb248423a85209243108422c490d921a12f248fc1b3087e072c48ec50f0957147c255447588ea143421f491b8136072a48cc421087d245e2168458922b04c411244c788ea131c11244b3844a0784256c4c70a4612ca236c4ad044a11b426549138a42244629184a8921f06c40e54497816e0782238c471092d2436291850c921711b425b81e089bb148c26e49098a2612b2483c013002a0dca482c0b705f1240e20988f092030f7413082ac91ff11541f585210a4613fa270c5110a26138247ec42d03bd23ee02882bd04820a7a47cc20d08a5036e01d807f01b6012224ac4fd092923de0a38149083d1dde02082bd04e9050e163807681c701fc01d80e30526012209ec14300d204f226cc35105720b721acc4d10a36136219cc35908a50c963bb83250ef50cde19c8075066d0a4601d808105220122147c2b7051e09d247ac21508a523ce20a88f1841e114a477c43d06f223b628784e98a3e13a2475c3e108a523a621e84570a1a239e291852091cb109421f48e3884e10fa470c2e505ce006246fc1b90409) (q (ReplayFast.packedGroup 6 0x41e13f8089020e0b3401f803b0fc90e8e220828909aa145a083c03b070a0cec3fc4089870a09fc01f85910f2a0bb441d80890506229401f808d859a22aa045c03f1149022622180e1063a0bc40398067008200fc045887101c224fc020808911160f644034089803e110c070831d05e224fc020803d0012000c434822b100e075c42480b3021a25cc083880b03ba21ac0c883a30111022e00f893f0886010401f803d0012000c44a808b0456075c0598973020e0774428886d01a213c2045c041007a218c068854712d2110423b83c30776143449a85410a86048c1af842301160234204489580e6019c020803f10e30b74456483b8f2a20ec1418183008200fc44b483b8b220bb441d81830f2920ee01f889490730cac2a747958f2a207a416c869100d207e020803f115d1e5601f82830f2a22a2403c51302761de23cac2ed0b21165e17688608b23164419d8840875f12ac0e743ab875e10341d54587864e161a2c8c38504fe14e42a2c03f1051144e03880670a2514e6166803f10590fa60868062870b25dc020803d070a14e44324385870a25dc2c8807300e201041f4833d10710fa64bb897d0a8a03940658071008200240428539111a0fa407b80f901e221c2245c101091514e61c2853881fb165c43580fd1015165e08080f9100d16460708545870a09fc221831c870b25f414389770596010401e854501960e142c882ed10b6164e06888828b2324fc221807100ce04ec0a0822f08f616421c2c545019625f41438977059624fc0388067008200f43ca8597027605041178593019e219c1c2885a8b2725dc4be8545007a1e542cb80710196019c0a0822f02760a1c165893f00821ecc41d83858b260e14229479581a603443ca4597808200f442480cf103d164e49f844300e2019c09d8141045e164622983d90b26165c2c8836112de11022a2c97d12fe0c2c14384430a8e110428784e90a891e1e17187868a8b0b8c17782610a820ddc1b0854492ff110c04d80e10a8e110428784ab065614bc05785330f0214da4bec9770076010419d87f492f70bc419e497987c20184159433b80e601c419d4977850a01cc038803f00760cec3f0497580e20024488497383ae083c0548202927f01cc038803b06761da246cc4ab039122461af8376906324fc22047cd82b60dfa29cc07300e20cf2245c48b00a9110e222844289bf11b43c04443861214e422184df0f9a02dc18a81f50ab91f3622187cc89bf110c03881ff00ce14e4065814109be01cc038803d067a212a3e6c3150ae1137e18a84de888701c42218073067a1f322c9c3d90b251ece02087b3050a0a1c41847b3808200ec3da82810f651f36020803b11b20a143fe478f87be114a277c4ef0f1d110e039807112e625d4065807100ce25dc4ba83151122110c222803b0ed21f343fc886908a5224622280cb007604ec3fe87cd8f9a0344448413b80e2019c0a0820f027521a6039806707b20b723e6c03d10d11f0606780d110411ee601e803b0f821ee43e6497783fe05023dcc0cd0f7125d62228539863214e24b9c309067914e601f803b03f607d42998535036210b422c8525095614e40e44791842a1e4229cc157030d137e2b98539026215a225cc4df097125562a1853904d614ea26dc041007e0e6e1b483ac859b01cc033895484ef12b41124079859a0e6c26d4027804e01e402440bd858a09da044c08901790fee124841e87ef0fdc22683fa92e304c416cc4c7088104de09b82d906b525be287896d89d20dda4b5c2e3086e107a4b1c36106ed13de1b084f7079d256e0df80a703b525661b383ce84bf08541f0806103410946128825f00311e261b0837909df1e24277495782ce066a4aac3ed05b9252e4738456928f056c4b0493f8a1e12ac3c0493b86f2128e25184ae926f012c0268114892f083c025804d092d24c61b08378892f04d4089442f885e125a497c04b009e0682485c4f3098523b625f84b4902f242c29344b3884e06e4259440380960134089415387fe100c17b415182a2054c20f411f823e03c23d4c42908ad1e9e476843c8f4b11bc28a448b8916120a3d1c96509051e7e1ee83868f3b24c405d479b83061fea3ccc04308f21204191479787ba0e323c5c2bd0f151e5640c82fd102d1e4e1ff84548f23018408b478f86be0de23c6c45b0a0d1e2e120827689ef0ddc26b84f68f1312c40e4478784c20bba3c2c43706051dfe22f845283c306c40f0420b8416114a3bec26107191dee26089090f011de623084528ee31dc40e5477784960dda3bac0ad05dd1dce1b6836b00311dc6200843e898f131c112476f815e076a104c1b304111db621d851109ed0f561b083d4851708e414582748a470f84158451f80d60f921d1c49100af120402b409580c2044a049c0150126025413e839f873e0e8c20f451b86e6107a122c2450486107a289c0e50281142e15b827686a30d440a044eb803613aa283c3d908a5050e0938142893f04cc02a8481093d14164ab813289d713ac02144fd836608121f9c2b704e908ae1f983f108a502d61158452814304cc24584a08003028405a800087372554022419f85a60e6a0cdc19f08a2066a27cc2d507f9122e24580a0847f1334112423d847e08f420f44f1808624bc49f44eb88f2120402a4325802e0c92272c51309e112de28984b689af) (ReplayFast.packedGroup 6 0xfc428820b03ba02e2105c071045208620ccc07300ce03942758355100e0b72085c8cd050e235a07ec07100ce0394289813906ae007e08584528007000c020803f10f1000e001801f09b6005c069801d008200f407e8863010a0ee207ec4db002e034c00e850501e30d04105401f801203dc038801701e203e4020803f10d9000e07e800300e6019c13f82dd008200ec268803f045622ba001c4db002e034c00181990306007a0ccc00309b6005c069801d0082204c3d18054800701cc033827f01fa0b74001800b068e0664031821302e60f0c40f4347808200fc01d818707da22c207ec4db002e034c00e80fd12ca128207ec34109b6005c06980710082002409980f7068e03c407e438586a6114a1a3c347008200ec2688324868f019c07b800300c603e403880410012065c078886e84170d1c1c2405582020152050c08501410386080849e811309841c3801b88320bba00bc27f008200ec044832d002e038400d820b09a21ed429983ee841709fc10584dd807e00ec3f1420b84160cb42998794890f0b8c177440b807e00ec19d82810fb50fa63e387cb05021f2217bc7f305021fea00dc0170076006c17b803f09b613c414087de864b0d4c24342f780761ecc3db420b865a01cc0388041007a00ec0068009082a102c246829f12220c0c17983250b0103ee3d283ea81c3005c00d8089008200fc01e803b0fba1ef43d887db05e6038414087df0fc60d4c0c883e903060c1417b80fb0aa1064601d803f094a002c229805787c2062c0a9401781120cb413f8041007e00f400b805709ba0a1c4138851115a22bc070820b06aa0d4c43c80d10322114c0c182a9003d0646070803f00820fa40c182f70a62225c0c8880c8a670384105432f8a760cbc29e45058a0a010a275c35510d1137602b801b008200fc45143f189a6151c28a844080af0a14141801b007e2294141801b084a0a0c00d83f106aa015c068803f10ed0fc602b80cb050a0a0c00b801b01120cb413f803d07e21374068885d0416218226ec08b00e6019c16e88690f82082e039806705ba1114105831c80af006c141803f00ae03844124057811209fc00d8283050a1094179832d0a76015c182803f07e2229429d8017007e22a4105c041007a11141758303041608ac21b81d704050fc64198539106d015e044827f00360a0c142842505e601cc03384eb05ba20cc00d8283050a01cc033827f0112109417984eb05ba2344196853b07e2137402b44eb860a14ea26ec041007a10cc1758302884b00fc01e884e80af111413f83cd03061e5a00dc2ed007e20ac044842509ba13ac29982f30496111400d828909a6145422083050b09006e26e84eb007e006c02b82a71051015e01f8800803714cc2a283550306006c01f855901a2010c41184790322015a2acc03f103914ce01e803f102913ae26e827f007e13ac29c882889d700fc41544dd884a0a143ca442585da13aa1f8c041007a106420683028237046c13743e98012000c108821501650dfe251837e803f010401f8897101a007c1bdc1910f310bde033800307d1054e01f803b0fad03ee01d800b031e062c3d781910fa10226044815301f60d2c17b420b87e2082a17bc03b007e1f8207dc0fb02a60bdc1bd828109e10dee0a9833b807e00ec3ef42f782a600ec02080890fea01cc0388305067d054e0448041007e054c1438283060a0c4c18888ad008200f41a5835510ca223406885470a76109421d850d09ba0bdc170853c82a7022418980fb01120dec1a5834d0676005c182831105da14ec2a3842502a6114c0eb8533123e14da0a9c547007e229421282850876143c28684e909ba054c1bb83dd0a81154e441828511090dee01f82ed114d0cee1768041007a0cec14288cb10b60d3c2c9433b8676233c42e834f01a2221219dc34b06aa217c0688886811303ec0448443127e163c3cd833b0b1a108c21d850f09d21594142828304fe0bb4070853f0b2e022c03980670012000c16e822b0786075c2c5855901660d7c2a9837a8b2f0384176807300ce00f4468859705ba21a406887c1900e22222b2c03f00761f8c04484430b1e0cec2c684230876143c255879b127e03ec13f807300ce00fc01d84f105021f7c16e822b03ae15643c085648677110c13f80fb01c20c74020803d08660bac19d83028f37136c07d879b0112038413f807300ce010401f87c105ba1f5414388a28fab010401f88ac8f8314fc49f827f008200f43e08867119a0344143888f105a235a3e0c4430b1e0eec2c6842308e9154e0ad82150aa51e6e17680fb81f613ae020803f104d03ee3ca828501f620fc420834b067503ee3ca827f01f614e4142854481f71e54141828501f60d2c2a240fb807a20f440c883506aa20843e080fb12ea206a07dc2a7100603ec2754107887610242864089868202240838795807600fc3d841078682041a26dc03f008200ec3ee43ef808200ec3fb420b8012000c23084530416083c0594107820e02241c280e104fe01cc033803b07de0b743cd87d287df09fc221803b0f2a0c743ff87fb127e110c4348073007e00ec004800300160fbc22981d7016608544b98437030e05cc26d83e68f2b00ec3ca803b059a060c3ea479583061f4a26ac4410a8d041e08384d48b230da41c444f1807e00ec17687da89ab00fc0ab803b030d))) (q (ReplayFast.packedGroup 6 0x11f61eb838e88f30f0c23bc171071d002e216800a88eb0c9c2f0436786ce0f42235c3e5074d119e032806d0282100a203c111022a01ec0a0428985120ac21fdc2df080e0fea212c1b112b9021619a808488170eb41d482c504e903ee07d891887f7246c177429992660a621fcc15b08422464477850f080a23621f8c0c306050fbe46788d505061fe209dc09f025604ea1f6c43506e2107a1dcc74f064e1d5a1d1c33506621cfa1c9c3930e9a0ca43134393864e0cac310437d86fa17dc194868686fb0c9c19585f486f71834193860e869f242426b81cd069e0df21b2c36d02c60e221a7c24b01360bba1a5c93b039d0d2616083f6868f00cc177433b8f4e258a192c9591252046a080c36702010c361e183fc859b0b3447142fd85ae0d6a17bc15b05eb06c40e44247848e0fea179c23f0a590b3e0018572859b06c448e42ab856a0b7214ec12f0256178a085c10b087d0a2614f82b505650386070861084ff098c3ba4269800615f2124c0030ad108d600185788457096417783170165086607485548417004c0c641ef81ce08220f3c45d08a506b621684568333026c07381148327092414f410786ce108c083414f829e13f20c8c919121a13f20a9c4230eda25620a5c08305b904ee236890e82671444220412389ea047e28083ea823710a422a410b875e143a080c26b072503f61da838881ef13cc294845681e7000c2ab40f182d60e3a075c42111dd038609685ca81270b1404940438592010a069c3d909f102ee4b380f2817306141fb409787960a62046c2c305fa0a2a045c15b03250216215845480ab106c1d64043850a042a018c3710031008e23083f8802f052c0c5400d812e079a005c4570a4e12dc27281df080a0e52004c03100c5000e0048003007e00f401d800b05061ef2005c03d007600240018017007e1ef4142800b007a00ec246827f007e06642128845054e034c00e803f007a010c23c848100aa2012005c03d007e214a004c003001a0a0c142800b0116002400b800d019e000c005809b04fe02142438022810b00340018283001600fc1a588a7002e0034067800305e60d1a02bc2810ff1003600b80030012002c00680cd00ae102c01f803b06aa1f1202bc08504fe015c18e4085817609fc01d844505ee0b2405c400d80160024001801704fe003401180578136121a011c08d063900360058009000600ec0068547088a0c3417b853b06960402005c009002e092c0058023088a015c06685470746008c2228009002e015c066808504fe007407580e1063903ae02b8017003a008c2228009019a151c1258085000609fc182834712aa09a417a843b0a1e13a402183b508ee1504233836506ed0386178879c80af008c2228009002e002c0758057049603841f8828881c3005c00180eb00ae00fc00e83b901c20d1c1a582f310f9038600b80030012002c01180eb00ae111407040eb8176008c222800b04fe00240018017033203ac00e80cf01e2038607084e109a903c6067803f069e0d1c17988b481d709fc05d800b03320cea070c085035a14fa02bc03f0076033c3e24023801609fc00b802300ae033c05c80bb8076046c24740b980761fec0cc87ce80af0024001805706220c24046c20b0885015e00485470046002c00b8085000609fc020803d05d2003429f831d09aa143c28b84bf09c60d2419680b906560c9c1818491086e126429a80eb00a7081c29b40238016092c0048017010a09fc06680230682014c18e84d505e2145405d84d3092a11f44a6828880a7008c1a083450885008e00b80cd001214fc1888017019a002429f8547001b000c1a382f305ea11d2005c017001a0334078800b00460382005c017001a033400480f10a7e000c142834705e600fc01d800b094a1eb43f082ab069a114c0f78152801b000c1428009001a014c02b80f70005015e09d808d023600fc01d805708a5014e0068003050a03dc1ab803f0076014c02bc2ab0f59014e08d803f0076114c11680fd0f59003600182850592002c029800d00ae0aba07bc2850321023611785128013000c00b808d02460864072803f00761f14078803b007e03943e280cb010a002411580bb092612843ec813301ee03e408f87c2845700ec01f807300e20bc417987e106260cf210cc0e50196086401f803b0fbe0a9c3d64219810a00fc01d802309161f120c8c03b007e1f12091c123001b0034039829e82470234091803f00761f62091c0710322089c09141ef832e062a0c8c1ef011a086413f822b032221a4158419186a60642115c32504fe01cc03382dd045613720f7c07103de09ba10cc003011a102a091c1f30431040617987fc811b0394001828302460234080803f054e21da080c08d002e007407280cb007e21fc404818306f621ca046c12300060a0c00b80cb04fe0c4c00e803f07da023415082cd101e22cc0808055046a11fc24284cf08d60b3c14e42cd810a0b3400e803f09162042046c03f01190fb601f82a7011b023445441238006005c00e80e501960c4c1dc8043050a00fc042807300e211dc49a80b9024625ec45a43b9850a00fc43d41ad869202e419581ac868f0c14189853a84170bcc29d40b985e602ea001c01709b6000c067803d008200fc428400389b6005c0018041003a00fc01e8851010a010401f804308ee24d444e803d0082) (q (ReplayFast.packedGroup 6 0x10c647387a8881704ac26f43ed82ae254a1e3c3c3078d03e607c8224878f05ac23e43518822105c20e815103190c3605180ab00310a5e1eb830c823b04741a840f187c203c2040c29701010b1616283e48737112c26e42e188560b82121c1c107d904de2318136847308e41214369896e077a190c0b706410cbe218859102f60e6a190c1b9065d038e071848d0d210b660dc842e81c7038c188869a84a30f1c128425b8136124a071c4ad01c5085e3b5832081f70da429f40e381c61174474869a81e3096c1e380f081c7038c18882170d3203ec34d421982f6102a071c2c9042e1a641ad83050d06086409a80e30cea06ac31942198bf20ca434440e387c225e447a80e30ed20cd434442178a0a0bf409483110d36085c16c8674842f086410b83050d050866282813505f9085e28282fd098e086423b822d042d131e2fc85550cd603a43444219862616d41ec85f90cd6131c33a835904321a22263c12b098e239229dc2e5002a128217ec45f05f91416188869b095b0cb4290437982b613ba0e6c379094607320cdc18d0335047e08f8962893312641f541cd83660732202c4ad03bd0d160ad84e9095610141bc423f9232148428c8345047d0bfe09382ff0a0a083c048811686ff23a413442ff824a0872064c2ff01910afe00a8373120e0014059424583660dfa09fc2bf0d0d01de122827480db1b6409886d0808b01dc022406580ca01b409f40df87a2242c102408181be020223bc3d90efd094629d83650ee6094423b477b85ea244c0d64779842213aa3b7c26305dd1db609582d88d7f0f6c278468784760a7a00ac015000e02ca090c1211221183e12c82b28073097401c460d84261dba2fbc24b0536148a2fac839059d133e26780188bc70ab415885cb80fa018a07ec3df02d603f22cbc20f0ef10e961078230808b0a1402243a187420e9420f428f84820a3a180c77b04110bee18082fb083d090e12182ee8a7b1e0c1124081810214f22c9c12b06dd163609884de8b170a1414087f28b0b056c271458187ba09840254571842602bc49b456f85e6245a2b4c41108360e9a02ac41100a9006e130801b0a7d159e2b386e5065618122b3c329064e181a27bc2b3055e092c14d84f686f70dec19583290e1d05961b681650a7d15960b5853e836f08440b3819c813b06dc04e81ca8197032c11243d585360f52202c4050391034e1e580d2886b10d40f4456184960fea2afc3b50ab70da42acc3dd124506d60da81ca82271144089448987ba0e3a13dc2b704f5004e00980b2824b083c08940bb81761222064c12501910e262d883330b590af61b483b3071109f615e824104f903f61b480fc88ab023c0634037806e05ca221c11f12610cf627685288247048c1e7431b885a1152099c6af064e1ac2065c58b099101ce03982cf02660b3c193858080e701cc2c284430ad20b3a039c2cf000615c418d80730aca0b3a039c55b063601cc038833d059e15642af856103da032c167807100ce00f40a0856f0f7204c441080cf10951566167844303ea15622adc2cf0ab615a42af455b81360b3c221855b0ace1e0425488e712bd15962ad81b10a8f02dc197c42b102e257a18dc32f0b1a0b3c221831b0ac90cbe1678547065e110a2c7c32b059d15a600185688b1b0c5c134458b897e08222bcc25905dd152619585488ae70a0c4684565800615922b8c4430ad30c542b2c3330ae1115640b84548abf0ccc2c245598666157a2abc4610a0d15460668224859f0b3c474858e875b0ef41d642cf862a0b3a2a2c41f05d6076a291c0610a4509ce1de827288f30f5c23c454188c624aa29fc3dd0ef90e8e1ef83a28a7b00a4024453b870e0d94128453780ea0f92206c3d707861034109816f0712106c3b7453387ae117c278c2d707f9103629883d707860d9429b82610a660e3c1c381570832106c20682ef014a012c00c803d00e2087429d84f08097012c02882b08a171e2c28582ac8a7705ec0f4410f864e1cca026c04d00960194036810e8a7306cc19f453787860f5c2308903124514ce1b589408a630f5c13284788a5705d40aa40ef884203ba289c20f026a045a282c1270439140621a83ac89e303cc1348003059a1572253c9370152119a1d1c36d02ca0e221a4c3a309e21d3212bc25705ca0bba168c051094d062e1688348828b05140c544dd8226045c048826e894f08ec00c446d925a129a19fc46d03910466034833e81df10ac26e409981de044408c809883c310b40f040bd8a1602f41fb44ff837a06fc00c44f98382070c00c44bb897609ba278c3330e7913ae4ad81db037a0062060c0c10f09139625b852689a7108426944e3829e2582270c1b303621a8a087c141021d0d2e0ad834a86ff0dfc0e444dd88521d0a10fc069043d136e32b815b0d2d135e11c827885c30cd4170890489ab196c0ad869c823f13a408f42f988560be422a44d3885610b435f436f85e606b219fc06b067d00c6219841f06de00c2148c3d904b20a42268c2e509410be629582f88267257c0998526899f2384250c25305dd127e0b0816d003109ce21a817706de09cc1d64499929613fa24ac05d022d124e073811089231e4c1e8434f82b60d3a07bc0f7091f0d841e8448d864e1a22245c15b0f110b061608247053d121609885a289030a6c490447f8666046a1c5c3690715) (ReplayFast.packedGroup 6 0xa0c14388c0892722f43f4828511751226216849885031fac14087ec80fb01f43164279893e175202bc7f100ae1fd210cc1d905de08e42078419043209e21eac741066a1d3a1e8c747066a1d520b2c4d3093101f61948752805f006c2c0826107ba095c144802f00060594031806b00fa0a7c480419b89d213d40cd896281f310841e840f387b605dc1dd8493034902ae10480f90f01028e2c0801b0a7e028c05580f284d312ac13443b5803614fc1d9c0ad014a03ca1c5c01b0a7e02b4052858101e50dde1d5872686c705ac2b941a98ae20eb40d4429d878612220b7c3c30a65029e0b7853f0b02029c00d419b84960f5415640e187160a74070871a823b0f0c0cd408381060472197c3b3065d0936126836306ed0e2e308859f0262188a02dc3b5071500d61f0805b0349001e003805f006a0a22250c8c30fde0a0c45f43ad883a12820dbc44d036d08d601381a483e70eec1d641bd8ae202bc30681f312b606f411a40c58042031430644a1837a06fc0e9876f094200620aac92d02a911f623e8623064e187a23ec32b08f912e6226844f03390a66207841908d5097626e8186849f0f6416a830704b20a44159827d0531031612e824f018912ce1308488893f10e4087411982320d6a249c027030d117629b822087370a9c1cd845c84ab0dac12a879e81ab022405280d488bb118c478422782e2058c00c40a786d60db405340b5844e02d221fc2cf06b5109e109877e858f01d4163894506b5109622f86be8163096400140a78162029a1d6c45f0759107e20e807904ba1dd2053c0a7003105e60bc85008813029400140a1819a0282203c733064e1caa1d6c3d909e10eae2b881f286ff085404a433186261752087c8e90dbe1ae419881fd0baa06e439583410e520c140874341816e0cd418d433191d21b7c3958331064e0c4c39943318e061ae42ea82e10e520c143998131066215ba170c2e109720b6219dc463026a0e92186c08d075500c6171803085e3180c19586d885d317f419486ae846708cc39942d1883e0b0417482ac859f01ac03a8138859b06cc2454277864e1bea134c04105e909460ad8244849304c413b82d8846b09fc08340778832107403b42338656185a001c003093d07ce0018492839b000c22e414380060c320a0c0030ef100c60018030820f000c26740f380061dca06ac00304a1033e00182d0818b000c27f408f800613aa03cc00309f101ce00181428033000c00c407180062382033c15b0399014e0fa869e808b0f64478403d811e0312001c00303fe00f2020c1570ae500f61bf803d0a0900fe0d8842e807b07dc001403b84d2076a010c0af05990076141888a800708d40f981070006150c211843f0a1e12fc19d80f300e2007410981eb0a6a0c3c0578053080d007628280f28007007419d8107000609240388067008200fc01d8409059e050409888790f8a033c40e803d10f60bb443b80210466011417880af00e500f6038810700ce050401f80f3052a21fa00ec249075a08d42128423087e145c238803f007a00ec3de8107000601c4033884501aa05044a4801d068201e44294425807e00f401d87bd020e000c0388067084e1094422851702822524238834110a6035400e8078884f09241d6c3ad01e510960f9823501e62394183858288130c3c07943ad8262155211ac0f3046a0c3c2c382ce867703cc18380f3061e0c542fa80f30a0a07ac18782cf0a920cec12480f3061e0b3c083854d0a5e02dc09884b30a950cee28880f3800607cc2bb80f3000607ac2ae81fb0afa238c218850c859b1834134c41d05dd03ce0f980030aee03cc2b682690136000c2be8423087e143428784ab09d2158c4b081b302ae006c21180030aea0d7c204877707f509a600181f30aee15b42be8423087e143c25580f30f02158a0f9c8e903e609a411ac1fb0ad907ce2aa830711d20d04039832b075a07ec2a780af0af106a60b3860c820f07cc0018317020e08042be4107862e15ec0d483170006157408383c3007e00ec2128186820f06c42138003007e00ec2ba843d059a143c0ab84ab030e0eec2bb823506761584083457b83f203ca0d4c003062e09240d4857a875b10642078041007e0eb22b9c21500c20f840d2405381ce014a282c3070a0915b6188830900e5159e3dd82831091155618782ce8493092416783270ad9092618782488a230c3c2c74505861e01ca021c0430ff615cc46b40438086162c3fb408987ba022226ec7a10339131e31083350c3512b638683350e31127e47082ee87a310f428784f507a1064639c867d03221b72034c06900ea0b72249c41d05ca0b9c24f860c8753104420d83a880130abc00482ac880b085430482110bf60a5c30d83a38746149425f84fc874710ac22b407780ee0ec2065c0e701950df62028224852f0a5c182821506120e4a103c4bd040d0a5e1be83a310620a5a23ec3290e910df6182821504220df21d1c305042208541be820d042a0c141bd830b074625c410a847d07460c9c2cd447d86560e8e18282150746176c194859c87470c1410a809b013e0b8c17783a304c2188a1d1c215060a026c04f82e305de092c220850f09d2258c3124297842a0c142b3419b82d611f41d18297054e066a246c5e108ef0ca42d0445d82be05a400c444b844a132426584ab0a221dc2205c09f0815)))) (q (q (ReplayFast.packedGroup 6 0x1e4408a8129019501060cd84e3038a016c39084fd098a12fc26481990eb203bc020865709b606ac3af8765011a1032077c1c501dd066602d87210a5a257c3a18915061617a2077c05b0e421a5c315840b015617a4296830b01de0c4c278409580c2025426484ab097e1e040cc8208812b089409480950ae6039c1f640d5881a0f0406a419b80121a5a02dc05b03ee1a5a02dc7630dea1d4427e84c3098a13cc29683d3063e1242009c05b07c500160028012832300240cd8190829f053c3c0419b83360c642e9419b83361b741888731036606a418486b70a8e059a0d4c3110e6207c43808131033e068e1848166833f0bcc4af419b801219f20c9c3e30329062629284bf0409043e0ff81ed021d05ce0d888fc82db062412f416782ce23a43944167801219e40fa86ad02cb06c41b441618cba056c31b40ab899a12c426280aa82bf02041fe415382b6002433141458526000a02bc3ef00ae0a1414388ca828709f413d84d70559050621d851508de013a08dc14106da1562080c42b02360cf4080414184aa050c044413f8702029a01bc173006e0d1a08fc11f0bee048a077c0ef08b1019e1af8066827300cc0b9407580ea0f9a096c4ab097e036208cc2ed022d04460af816908120732015c457093200ac29240f9854a0e6a07ac0ad092901ce09a82fd05ae0f6424b8023067601cc02c82fe81b31e0412d8208801b0364006811081d3038c1b080f8818f031c19383290be1031e328832b0bdd031621884e68187143c28c84ab097e133405540bb82ee0dca058c0e9017502be25187cc814f10641d982ee811f091c2914077847a01da046c3d70782067a03bc8f70a3501ae04d802e80c71eac2294055851200b42e58063055a01ac0c9404f87d612040a9402b8592066a004c1eb014e00ac0fb821b0012013c1ec845f084e09c416b80f4809f07ec474804f0c020ca4363404f80aa013c0fd88e9005601dc046862d007618a2046c12b044a081c26580e9096e0b64182873c80ef164c304405583f207ec47485bd085a0f92027c1f703f623a438f86ab0dae06e4391836101bd00ae0fd88e900561d6c3648757007710b407b402b807600ac0fd88e900aa013c19386c680ab07ec0fc88e908e9013e09884bd11bd00ee0fd88e9064e1b9a015c1f703f623a438e83270e31008609680210262189a010c5cd025a184a00ec3e90aa60a1c00e401787b20b543074009814e07dc027801702da05840ec80b10011005e0fb8009009e031447481fb00120c3c1c9400983f607dc1868009030a06040be8017042602bc0ed83a9058a015200bc009030207e40138017004208440638956804307dc0fd81f9001206140c0817d11d2005c10d802103b606fc1d485370a3e04e4061803b011d00860fc8021001206140be844f00ee00ac133804900fe08ea03bc009002e07e40108185060a114401382b105660a3c15a829905dd00ee4178859019a220200bc1f703f200240c2817d0052012410f88a0801300240d480170042002410981fb03ee01dc04689370756086c08782710076082c0e881450a0209c41cf88b8811b02bc00440778012084c0c181bc80770a9c1528339022d005e1bb8009801200ec153801702ce084403b808d018f0d440ed40778422059c15281a2802f002401d81f700ee0084152821b09ba0e140ea8187002e22da046c2ed007700240fb81fb03f223a408c802100ee0c1401d82ef011a086c250408d83a607640fb821b04e2031a01dc40f08320b941f9829905760e9a004c1f703f607e44748119004201dc0048167042200ec176830503b6104420d8351011a15a4235851f036e0b1a046c08d089a097201dc00900420c1403b82170085002601088e900ee07e40fd81f7023200ec182821b0a021dac145808d00d61134004408d811a10fc145403b83ee07ec0fc88e90232008403b83050086086409f803b0472113c13a82c3087d04fe010830500ee07dc0fd81f911d20464021821b04de08640e982eb018d046613c86170e06164c35c40c78742061a047c5ed0b9a01ee0d585a480ef00840fc81fb03ee060c0bf816511d201dc125830500f60b2403e84d30546047c22e407b860a13440278263011e0504228844f027e0024157807b023101de10d8271060a043c177803b05ce113c063807707320a0428282c909a60e7203bc419081e01dc1d882c3059e0adc1ad4165830600840fb81fb03f2074c0eb830505da115410d810f11d209c41cb8281059205942698354873b1264275435584360a041aa82c909fd0e5e1cb839d0a8913ae27585ec8a0b21543df828310ad13fe47484ff0a0a1264317812b0e4913fe474849909d50a8e24c8760825f04bc2d0417b80560bba010c1f70042086c27f82130ae20ddc151817b114113fe0fd84f8804307ec0fb818309f2084c010804f05450c361f1821b09fd08ee1ad851f061904fe11d82a1027e10fc14f404f80de013a155c2ab056114162b3884687cb17ac07b85e6809f0f94027821b11710da6216845706d2149a280c7ef118a0a1446144ff879a2322096c12d02561c7227cc8e9072504be2f2812f0b9913c63ac83330e8513ae36780b70e8d137610d8270899f0f8c46e416582ca17b2249c3270eb9117631783290ea90eb619d845d03290a8e176820b875a076a0d0c2a304160682140c4930502) (q (ReplayFast.packedGroup 6 0x11ec209853e810f040c2d080990bd600240cc80b10b4a021c25784a9076e13cc4a883670412010407f80fb0116179a043c0870012075a058c3e100f6173410685a10132118c18780b0810f168404c807b0b9a118c2f580090332026c01781b70bce021c16685a5041a0f84058c8eb0bc208d4058406180c2144a05ac2cd010d026604c84a912a2040c00484fd033102660ab800903322584043407b80f6123410a80090332023e04a808680f701ec2f685e1011e179c0b7819a811f16940048199011b056c271808680f701ec04685e70bd6178419480f70b4102362f0807b06c611da03bc09b01e101960b58183009b09841ee879f037e095402a404581ca0d5c09e4043801219c2019c00907f203a2018c461008900860f580e880330184155897880230a5c1f08061127a097a007c011001e036a003c1ed0042001c0198019086e0b8c0c1804d000e060c0138031086e0064003818300860a5c201808f0221010e01080070066006421b82e3008601360138076808700c40038019086e0a5c171830505de129c08481110a4605b4123403180420c2c0038033003210dc171803112d601dc00482bf05dd00c60c18027830209b2010c00702d205dc1718019004e10dc00388f707c200c405f81e9016a010c21b8019017e07a41f080b506160c1409e8007006625ac0c1835d02ae0c24010887e80870f841858019014a0132018c027052e0f8400c892f0061008601080eb01c1009e003826f0302010a003c30b060e0a5c0038449033a06943d080270949001e1f08297033a001c17182430319001e14b8019000e00cc1848065079a0f6c0ce808d03da12ec0ca408d886e0b8c4b5815106e608f41774065800e00cc00c8437052e0b8c1f084d100ca25ac1b981510339019614b8449046a09b2003c3e10066006421b82e300ca25ac0468007029a02ea003c007086e00640f4806512d6023414b830500660c241718453016a119404c8151097102660798372811b019400c8437048e0bb400485230029019614b823500c9020e093894280cb09bc021c1e50949001e0038061052e0692003c007017e03f2019c787011a0c1414b816b06120bb43c781ed053a119200cc1bb0382070c032804307c2012c019830b090e006405982410a45010e18580650086070c0dd82e30066121c059809906fd0196019829705da0f84268892f00f1010e0218033852e0b8c1f0805f0ede00cc0d24043882e0a5c47583050386070414b822f00ca006418580430ae604f2032c4a700c9010e0218253045e0c2c291813c8087070418583070302078c0e181bb035e10dc17180cf04820c24181832d0106055c0f68183008600ec29087030cfe1ccc098833e8133070c09080c11221013617182ef060a0a5c030804d0f22041c04c894903420aba06dc01908ce02ca010c021025d02be05782f680ff036c03f817b009107ae3c0804e83bb002407441db92c2013a043c1d9010e013a0ecc311020505960048202820723a42e14087864e16fa01dc5d100760dd4004819902ca04fa000c1ad036210b4292852d095613d428484cd121e0f3c11b8087044a040c000403b837a07640fa803b0b75076647485d483af1e040cc417986e205e208dc58102350746474869c83430f840d0408d888e023209fc1bd03a207d40eb88e90afe1b7c0ec861707ba06fc130813f124907660ec87810952239c2af87a90081076604f833083af101c0eb819112321454286846f11ce157c29083eb06861ea439741d782de07d42068261053a055c11989190a1e12ac4b082f083a306f40e881bf05d107461e288e90d7106f60e881bd0d6507460ee849f0e6a07440ee849f0e6a002433d81b10612059c2a383190b9d0746188872c837b23a40fa8734822b116c00940e9809e03a434981f5040219840cc811506121a02074c0e90d1e108c21e850f09ea074206ac3d701a903a62af80e90d19013e0eb855f03ae1bac02786ef078606f437884230876143c25584b302ae002433481cf01360222027c1bd0de2075c211843b0a2a11bc1ee8261009e1bb20ebc6e9037a1bc4004866903ae181c19486e483af0fe4220863d0a1e13a42b9815712621bb20dec0090cd207d418c81bc818b031444841bd861213842e086a30dc20d04372415382a618e20dbc31711d20c5418781a988ea17920cdc3270bc906660cd85b7033216ac0db85b103ae16b41c4842b0379066618a81988337066c0cc80e303b206a42d941d9877e06fa0ebc1d7061216e20ebc439033107560fb80e283a7002433f406f80de0f9a0a9c1530d9503de1f080f683a30d9c07141bf8ab209842c080a6837b0b2c47f41b791d20c442dc41a98b52123c27d84c511be169c0fa81988337166419485ae833323a42dc411f88320e0c17740f1842a0184078411d82ae0af208ac2d911da237a07ec0090165020e041846109b103de1b0806109ee0b2408f40df840a037c26283ff0a5a115a078c1ef022903be1b080f70802037a065c5731272097a009c16b096602341ef88f902d6028c00483c501fa23a402080f1011a11ec14b84050196004c13587030cfe1b7c20585d48027159407e83df06d60e04078850b01de04742b2838102d6004a077c17f1161032e37186850e1a102c2ec408d81fa04740c9404180821bd202dc05b0136053a02dc061042a) (ReplayFast.packedGroup 6 0x11c02f80388067002c193847d0066031a00fc009064e014432a400f862e003c18783150725003e18a8307061e07b400782910692002c14d83cb03160a7c1398041064e0c943ad400f861e0c54232808704b200a4025830700160cdc1a4803d00ba018420f800f05de000c16f840f082a106400f806307c60b441de828d02f1018e4218893064e033417c873e801f0c3c18a8465060e0cdc1a48029007a04342298769001e1eaa030c02904e613441f1810d00c500f618a830706920cdc01482590c1e0a241398295099d00a6474831500160f8418783d909260c9c32a81ed03561c72007c53707c60374014803d001205f4139800f00f2087421a405b864e008200ac01504ad014e09a8463041a01841bf809104610136194800a807f03a400cc3270017006418c806d007e002c02686a70b8e1c14004867303620064188803f0016013435385470e1d01360ff801880170024005804d007e197a026c00b0012038c33381b901bd002e00583190031002e005805b009a04c40d8842d06f9002e029805b009a04c4005815b0a72023c00c81f50d41014e01f800b003206ac033404d801601c400c80530e9201340d5874a80e3014c005815b038a006406784a911ce07d40d686c0801701c40058011007e016c03d8131011a055c047819f0d75023e0d8833e811b002c2b9807080f701c4029805b00161cec01f86c1036210bc13484b480e3014c1118651016201b40cf864c80db0c2400c405b80b6168c046805b0b4600642ee804d0356177a02dc00b042a023a029c311003100fe0fa8018807712fc2558076803323a42c4800b00321d5401d80d50e9d00ee373800b007e00ec38c403f8dce00fc36381b900321d541ec800b08c223cc3a983610196194c46f84c103ee0d3c345403f83da1b9c38c800b007700fc329805b007500fe01d85850dcd006600c874f04c2002c00c874f0b12029c00c874f07ba249a00cc00b007e1b9c32980090d1606cc00c403f81ee1d4a01dc0090d15002e01f83130076002c01f831100f5002e2208519007e002c01d805300da171c2cd80ab03b101b6189803e80a700fc0048071007700fc029803a80cf1b0c02686c480a7019c029800b01321c64095806d013e137c373409980ce01b404f8099013a04ac225409d807e1084005871102de1c5c085815701f609841ee871302821c5204cc42100ce01b404f800b0882247c287851709d212742558345075e11c404e81b502ba026409586d48133035c04c824d08d10266241849b064603b4082406d8012019c005867300a61db4345406780a623a43104053862200fe005837b00a60cac30280670c4200fc2ff83090c320924100859a807f014c195803f00cf08fc029c00901d2002c027870f0c3a030c20584410bb60c643a6403f83ea188201dc30f000100d625a81de801723a400581ff0c4207f404386e7013e053a00cc48b0ea5002e00481ff11d21a2a000c0670622036c03381ff000209dc37e400180ce04cc00c80010c2a0024074813b0069000609980670032002407481b10016000401f84ab00760bd408e81bc807f12d447e403b8266006400480e9007604a425584bf05ee192410a80d9009d00ee00c8133044a132c25b800902e603a200cc13301ca00ec098856f066600fc0b3400b80161cbc35a8067007e059c18c803b06421b6a005c00b0032002406d865c807f0c24033401980a600643d48527096e019c184816705b200d200cc03f0c7600640294035863200ea00cc06700320c44178401980da0e44000809900320d8c0de4019842a06c427780c502ae092c01a80188133085400080670326079a036c06707920c640ff803b0da20dbc212806c80a704fc3d480bf0a5100fe04c803f00ce04fc1bc81b300a5026600480990322019c0d5830902ce02f423f831101d102f629284f506ce02f204cc03f00ce00240fa865d013206cc34f409980ce07d4004818f009a06f40b0865d039212a447383090622059c4af86b0807f00fc0de835f013200240d68525097e237c332403f80ce01340c881ab007e11cc29687a8807f019c07080e5007600fc0d140e58632019a070c067001207fc33740bd83aa1bfa000c3e1021e0004004866f0c6203840d581908003000405e40e188a211243c6806680030f8408780010c821bfc24581b30da10006224806708a200043c6819080030f840d5864b06c2036c31b81b10001036e0fa8066800306b43bd80db0a4a14b40ae81590956133429e800081b706b427281e0817b0f740de406791d2019a03bc0770f0101c6189819880cf074c03386de80df14fc130817102c6102411340678366037c39b40518eae013c03380e8809b0f5c1df845b07fa013414682550ab602f2026c06f00a20f5c1df845b07fa0a841eb83bf06ca04542988071009a0bba037c3d708b60cbc1308479077e0e1c1fa811500de029c2f140cf83b603a2060c8e9008102fe214835f09da0e5205dc087095a04ac26340b58abe09840b783c3078e046c0df824f063902c632284850ca102660ad893b05e901ae03581ce808f0c74023814481171be418983050a8204d41078463026e0b4c0fb81d101ea01240458117024a026c073830081170aa447883d10ed1021e0d4807b813217ac0048199010e15cc2d2807b016a179a03dc07b0b9a0264043820f08c6))) (q (ReplayFast.packedGroup 6 0xa009c0050d51004618c8002801b0c44001400783ea000a002c1ff0007004c01780130196000c00b8005000e002c00683450a4900360008085011d001e0028003002e056c0d9805a800b000c000805107460102001c0030012006c01e40038012000c0d3807a8007010c0fe802900030c2401f830506160c24009800d0612001c0c18027000200c40b2400180120c2c184800d005a005c001800705c600dc0a481470022092c24380050002008c00e8035091600ca000c24b001a000c00f8181030614743fd82fb0002235a008c02d0612005c0038019008d0036184803f0612000c0068011000e00b400480530086008c00e801705c6005412582ef01360d2c1b080328047019c01c8062803b03a401c81d0802b011c01c804a80230c2c184805508c20034164800705c60f6401183fd00220eec00983a500ea0882008c461045a08a4283802b04e100360048309002600341848003000e0b8c008830b04fe01240298015003e0074153803b0296253c137822f11e100ee1078118803f00b418480150022000c0038305090e01a404d80a5008a016416e800b0076007c0604045802e0ac414d803306c2048c0264015802200b40018309000e0a941548305090e01a404080a500ae052c15b82bb007624b41e680450029015e00180691222044a029c0070616014a024c3d905b60124236859702c90036185830900260c24004802d002201540018007010e0b8c02b889b030a1f4c006889880b71e24019400d841e08a443a800d01a2213202bc27f00ae025c10780170a06012428e85570912024202bc8c502fe227a02ac00700a70c240b2404781d2011c031403f8022004a016c053005a0c241c58012800f0c2401f8007015a004a003c03f000e0994243403f800e1e1c01f80a5002500fe1858007001200bc059400780120c24182801700aa026c0198361000e07b41858087007e0d2c03180610b1a014202ac05506120b8c177824b060a006400b80e904a2013a02ac309000e0c1403182e305de092c1858087002e00cc1b081ed00c224544b684c880a70c24009404b83a20244122804a809b019c1a581d08087010c0268541059207b410780530622118c019807301160eb423d80170912025c22140538622014c009404d8086020c19d40458fce000446940438622004a01dc43305c60ae415b830b07e10006141800080730b2c000402b800601fa00ec13501f1006e00d801700f203bc019401b86c6004e0268013011a006c0f984f88027004c00b804d0086007401c8033001200ec0d9848b00fa0f84215802a803b0c1427c401b89f20c1400180010182006c019401587c6005200dc00b0652024c0808038802b0f3446d401387ba13e40018261060a157c0a183130012005402d8183071a006c209818500aa09841ee8003000213e4182835900260d4c1a68045003a026402b405b84c20f741c780650111011e057805c806b06cc0d880468067017c0198215006a01dc00480e3012a016a02fc05f006a01dc03581ab00e101ae019805f00da035400b800b00b60c9c037830500d610ac19a84590a4a0024255894701c5005e4748016803f23a400f408b91d2022a04cc8e90175021e4748086812f23a40a9409391d2131a048c8e909a9023e47486e2811b23a4317407d91d217ca03dc8e90ced01e6474866c80ef23a4391407191d21d9a037c8e90eb501b6474859480d723a43a2406791d2196a031c8e90ca90186474864680bf23a432c405d91d21b2202dc8e90ded0146474863e809723a437c404791d21a92021c8e90c110106474864e807b23a431a403b91d217ea01cc8e90c3500d647486f70012038c0198039026a07b4366842d041e06cc0968034807323a400c875a806723a403e402f871600b60c181be802f005c37981b3005a1d041ea842b03121162016c305077100a6001831c802f002434a400f8016003c19383110e0d003e00486710e1a003c00b870900520d8438540298e1a108400486710882143c00b8709095613a401481c70a120fec12589630e1500a638680090ce2110428784ab0059005e38684410a1e12ac00486710052005c2e280a302ae01aa014c70d002e17142b58029005e1c22014c70d0052143c25f84ab001219c41fc864300ee1b4a017c0a909a2028c08f806e805311043864017802e1c2421c8028802f110428784ab002e15ac0048671076a055c0e782610136029c12b806e805300a4021402d92c21b4a014c70d002e0fe422086430a1e1b4c004803b0ce1005e30580090ce2027c007c8310da5000e18a830f036e000c183800b11d20c9c02786c905c21cfa001c317061e000c04d800f0882143c255800900b6002a001c25905de0b9c20e8419082a0024001853b00520a24005804b001e07b4187802f002e110428784ab062a11942298327006600e40e681970a55005e12c802905aa0a441e58041007a096401483cb00820024001801705aa0c1c00282eb005a08ac02380d307ee063404984b90302025a023c3cb060e0c5405a80170012093c499813902ee061a020c415088e09b40af82ee807b0bbc47d840f083a025c16080b880070c3c12c8029001e110428784bf09560064025800901d20084067804f0136055c17784d101e2106420e828900ba000c0ba81548073002412c83070042033c04d81570006) (q (ReplayFast.packedGroup 2 0x4400b800300160cd44634011865a138400e8013063602dc0088014803b013c19681c5002e10ac22c85250a5a12ac26680ab019e008411280250142000c00880c910b1006e0088001001a00642eb400f83621494293852d095612dc26681cb0aa20782002c005001d005e002821a802b00142e44003888a) (ReplayFast.packedGroup 1 0xe00640008003001a001435e842d001203a400d800f08ad000e00681dd001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14550 : (runProg 6 (evenMask 217) (s14550,get4 s14550 0) p14550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h5 h23 h24 h28 h30 h46 h52 h63 h64 h84 h92 h93 h102 h106 h108 h109 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u21 := (R u24 (R u23 (R u7 Z1132 7) 23) 24)
  have u19 := (R u24 (R u23 (R u7 Z1135 7) 23) 24)
  have u31 := (R u24 (R u23 (R u7 Z1137 7) 23) 24)
  have u55 := (R u24 (R u23 (R u7 Z1139 7) 23) 24)
  have u88 := (R u24 Z1182 24)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s14550 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z6888 u19 19),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u92 (R u84 Z1440 84) 92),(R u57 Z2941 57),Z4964⟩,⟨⟨(R u71 Z367 71),(R (R Z7459 u31 31) u52 52),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1819,Z3373,Z5383⟩,⟨Z663,(R u108 Z2223 108),Z3827,Z5595⟩,⟨(R u92 (R u84 Z1010 84) 92),Z2589,(R Z4590 u109 109),(R Z6244 u19 19)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z7079,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1605 u87 87) u93 93) u127 127),(R u63 (R u57 Z3019 57) 63),(R Z5034 u109 109)⟩,⟨⟨(R Z462 u42 42),(R (R (R Z7603 u19 19) u31 31) u52 52),(R Z462 u42 42),(R Z462 u42 42)⟩,(R u102 Z1951 102),Z3471,(R (R Z5423 u93 93) u109 109)⟩,⟨(R u71 Z746 71),(R u46 Z2299 46),Z3880,Z5645⟩,⟨(R Z1126 u88 88),Z2655,Z4749,(R (R Z6492 u21 21) u55 55)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z7170 u52 52),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u65 Z1698 65),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z5235⟩,⟨⟨Z538,(R Z7777 u31 31),Z538,Z538⟩,(R u71 Z2019 71),Z3593,(R Z5481 u109 109)⟩,⟨Z809,Z2454,Z4026,Z5805⟩,⟨(R u121 Z1276 121),Z2704,(R Z4819 u93 93),Z6761⟩⟩,⟨⟨⟨(R u102 Z293 102),(R Z7270 u52 52),(R u102 Z293 102),(R u102 Z293 102)⟩,(R u106 (R u102 Z1755 102) 106),(R u126 Z3305 126),Z5320⟩,⟨(R u108 (R u92 Z588 92) 108),(R u57 Z2095 57),Z3760,(R Z5552 u93 93)⟩,⟨(R u84 Z892 84),(R u57 Z2512 57),Z4362,Z5860⟩,⟨(R (R Z1364 u28 28) u31 31),(R u126 (R u102 Z2818 102) 126),(R Z4881 u109 109),(R Z6815 u19 19)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6933 u19 19),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4977 u93 93)⟩,⟨⟨(R u1 Z398 1),(R Z7466 u52 52),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1844 u44 44) u52 52),Z3413,(R (R Z5393 u109 109) u117 117)⟩,⟨Z689,(R u108 (R u106 Z2271 106) 108),Z3835,Z5619⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z2608 u122 122),(R Z4644 u109 109),(R Z6352 u19 19)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7102 u19 19),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u92 Z1638 92),(R u63 (R u57 Z3029 57) 63),Z5045⟩,⟨⟨(R u106 Z479 106),(R (R Z7610 u19 19) u52 52),(R u106 Z479 106),(R u106 Z479 106)⟩,(R u102 Z1966 102),Z3563,Z5436⟩,⟨Z758,(R u62 (R u46 Z2358 46) 62),Z3884,Z5678⟩,⟨(R u24 (R u23 Z1191 23) 24),Z2661,(R Z4785 u93 93),Z6664⟩⟩,⟨⟨⟨Z189,Z7195,Z189,Z189⟩,(R u65 Z1704 65),(R u126 Z3197 126),Z5251⟩,⟨⟨Z544,(R (R (R Z7796 u31 31) u52 52) u55 55),Z544,Z544⟩,Z2030,Z3615,Z5492⟩,⟨(R u65 Z847 65),(R (R Z2479 u44 44) u64 64),Z4062,(R Z5817 u109 109)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R u84 Z2710 84),Z4831,Z6786⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z7290 u52 52),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1767,Z3321,(R Z5333 u93 93)⟩,⟨Z609,(R u108 (R u106 Z2164 106) 108),Z3776,(R Z5566 u93 93)⟩,⟨(R u84 Z902 84),(R u121 Z2535 121),Z4422,Z5964⟩,⟨Z1393,Z2878,Z4896,(R Z6848 u31 31)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6970 u19 19) u55 55),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u126 Z1544 126),(R u121 Z2957 121),Z4985⟩,⟨⟨(R u65 Z418 65),(R Z7486 u52 52),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1857,Z3424,(R Z5399 u117 117)⟩,⟨(R Z701 u110 110),(R u108 (R u106 Z2280 106) 108),Z3860,(R Z5626 u109 109)⟩,⟨(R u24 Z1088 24),Z2613,Z4682,(R Z6428 u19 19)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7145,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1656 u88 88),(R u121 Z3046 121),Z5196⟩,⟨⟨(R u106 Z486 106),(R (R Z7617 u19 19) u55 55),(R u106 Z486 106),(R u106 Z486 106)⟩,(R (R u102 Z1975 102) u110 110),Z3570,Z5447⟩,⟨Z777,(R u63 Z2404 63),Z3982,Z5690⟩,⟨(R u57 Z1239 57),Z2665,Z4792,(R Z6735 u19 19)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z7220 u19 19),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1741,(R u126 Z3208 126),(R Z5285 u109 109)⟩,⟨⟨Z551,(R Z7810 u52 52),Z551,Z551⟩,(R u102 Z2059 102),Z3642,(R Z5509 u93 93)⟩,⟨(R u65 Z854 65),Z2489,Z4218,(R Z5830 u109 109)⟩,⟨(R u92 Z1316 92),(R (R (R (R Z2741 u21 21) u54 54) u55 55) u61 61),(R Z4845 u117 117),(R Z6794 u21 21)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z7380,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1790 u3 3) u39 39),Z3337,Z5343⟩,⟨(R Z646 u93 93),Z2189,Z3787,(R Z5570 u93 93)⟩,⟨(R u84 Z906 84),(R u121 Z2548 121),Z4478,(R Z5984 u21 21)⟩,⟨(R u92 Z1427 92),Z2916,Z4930,Z6860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z7050,(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R Z1600 u87 87) u93 93),(R u121 Z2961 121),(R Z5021 u109 109)⟩,⟨⟨Z436,(R Z7534 u31 31),Z436,Z436⟩,Z1867,Z3443,(R Z5412 u117 117)⟩,⟨(R u71 Z736 71),(R u108 (R u106 Z2284 106) 108),Z3864,(R Z5630 u109 109)⟩,⟨Z1119,Z2645,Z4735,(R (R Z6448 u19 19) u55 55)⟩⟩,⟨⟨⟨Z87,Z7155,Z87,Z87⟩,(R u65 Z1689 65),Z3071,Z5220⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R (R (R Z7659 u21 21) u31 31) u55 55),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,(R u71 Z2012 71),Z3578,Z5452⟩,⟨Z805,(R (R Z2450 u109 109) u127 127),Z4002,Z5705⟩,⟨(R u57 Z1248 57),Z2698,Z4797,Z6745⟩⟩,⟨⟨⟨(R u102 Z288 102),(R (R Z7263 u31 31) u52 52),(R u102 Z288 102),(R u102 Z288 102)⟩,(R u106 (R u102 Z1749 102) 106),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z5308 u117 117)⟩,⟨⟨(R u92 Z575 92),(R Z7830 u52 52),(R u92 Z575 92),(R u92 Z575 92)⟩,(R u102 Z2071 102),Z3689,(R Z5525 u93 93)⟩,⟨Z873,Z2500,Z4286,Z5845⟩,⟨(R u92 Z1328 92),(R u126 (R u102 Z2812 102) 126),Z4874,(R (R Z6809 u19 19) u31 31)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z7416 u19 19),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1815,Z3352,Z5354⟩,⟨Z653,(R Z2212 u44 44),Z3806,(R Z5584 u93 93)⟩,⟨Z958,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4498 u117 117),Z6012⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z2928 u88 88),(R Z4948 u117 117),Z6875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6898,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 Z1443 92),(R u57 Z2945 57),(R Z4967 u93 93)⟩,⟨⟨(R u71 Z369 71),Z7461,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1822,Z3375,(R Z5386 u117 117)⟩,⟨(R u46 Z665 46),Z2241,Z3829,Z5596⟩,⟨(R u92 (R u84 Z1011 84) 92),Z2596,Z4602,(R Z6248 u21 21)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z7082 u19 19),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1606,(R u57 Z3020 57),Z5036⟩,⟨⟨(R u106 Z470 106),(R Z7605 u19 19),(R u106 Z470 106),(R u106 Z470 106)⟩,(R u102 Z1957 102),Z3472,(R Z5424 u93 93)⟩,⟨(R u71 Z748 71),(R u46 Z2304 46),Z3881,(R Z5648 u117 117)⟩,⟨Z1127,Z2656,(R Z4776 u109 109),(R Z6576 u31 31)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R Z7171 u55 55),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,(R u65 Z1700 65),(R u108 (R u92 Z3116 92) 108),Z5238⟩,⟨⟨Z540,(R (R Z7780 u31 31) u52 52),Z540,Z540⟩,(R u71 Z2021 71),Z3594,(R Z5482 u109 109)⟩,⟨Z810,(R u46 Z2456 46),Z4030,Z5809⟩,⟨(R u121 Z1277 121),(R u84 Z2705 84),(R Z4824 u93 93),(R Z6766 u19 19)⟩⟩,⟨⟨⟨Z294,Z7273,Z294,Z294⟩,(R u106 (R u102 Z1756 102) 106),(R u126 Z3306 126),Z5325⟩,⟨(R u108 Z590 108),(R u121 (R u106 Z2112 106) 121),Z3762,(R Z5557 u93 93)⟩,⟨(R u84 Z894 84),(R u57 Z2515 57),(R Z4374 u93 93),(R Z5864 u117 117)⟩,⟨(R u92 Z1370 92),(R (R (R Z2873 u87 87) u117 117) u127 127),Z4883,(R (R Z6816 u19 19) u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6939,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u126 Z1539 126),(R u121 Z2954 121),Z4982⟩,⟨⟨(R u1 Z401 1),Z7469,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u108 Z1846 108),Z3415,(R Z5395 u109 109)⟩,⟨Z692,(R u108 (R u106 Z2272 106) 108),Z3854,(R Z5621 u117 117)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z2610 u122 122),Z4650,(R (R Z6404 u19 19) u21 21)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7105 u19 19) u52 52),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u92 Z1639 92),(R u63 (R u57 Z3030 57) 63),Z5049⟩,⟨⟨(R u106 Z481 106),(R (R Z7611 u19 19) u55 55),(R u106 Z481 106),(R u106 Z481 106)⟩,(R u102 Z1969 102),Z3564,Z5441⟩,⟨Z770,(R u62 (R u46 Z2364 46) 62),Z3885,(R Z5685 u109 109)⟩,⟨(R u24 Z1197 24),Z2662,Z4787,(R Z6708 u55 55)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z7199,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1712,(R u126 Z3199 126),(R Z5254 u117 117)⟩,⟨⟨Z546,Z7800,Z546,Z546⟩,Z2047,Z3616,Z5497⟩,⟨(R u65 Z849 65),(R u108 Z2485 108),(R Z4066 u93 93),(R Z5820 u109 109)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R u84 Z2711 84),Z4832,Z6788⟩⟩,⟨⟨⟨(R u71 Z322 71),Z7300,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1773,Z3323,(R (R Z5336 u93 93) u117 117)⟩,⟨(R (R Z621 u5 5) u15 15),(R u108 (R u106 Z2166 106) 108),Z3778,(R Z5567 u93 93)⟩,⟨(R u84 Z903 84),(R u121 Z2541 121),Z4436,Z5968⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R Z4899 u117 117),(R Z6849 u31 31)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7020 u52 52),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u126 Z1545 126),(R u121 Z2958 121),Z4989⟩,⟨⟨(R u65 Z421 65),(R Z7487 u55 55),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u108 Z1859 108),Z3425,Z5401⟩,⟨(R Z702 u110 110),(R u108 (R u106 Z2281 106) 108),Z3861,(R Z5627 u109 109)⟩,⟨(R (R (R Z1101 u21 21) u30 30) u54 54),(R (R Z2634 u52 52) u55 55),(R Z4710 u117 117),(R Z6432 u19 19)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7147,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u1 Z1663 1),(R u121 Z3058 121),(R Z5204 u117 117)⟩,⟨⟨Z487,(R (R Z7621 u19 19) u52 52),Z487,Z487⟩,(R (R u102 Z1976 102) u110 110),Z3572,Z5448⟩,⟨(R (R Z780 u8 8) u15 15),(R u63 Z2407 63),Z3986,Z5691⟩,⟨(R u57 Z1242 57),Z2694,Z4793,Z6740⟩⟩,⟨⟨⟨Z247,(R Z7222 u19 19),Z247,Z247⟩,(R u106 (R u102 Z1743 102) 106),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z5290 u109 109)⟩,⟨⟨Z557,(R (R Z7817 u52 52) u55 55),Z557,Z557⟩,(R u102 Z2067 102),Z3656,(R Z5512 u93 93)⟩,⟨(R u65 Z856 65),(R u108 Z2497 108),Z4226,(R (R Z5833 u109 109) u117 117)⟩,⟨(R u92 Z1317 92),(R (R (R (R Z2743 u21 21) u54 54) u55 55) u61 61),Z4846,Z6801⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z7398 u19 19),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1794,Z3339,(R Z5344 u109 109)⟩,⟨(R (R Z649 u93 93) u109 109),Z2207,Z3789,(R Z5575 u93 93)⟩,⟨Z915,(R Z2556 u117 117),Z4486,(R Z5996 u31 31)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z2921,Z4935,(R Z6861 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7065,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R Z1601 u87 87) u93 93) u127 127),(R u121 Z2962 121),Z5027⟩,⟨⟨Z440,(R Z7559 u52 52),Z440,Z440⟩,Z1871,Z3445,(R Z5413 u117 117)⟩,⟨(R u71 Z739 71),(R u108 Z2288 108),Z3866,Z5632⟩,⟨(R Z1123 u88 88),Z2646,(R Z4743 u109 109),(R (R Z6460 u21 21) u31 31)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z7156 u52 52),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u65 Z1692 65),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z5223 u93 93)⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z7769 u31 31),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,(R u71 Z2013 71),Z3579,(R Z5473 u109 109)⟩,⟨Z806,(R (R Z2451 u109 109) u127 127),Z4014,(R Z5789 u109 109)⟩,⟨(R u121 Z1265 121),(R u84 Z2699 84),Z4801,Z6749⟩⟩,⟨⟨⟨(R u102 Z289 102),Z7265,(R u102 Z289 102),(R u102 Z289 102)⟩,(R u102 Z1750 102),(R u126 Z3301 126),Z5310⟩,⟨⟨Z583,(R (R Z7832 u52 52) u55 55),Z583,Z583⟩,(R u102 Z2072 102),Z3691,(R Z5527 u93 93)⟩,⟨Z882,(R Z2504 u110 110),Z4306,(R Z5848 u117 117)⟩,⟨(R Z1339 u122 122),(R u126 Z2813 126),(R Z4876 u109 109),(R Z6810 u19 19)⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z7418 u19 19),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1816,Z3353,Z5357⟩,⟨Z654,(R u108 Z2217 108),Z3809,(R Z5590 u109 109)⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R Z2584 u52 52) u58 58),Z4502,Z6020⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z2929 u88 88),Z4950,(R Z6876 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z6904 u19 19),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R (R Z1469 u21 21) u30 30) u31 31) u61 61),(R u57 Z2946 57),(R (R Z4971 u93 93) u109 109)⟩,⟨⟨(R u1 Z389 1),Z7463,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1825,Z3376,Z5388⟩,⟨(R Z673 u30 30),(R u108 (R u106 Z2269 106) 108),Z3830,(R Z5617 u109 109)⟩,⟨(R u92 (R u84 Z1016 84) 92),Z2598,Z4614,(R Z6260 u31 31)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z7099 u19 19),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R u57 Z3021 57),(R Z5038 u117 117)⟩,⟨⟨(R u106 Z473 106),(R Z7607 u19 19),(R u106 Z473 106),(R u106 Z473 106)⟩,(R u102 Z1962 102),Z3531,(R Z5429 u93 93)⟩,⟨(R u71 Z749 71),Z2310,Z3882,Z5650⟩,⟨(R Z1128 u88 88),Z2659,Z4782,(R (R Z6596 u31 31) u52 52)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z7189 u19 19),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,(R u65 Z1701 65),(R u108 (R u92 Z3117 92) 108),(R Z5239 u109 109)⟩,⟨⟨Z541,(R (R Z7789 u31 31) u52 52),Z541,Z541⟩,(R u71 Z2022 71),Z3596,(R Z5485 u109 109)⟩,⟨(R u65 Z843 65),(R u46 Z2458 46),(R Z4034 u117 117),(R Z5812 u117 117)⟩,⟨Z1288,(R u84 Z2707 84),Z4829,(R Z6780 u19 19)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z7275,(R u71 Z318 71),(R u71 Z318 71)⟩,(R u106 Z1758 106),(R Z3315 u127 127),(R Z5328 u93 93)⟩,⟨(R u108 (R u92 Z591 92) 108),(R u121 (R u106 Z2117 106) 121),Z3763,(R (R Z5559 u93 93) u109 109)⟩,⟨Z897,(R u57 Z2516 57),(R Z4394 u93 93),Z5866⟩,⟨(R u92 Z1372 92),(R (R (R Z2875 u87 87) u117 117) u127 127),Z4887,(R (R Z6817 u19 19) u55 55)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6964 u19 19),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u126 Z1541 126),(R u121 Z2955 121),(R Z4983 u109 109)⟩,⟨⟨(R u1 Z402 1),Z7471,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u108 Z1849 108),Z3417,Z5397⟩,⟨Z695,(R u108 Z2274 108),Z3858,Z5623⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z2611 u122 122),Z4654,(R (R Z6416 u19 19) u31 31)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7106 u19 19) u55 55),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u92 Z1644 92),(R u63 (R u57 Z3031 57) 63),(R Z5052 u117 117)⟩,⟨⟨(R u106 Z484 106),(R Z7613 u19 19),(R u106 Z484 106),(R u106 Z484 106)⟩,(R (R u102 Z1971 102) u110 110),Z3566,Z5445⟩,⟨Z771,Z2401,Z3886,Z5687⟩,⟨(R u24 (R (R Z1208 u8 8) u20 20) 24),Z2663,Z4790,(R Z6718 u19 19)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z7210,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1715,(R u126 Z3201 126),(R Z5277 u109 109)⟩,⟨⟨Z547,(R Z7801 u52 52),Z547,Z547⟩,(R (R (R Z2052 u8 8) u38 38) u39 39),Z3619,(R Z5504 u117 117)⟩,⟨(R u65 Z851 65),(R u108 Z2486 108),Z4086,(R Z5821 u109 109)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2713,Z4836,Z6790⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z7325 u19 19),(R u71 Z324 71),(R u71 Z324 71)⟩,(R (R Z1787 u3 3) u39 39),Z3333,(R Z5338 u93 93)⟩,⟨(R (R Z625 u5 5) u15 15),(R u108 (R u106 Z2177 106) 108),Z3780,(R (R Z5568 u93 93) u117 117)⟩,⟨(R u84 Z904 84),(R u121 Z2542 121),(R Z4438 u109 109),Z5972⟩,⟨(R u92 (R u84 Z1425 84) 92),Z2910,Z4901,(R Z6851 u31 31)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7040 u19 19),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u126 Z1546 126),(R u121 Z2959 121),Z4995⟩,⟨⟨(R u65 Z422 65),(R Z7493 u19 19),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u108 Z1861 108),Z3427,Z5406⟩,⟨(R Z703 u110 110),(R u108 (R u106 Z2282 106) 108),Z3862,(R (R Z5628 u109 109) u117 117)⟩,⟨Z1108,(R (R (R Z2635 u19 19) u52 52) u55 55),(R Z4716 u117 117),(R Z6440 u19 19)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7149,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u1 Z1672 1),(R u121 Z3059 121),Z5206⟩,⟨⟨Z493,(R Z7624 u19 19),Z493,Z493⟩,(R u71 Z2007 71),Z3574,Z5449⟩,⟨Z800,(R u63 Z2413 63),Z3990,Z5696⟩,⟨(R u57 Z1244 57),(R u84 Z2696 84),(R Z4795 u117 117),Z6741⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z7257 u31 31),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,(R u102 Z1744 102),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),Z5296⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z7824,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u102 Z2068 102),Z3658,(R (R Z5513 u93 93) u109 109)⟩,⟨Z859,(R u108 Z2498 108),(R Z4240 u117 117),(R Z5835 u109 109)⟩,⟨(R u92 Z1325 92),(R (R (R Z2744 u21 21) u54 54) u61 61),Z4847,(R Z6805 u55 55)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z7406,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1813,Z3341,(R Z5348 u117 117)⟩,⟨(R (R Z651 u93 93) u109 109),Z2209,Z3803,(R Z5579 u93 93)⟩,⟨(R u84 Z945 84),Z2560,Z4490,Z6004⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z2926 u88 88),(R Z4944 u109 109),Z6866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z7069 u19 19),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1603 u87 87) u93 93) u127 127),(R u121 Z2963 121),(R Z5029 u109 109)⟩,⟨⟨Z446,(R (R Z7598 u19 19) u31 31),Z446,Z446⟩,(R (R (R Z1893 u5 5) u38 38) u39 39),Z3452,Z5415⟩,⟨(R u71 Z740 71),(R u108 Z2293 108),Z3868,Z5636⟩,⟨(R Z1124 u88 88),Z2647,Z4744,(R Z6484 u21 21)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z7164,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u65 Z1694 65),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5228 u93 93)⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z7771 u31 31),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,(R u71 Z2016 71),Z3589,Z5474⟩,⟨Z807,(R Z2452 u127 127),(R Z4018 u109 109),(R Z5794 u109 109)⟩,⟨(R u121 Z1270 121),(R u84 Z2702 84),Z4811,(R Z6751 u19 19)⟩⟩,⟨⟨⟨(R u102 Z291 102),Z7267,(R u102 Z291 102),(R u102 Z291 102)⟩,(R u106 Z1753 106),(R u126 Z3302 126),Z5315⟩,⟨⟨(R u92 Z586 92),(R (R Z7852 u52 52) u55 55),(R u92 Z586 92),(R u92 Z586 92)⟩,Z2081,Z3716,(R Z5529 u93 93)⟩,⟨Z884,Z2507,Z4322,Z5850⟩,⟨Z1341,(R u126 (R u102 Z2815 102) 126),(R Z4877 u109 109),(R Z6811 u19 19)⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z7420 u19 19),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1817,Z3355,Z5360⟩,⟨Z657,(R u108 Z2220 108),Z3823,Z5591⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R Z2585 u54 54) u58 58),Z4506,(R Z6024 u52 52)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z2930 u88 88),Z4954,(R Z6881 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z6925,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1470 u30 30) u31 31) u61 61),(R u57 Z2947 57),(R Z4972 u93 93)⟩,⟨⟨(R u1 Z396 1),Z7465,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1831,Z3412,(R Z5390 u109 109)⟩,⟨Z684,(R u108 (R u106 Z2270 106) 108),Z3833,Z5618⟩,⟨(R (R u84 Z1019 84) u88 88),(R Z2607 u122 122),(R Z4642 u109 109),(R Z6300 u19 19)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7100 u19 19),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u92 Z1633 92),(R u57 Z3022 57),Z5040⟩,⟨⟨(R u106 Z476 106),(R Z7609 u19 19),(R u106 Z476 106),(R u106 Z476 106)⟩,(R u102 Z1963 102),Z3547,(R Z5435 u109 109)⟩,⟨(R u71 Z751 71),(R u62 (R u46 Z2351 46) 62),Z3883,Z5673⟩,⟨(R u24 (R u23 Z1184 23) 24),Z2660,Z4784,Z6636⟩⟩,⟨⟨⟨(R u84 Z183 84),Z7194,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u65 Z1703 65),(R u126 Z3195 126),Z5245⟩,⟨⟨Z543,(R (R Z7794 u31 31) u52 52),Z543,Z543⟩,(R u71 Z2023 71),Z3614,(R Z5486 u109 109)⟩,⟨(R u65 Z845 65),Z2463,Z4042,Z5814⟩,⟨Z1296,(R u84 Z2708 84),(R Z4830 u109 109),Z6785⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z7276 u52 52),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1765,Z3317,(R (R Z5332 u93 93) u109 109)⟩,⟨Z599,(R u121 (R u106 Z2119 106) 121),Z3775,(R (R Z5564 u93 93) u109 109)⟩,⟨(R u84 Z901 84),(R u57 Z2518 57),(R Z4414 u93 93),(R Z5869 u117 117)⟩,⟨(R u92 Z1373 92),(R (R (R Z2877 u87 87) u117 117) u127 127),Z4892,(R (R Z6827 u21 21) u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6969 u19 19) u52 52),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u126 Z1542 126),(R u121 Z2956 121),Z4984⟩,⟨⟨(R u65 Z415 65),(R Z7472 u52 52),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1851,Z3422,Z5398⟩,⟨(R Z700 u110 110),(R u108 (R u106 Z2279 106) 108),Z3859,(R Z5625 u109 109)⟩,⟨Z1076,(R Z2612 u122 122),Z4666,(R Z6424 u19 19)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7143 u31 31) u52 52),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u92 Z1651 92),(R u57 Z3034 57),Z5054⟩,⟨⟨(R u106 Z485 106),(R (R Z7616 u19 19) u52 52),(R u106 Z485 106),(R u106 Z485 106)⟩,(R (R u102 Z1974 102) u110 110),Z3568,(R Z5446 u109 109)⟩,⟨Z774,Z2402,Z3974,Z5688⟩,⟨Z1235,Z2664,(R Z4791 u109 109),(R Z6719 u21 21)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z7219 u19 19),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u106 Z1740 106),(R u126 Z3203 126),Z5283⟩,⟨⟨Z548,Z7809,Z548,Z548⟩,(R (R Z2055 u8 8) u39 39),Z3620,Z5506⟩,⟨(R u65 Z853 65),(R u108 Z2487 108),Z4114,(R Z5826 u109 109)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z2740 u54 54) u55 55) u61 61),Z4843,(R Z6791 u52 52)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z7336 u21 21),(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R Z1788 u3 3) u39 39),Z3335,Z5340⟩,⟨Z626,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3783,(R Z5569 u93 93)⟩,⟨(R u84 Z905 84),(R u121 Z2547 121),Z4462,(R Z5980 u19 19)⟩,⟨(R u92 Z1426 92),Z2912,(R Z4929 u109 109),(R (R Z6854 u31 31) u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7046,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1547 u93 93),(R u121 Z2960 121),Z5000⟩,⟨⟨(R u65 Z424 65),(R Z7494 u19 19),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u108 Z1862 108),Z3437,Z5410⟩,⟨(R Z704 u110 110),(R u108 (R u106 Z2283 106) 108),Z3863,(R Z5629 u109 109)⟩,⟨Z1110,Z2642,Z4722,(R (R Z6444 u19 19) u52 52)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7150 u52 52),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u1 Z1677 1),(R u121 Z3060 121),Z5210⟩,⟨⟨Z503,(R (R (R Z7658 u21 21) u31 31) u52 52),Z503,Z503⟩,(R u71 Z2010 71),Z3575,Z5451⟩,⟨Z804,(R (R Z2448 u109 109) u127 127),(R Z3994 u93 93),(R Z5703 u117 117)⟩,⟨(R u57 Z1245 57),Z2697,Z4796,Z6743⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z7258 u31 31),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,(R u106 Z1746 106),(R (R u63 (R (R (R Z3233 u31 31) u55 55) u61 61) 63) u64 64),Z5305⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z7825 u52 52),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u102 Z2070 102),Z3661,(R Z5519 u93 93)⟩,⟨Z864,(R u108 Z2499 108),Z4266,Z5841⟩,⟨(R u92 Z1326 92),(R u126 Z2809 126),Z4869,(R (R Z6806 u19 19) u21 21)⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u87 87),(R Z7415 u19 19),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,Z1814,Z3351,Z5350⟩,⟨Z652,(R Z2210 u44 44),Z3805,(R (R Z5582 u93 93) u117 117)⟩,⟨(R u84 Z952 84),(R (R (R Z2581 u52 52) u54 54) u58 58),Z4494,Z6008⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z2927 u88 88),Z4945,(R Z6867 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z7075,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1604 u87 87) u127 127),(R (R u121 Z2964 121) u122 122),(R Z5030 u109 109)⟩,⟨⟨Z452,(R (R Z7600 u19 19) u31 31),Z452,Z452⟩,(R (R Z1923 u109 109) u117 117),Z3470,(R Z5419 u93 93)⟩,⟨(R u71 Z745 71),(R u46 Z2297 46),Z3875,Z5641⟩,⟨(R Z1125 u88 88),Z2651,Z4745,(R (R Z6488 u21 21) u52 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z7165 u52 52),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u65 Z1695 65),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z5233 u93 93)⟩,⟨⟨Z535,(R (R Z7774 u31 31) u52 52),Z535,Z535⟩,(R u71 Z2018 71),Z3591,Z5479⟩,⟨Z808,(R (R Z2453 u109 109) u127 127),Z4022,Z5800⟩,⟨(R u121 Z1271 121),Z2703,(R (R Z4818 u93 93) u109 109),(R Z6755 u31 31)⟩⟩,⟨⟨⟨(R u102 Z292 102),Z7269,(R u102 Z292 102),(R u102 Z292 102)⟩,Z1754,(R u126 Z3304 126),(R Z5319 u109 109)⟩,⟨(R u108 Z587 108),Z2083,Z3722,(R Z5530 u93 93)⟩,⟨(R u84 Z891 84),(R u57 Z2509 57),Z4334,Z5855⟩,⟨(R (R (R Z1363 u19 19) u28 28) u31 31),(R u126 Z2816 126),(R Z4880 u109 109),(R Z6813 u19 19)⟩⟩,⟨⟨⟨(R u71 Z365 71),(R (R Z7421 u19 19) u52 52),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1818,Z3372,Z5361⟩,⟨(R u46 Z661 46),(R u108 Z2222 108),Z3826,(R Z5594 u117 117)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R (R Z2586 u52 52) u54 54) u58 58),Z4508,(R Z6184 u19 19)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R u57 Z2939 57),(R Z4958 u109 109),(R (R Z6883 u52 52) u55 55)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14550 ok14550)
