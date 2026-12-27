import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s36509 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3490133) (lf 8560181070686570725444) (lf 548883)) (node (lf 11074289796) (lf 126453166162020) (lf 11074289796) (lf 11074289796)) (node (lf 1477237857751474244) (lf 105559827841088) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 860261) (lf 111061680865316) (lf 860261) (lf 860261))) (node (node (lf 7527046280383705464964) (lf 3441023) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 981894675969933336) (lf 7449468971) (lf 7449468971)) (node (lf 14966989007) (lf 6711590996) (lf 14966989007) (lf 14966989007)) (node (lf 974931) (lf 7453151215494289850380) (lf 974931) (lf 974931))) (node (node (lf 10256524826167014998022) (lf 1008900883591462956) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1531963) (lf 9150485866255372320796) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 1769595) (lf 122610245066955) (lf 122610245066955)) (node (lf 2089087) (lf 6051252713483388846100) (lf 2089087) (lf 2089087))) (node (node (lf 4228112407) (lf 109957874253831) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744801) (lf 1144008871808499756) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913040483) (lf 91268860657676) (lf 6913040483) (lf 6913040483)) (node (lf 3326247) (lf 8560027928508030550048) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597603) (lf 3440993) (lf 8781650092559614853200) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 774704900767711256) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663051) (lf 1144019866924908608) (lf 1663051) (lf 1663051)) (node (lf 16040960171) (lf 127554489745446) (lf 16040960171) (lf 16040960171))) (node (node (lf 1302663) (lf 105557411430411) (lf 1302663) (lf 1302663)) (node (lf 4362477615) (lf 136347495596056) (lf 4362477615) (lf 4362477615)) (node (lf 123709085573325) (lf 1144050653250650196) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859795) (lf 7453205258689818394636) (lf 1859795) (lf 1859795))) (node (node (lf 120407060603027) (lf 864793392365174842) (lf 120407060603027) (lf 120407060603027)) (node (lf 855787295844221082) (lf 8265123215508996046876) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690034775) (lf 101165002874900) (lf 53332690034775) (lf 53332690034775)) (node (lf 1148553160883421374) (lf 891813891221798932) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 53328528777241) (lf 119852807913483) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624713411) (lf 864793389747929146) (lf 13624713411) (lf 13624713411)) (node (lf 13134568226422340206628) (lf 104463537258516) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3473717) (lf 8560081973902582349860) (lf 3473717) (lf 3473717)))) (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (node (lf 59926672416805) (lf 918828887084204056) (lf 59926672416805) (lf 59926672416805)) (node (lf 42336231399437) (lf 981894675970048072) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 13289062470) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940557) (lf 136347495104523) (lf 14026940557) (lf 14026940557)) (node (lf 417827) (lf 126450683117592) (lf 417827) (lf 417827)) (node (lf 14698569875) (lf 1144034160576069722) (lf 14698569875) (lf 14698569875)) (node (lf 2089207) (lf 972870987395973132) (lf 2089207) (lf 2089207))) (node (node (lf 1279039888305635348) (lf 1116994971229945914) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 69823350956063) (lf 8043618180232095678508) (lf 69823350956063) (lf 69823350956063)) (node (lf 1008928926708908190) (lf 1103478676735262756) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3383707) (lf 882806692101259286) (lf 3383707) (lf 3383707))) (node (node (lf 8265006124671624773776) (lf 123154362794070) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 46734143692805) (lf 981886979388637242) (lf 46734143692805) (lf 46734143692805)) (node (lf 128108608643239) (lf 108861718052886) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408193) (lf 936849888971980842) (lf 3408193) (lf 3408193)))) (node (node (node (lf 42334217805837) (lf 3449251) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 1035930175722176536) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 112156897607756) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712428351662) (lf 114362497499206) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14161207443) (lf 85768618082315) (lf 14161207443) (lf 14161207443)) (node (lf 12819308711) (lf 8043618171436002656284) (lf 12819308711) (lf 12819308711)) (node (lf 16644776136) (lf 16442884116) (lf 16644776136) (lf 16644776136)) (node (lf 1040507) (lf 8191237151226128269324) (lf 1040507) (lf 1040507))) (node (node (lf 121506840682637) (lf 1008911876090232843) (lf 121506840682637) (lf 121506840682637)) (node (lf 140200551866527) (lf 8043681230626878980140) (lf 140200551866527) (lf 140200551866527)) (node (lf 123710025179297) (lf 127555697860712) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408153) (lf 7453277323980437848090) (lf 3408153) (lf 3408153))) (node (node (lf 15235080355) (lf 1035947767908483083) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 9150620990736868098106) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8781695141208057757862) (lf 90170691190816) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3195211) (lf 8781695110963702595632) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 8560226106682844512324) (lf 1204357)) (node (lf 10847144907794593103878) (lf 139646433263623) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128107132035271) (lf 981890277923536960) (lf 128107132035271) (lf 128107132035271)) (node (lf 8121032777) (lf 127554355527716) (lf 8121032777) (lf 8121032777))) (node (node (lf 90119) (lf 9059893259) (lf 90119) (lf 90119)) (node (lf 11879702699) (lf 1144024264971190296) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 119853479051348) (lf 16040714443) (lf 16040714443)) (node (lf 1007667) (lf 8191029985643268849676) (lf 1007667) (lf 1007667))) (node (node (lf 18143619768341) (lf 94567060504620) (lf 18143619768341) (lf 18143619768341)) (node (lf 32439015923739) (lf 9371864809538799108124) (lf 32439015923739) (lf 32439015923739)) (node (lf 999920078253867210) (lf 1103472078054785036) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 14093884496544902398014) (lf 828750302298767380) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10805829783) (lf 112155958018059) (lf 10805829783) (lf 10805829783)) (node (lf 106115288670369) (lf 8265123224305089069100) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892579) (lf 108861046964236) (lf 1892579) (lf 1892579)) (node (lf 3195179) (lf 891813892027105312) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483134469) (lf 3342691) (lf 2483134469) (lf 2483134469)) (node (lf 11745468587) (lf 918820090991050776) (lf 11745468587) (lf 11745468587)) (node (lf 120410416455883) (lf 918844280918343752) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040681643) (lf 108863060230186) (lf 16040681643) (lf 16040681643))) (node (node (lf 1695903) (lf 5637341195) (lf 1695903) (lf 1695903)) (node (lf 532529) (lf 6711590936) (lf 532529) (lf 532529)) (node (lf 123709085556881) (lf 1117015860944044118) (lf 123709085556881) (lf 123709085556881)) (node (lf 2040053) (lf 8560027917512914272268) (lf 2040053) (lf 2040053))) (node (node (lf 120409073868947) (lf 102263641767994) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953559227) (lf 1008892085149630492) (lf 12953559227) (lf 12953559227)) (node (lf 69825364451407) (lf 134704671129620) (lf 69825364451407) (lf 69825364451407)) (node (lf 17249018081) (lf 7674737328758622568468) (lf 17249018081) (lf 17249018081))) (node (node (lf 87046200935750735069642768) (lf 9060515924) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161600707) (lf 900822185693216826) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 114359142055956) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 8560181053094384680996) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1368199) (lf 3441009) (lf 1368199) (lf 1368199)) (node (lf 11068532859376786292772) (lf 94564711235608) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12249124497688531386380) (lf 8265123239698251857992) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906480301) (lf 14899675230) (lf 15906480301) (lf 15906480301))) (node (node (lf 936845490254913676) (lf 837755301658050588) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1532083) (lf 1144050653250650136) (lf 1532083) (lf 1532083)) (node (lf 1531270608053633044) (lf 1117015860944076896) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 206716307161192) (lf 828759097855049740) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 88521223397525) (lf 1144016568389681163) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691405487) (lf 7527136367765052981292) (lf 106115691405487) (lf 106115691405487)) (node (lf 1144036915530023070) (lf 882795695173042212) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3293453) (lf 6272613645666841002010) (lf 3293453) (lf 3293453))) (node (node (lf 2617548835) (lf 6711590923) (lf 2617548835) (lf 2617548835)) (node (lf 112713432342661) (lf 1116994970223018042) (lf 112713432342661) (lf 112713432342661)) (node (lf 135805324288199) (lf 122055857782806) (lf 135805324288199) (lf 135805324288199)) (node (lf 3522881) (lf 1044953872215113770) (lf 3522881) (lf 3522881)))) (node (node (node (lf 86321394720901) (lf 3187075) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739076749) (lf 918839882200645656) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 1117004865827684428) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449944113) (lf 130855172161606) (lf 7449944113) (lf 7449944113))) (node (node (lf 5704425491) (lf 1144000076319801372) (lf 5704425491) (lf 5704425491)) (node (lf 16577405095) (lf 864776895999770652) (lf 16577405095) (lf 16577405095)) (node (lf 52232909840411) (lf 16442982432) (lf 52232909840411) (lf 52232909840411)) (node (lf 25502367852) (lf 8781541968785162420236) (lf 25502367852) (lf 25502367852))) (node (node (lf 8117288054694580748428) (lf 1035933476472012864) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1581121) (lf 9150485875051465343020) (lf 1581121) (lf 1581121)) (node (lf 123709890961569) (lf 118760544362566) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293467) (lf 1044936278955327514) (lf 3293467) (lf 3293467))) (node (node (lf 1351717) (lf 1144034160575987723) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 900825484362317888) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908841) (lf 107762877497376) (lf 1908841) (lf 1908841)) (node (lf 3375437) (lf 936859785516154954) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 8781695121958818873412) (lf 1204359)) (node (lf 1035923583015338118) (lf 1117019160485757030) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107668906181) (lf 981890278594658368) (lf 128107668906181) (lf 128107668906181)) (node (lf 136355080093896) (lf 12349390886) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1187979) (lf 85763786211339) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 112156897542168) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 123152013983828) (lf 1712209) (lf 1712209)) (node (lf 13651140118577370775602) (lf 828747003226963980) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 50031738724379) (lf 1035922481624170540) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104749883086422042) (lf 1035913683047972892) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 999919527894007962) (lf 1103464382010146836) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 140204310388959) (lf 8781370836397368541204) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12819095707) (lf 112159514984524) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933595545776) (lf 9150593961442522431532) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859747) (lf 127552744914956) (lf 1859747) (lf 1859747)) (node (lf 3391789) (lf 1044936279357980704) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000375941) (lf 3457381) (lf 10000375941) (lf 10000375941)) (node (lf 12550791339) (lf 1008892084880637976) (lf 12550791339) (lf 12550791339)) (node (lf 14698520779) (lf 9150503904843137646664) (lf 14698520779) (lf 14698520779)) (node (lf 130857723052202) (lf 104465416306736) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 2214731789) (lf 119852807421963) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 1008926169741606936) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322190992) (lf 139646433263702) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147479) (lf 8560036924712169029644) (lf 8121147479) (lf 8121147479))) (node (node (lf 8043618171440365453450) (lf 102260353220619) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559197) (lf 1116978477548732444) (lf 12953559197) (lf 12953559197)) (node (lf 123710025195727) (lf 1044916485665652756) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162371) (lf 999917874464931860) (lf 3162371) (lf 3162371))) (node (node (lf 123708011454623) (lf 126450682986507) (lf 123708011454623) (lf 123708011454623)) (node (lf 8338874188302428700867) (lf 8486403096093294919738) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 56631493189671) (lf 130851816718356) (lf 56631493189671) (lf 56631493189671)) (node (lf 3522875) (lf 1044953871812460580) (lf 3522875) (lf 3522875)))) (node (node (node (lf 221195) (lf 3539313) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 864793387331960856) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301387) (lf 1008916274405441608) (lf 121510062301387) (lf 121510062301387)) (node (lf 13503584176538181550126) (lf 14497071166) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3422740499) (lf 918820090991050763) (lf 3422740499) (lf 3422740499)) (node (lf 12550824083) (lf 774704903452196892) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 9372063005305799114848) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775325369) (lf 882806691430170636) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 86322065875085) (lf 105558753935367) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575583) (lf 8265006130714777223212) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457250336) (lf 1044925281758674980) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244303) (lf 6272640667264605274138) (lf 3244303) (lf 3244303))) (node (node (lf 6644097059) (lf 136347495612427) (lf 6644097059) (lf 6644097059)) (node (lf 109964384813188) (lf 981886980059775034) (lf 109964384813188) (lf 109964384813188)) (node (lf 131407143526567) (lf 91269800181786) (lf 131407143526567) (lf 131407143526567)) (node (lf 3227973) (lf 1044936280431722544) (lf 3227973) (lf 3227973)))) (node (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486540) (lf 1008911876090232856) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465223) (lf 1008918473428697164) (lf 5436465223) (lf 5436465223)) (node (lf 7047094321) (lf 122059750096976) (lf 7047094321) (lf 7047094321))) (node (node (lf 5704491029) (lf 864785690750451723) (lf 5704491029) (lf 5704491029)) (node (lf 855785096216887446) (lf 8486367050803601473564) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 12765696388194831515674) (lf 16443113520) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2105533) (lf 8781559983183671934988) (lf 2105533) (lf 2105533))) (node (node (lf 8117414157133615890572) (lf 1116998268757737483) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1441187619047604256) (lf 918828888695078956) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 141302345441441) (lf 127557845344360) (lf 141302345441441) (lf 141302345441441)) (node (lf 3473693) (lf 7674755346455666966554) (lf 3473693) (lf 3473693))) (node (node (lf 6778363941) (lf 1035951068658057312) (lf 6778363941) (lf 6778363941)) (node (lf 1035941177416278150) (lf 918839882737614912) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7047274597) (lf 122056528871456) (lf 7047274597) (lf 7047274597)) (node (lf 3490125) (lf 122060287705182) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335435) (lf 3318163) (lf 1071975471858434118) (lf 1335435)) (node (lf 7046832165) (lf 1144040758518464614) (lf 7046832165) (lf 7046832165)) (node (lf 1044949476249747652) (lf 8486511185782886891584) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136355080093896) (lf 111061815083046) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1695889) (lf 102263641554968) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 119852807913496) (lf 16040452263) (lf 16040452263)) (node (lf 6510223433) (lf 126450683117652) (lf 6510223433) (lf 6510223433)) (node (lf 2007219) (lf 8191048000041778364428) (lf 2007219) (lf 2007219))) (node (node (lf 87421711769747) (lf 1144008871808172043) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911276699) (lf 1008892084881113116) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305037) (lf 1103472078591655956) (lf 15101305037) (lf 15101305037)) (node (lf 1153061708850118878) (lf 828755799856988180) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 14966841503) (lf 1144026463994478599) (lf 14966841503) (lf 14966841503)) (node (lf 4765294659) (lf 9372062976718496792620) (lf 4765294659) (lf 4765294659)) (node (lf 59930430971973) (lf 90169885884436) (lf 59930430971973) (lf 59930430971973)) (node (lf 3522861) (lf 972870989006585892) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221666949) (lf 3408231) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 1144000075715018776) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 109957874352200) (lf 1679437) (lf 1679437)) (node (lf 893029) (lf 14496956464) (lf 893029) (lf 893029))) (node (node (lf 5436088337) (lf 6711083019) (lf 5436088337) (lf 5436088337)) (node (lf 105564995960976) (lf 123152013983768) (lf 105564995960976) (lf 105564995960976)) (node (lf 5839167571) (lf 8486511200076538052698) (lf 5839167571) (lf 5839167571)) (node (lf 17114800375) (lf 7010528436916257636364) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143888236557) (lf 102261292744715) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244527) (lf 7084387488397454164012) (lf 35738356244527) (lf 35738356244527)) (node (lf 140202833862815) (lf 134704671178778) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326211) (lf 828750302432985110) (lf 3326211) (lf 3326211))) (node (node (lf 123708011454609) (lf 139647037456468) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042021443) (lf 918836585276473402) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563847118798918) (lf 91269531746326) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277119) (lf 828759099868315690) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1269899) (lf 3252619) (lf 1269899) (lf 1269899)) (node (lf 103915460059301) (lf 102260353220632) (lf 103915460059301) (lf 103915460059301)) (node (lf 112713566560397) (lf 1117002666804543560) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718415) (lf 14497120324) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013707411) (lf 85770967367708) (lf 12013707411) (lf 12013707411)) (node (lf 20669825044) (lf 9150359765465805717532) (lf 20669825044) (lf 20669825044)) (node (lf 136904298930377) (lf 9372063008604333998182) (lf 136904298930377) (lf 136904298930377)) (node (lf 136904835801273) (lf 7305766414088694906892) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 121506572230797) (lf 105558888153099) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325103) (lf 9371810775139363586092) (lf 12819325103) (lf 12819325103)) (node (lf 193520556703776) (lf 101166881923120) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162391) (lf 7305676349792728727578) (lf 3162391) (lf 3162391))) (node (node (lf 12013838499) (lf 1008926169741606923) (lf 12013838499) (lf 12013838499)) (node (lf 47834058006599) (lf 1008908577824047162) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143297191) (lf 108861986488346) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293511) (lf 8781541988576371720240) (lf 3293511) (lf 3293511)))) (node (node (node (lf 112711552835717) (lf 3539325) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719399) (lf 1144019866924613656) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 1117004865827799116) (lf 7449731147) (lf 7449731147)) (node (lf 1657385142991847472) (lf 15571026024) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10470203538) (lf 94563637493771) (lf 10470203538) (lf 10470203538)) (node (lf 1107989974287171734) (lf 900805693153017884) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122610379350171) (lf 16443293766) (lf 122610379350171) (lf 122610379350171)) (node (lf 1941725) (lf 828744804740546580) (lf 1941725) (lf 1941725))) (node (node (lf 6375612447) (lf 109960223162440) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389105) (lf 981879282807242796) (lf 106115691389105) (lf 106115691389105)) (node (lf 9445746397716005126304) (lf 82472767504396) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3211553) (lf 8560226083593100328986) (lf 3211553) (lf 3211553))) (node (node (lf 6778298373) (lf 1117015862219309152) (lf 6778298373) (lf 6778298373)) (node (lf 57729259987013) (lf 9371864829330008408128) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032807) (lf 96768029491236) (lf 8121032807) (lf 8121032807)) (node (lf 3375445) (lf 1071984267011932264) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 8560199085085080240196) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 136348502524004) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912455614661) (lf 1035933474257272896) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500738633) (lf 114360215797796) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7527046286980976582794) (lf 3473791) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 109957874253848) (lf 4228243495) (lf 4228243495)) (node (lf 16040730831) (lf 126450683002964) (lf 16040730831) (lf 16040730831)) (node (lf 974899) (lf 6272568601973985820684) (lf 974899) (lf 974899))) (node (node (lf 10256777031044682629126) (lf 1008900880973791243) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638576115755) (lf 918820091528314908) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610245066907) (lf 16443490398) (lf 122610245066907) (lf 122610245066907)) (node (lf 69826438225983) (lf 6125039689778361270292) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375596055) (lf 109957874253835) (lf 6375596055) (lf 6375596055)) (node (lf 106115557171377) (lf 94564711579692) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913024067) (lf 93467883945996) (lf 6913024067) (lf 6913024067)) (node (lf 3408169) (lf 828755800662294560) (lf 3408169) (lf 3408169)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 1071984269159415912) (lf 7158066364012550996100)) (node (lf 10994466657705893576714) (lf 837755296490422296) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 50033081294923) (lf 9150620994035402981440) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906463915) (lf 130853024677926) (lf 15906463915) (lf 15906463915))) (node (node (lf 1433735) (lf 109960223064088) (lf 1433735) (lf 1433735)) (node (lf 4362477613) (lf 139646433132568) (lf 4362477613) (lf 4362477613)) (node (lf 123709085573321) (lf 119853479051350) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859763) (lf 828752500785184780) (lf 1859763) (lf 1859763))) (node (node (lf 120409073885339) (lf 900822189384204346) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844155546) (lf 981870487385358364) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825498701915) (lf 1103486372243030036) (lf 69825498701915) (lf 69825498701915)) (node (lf 17249067257) (lf 999900282278887444) (lf 17249067257) (lf 17249067257))) (node (node (lf 53330676293661) (lf 123154362794068) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161584323) (lf 8486367067296275890234) (lf 14161584323) (lf 14161584323)) (node (lf 13134550210374361710628) (lf 107762072190996) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3506485) (lf 882806693040783396) (lf 3506485) (lf 3506485)))) (node (node (node (lf 319495) (lf 3309935) (lf 319495) (lf 319495)) (node (lf 59926672416781) (lf 94563637493784) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928820162629) (lf 109957874368584) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315497005) (lf 13557497930) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879587985) (lf 139647037456408) (lf 11879587985) (lf 11879587985)) (node (lf 417811) (lf 136347495727128) (lf 417811) (lf 417811)) (node (lf 119860928987282) (lf 9150621008329054142554) (lf 119860928987282) (lf 119860928987282)) (node (lf 2023655) (lf 8191120057635816423436) (lf 2023655) (lf 2023655))) (node (node (lf 1279039888305635340) (lf 1116994970222805003) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11732417495893935505438) (lf 837764095402262572) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1144037465621479582) (lf 792723702625468452) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3178765) (lf 1044936278686892054) (lf 3178765) (lf 3178765))) (node (node (lf 1008911880453079184) (lf 123151745466379) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55531042086981) (lf 1008908577555513402) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726957799) (lf 111060741341206) (lf 135805726957799) (lf 135805726957799)) (node (lf 3440961) (lf 999900283755282474) (lf 3440961) (lf 3440961)))) (node (node (node (lf 80999653353768227677749252) (lf 3473785) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 1116994970222805016) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 1117004865827668044) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976937) (lf 14497136710) (lf 7449976937) (lf 7449976937))) (node (node (lf 12013756563) (lf 1035913683047514123) (lf 12013756563) (lf 12013756563)) (node (lf 12819308695) (lf 837755299309240348) (lf 12819308695) (lf 12819308695)) (node (lf 136354476007624) (lf 9933119508) (lf 136354476007624) (lf 136354476007624)) (node (lf 1007707) (lf 7453376395475658784780) (lf 1007707) (lf 1007707))) (node (node (lf 103914386137229) (lf 105562176782400) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325167) (lf 8265042159511796252716) (lf 17114325167) (lf 17114325167)) (node (lf 141302345490641) (lf 118760007491646) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424537) (lf 7674638252865355120666) (lf 3424537) (lf 3424537))) (node (node (lf 12013887651) (lf 1117012562409111563) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 9372062984415078187066) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076843046387410583718) (lf 91270202834976) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244363) (lf 909831590682116158) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 999917877686157380) (lf 1335429)) (node (lf 11745419427) (lf 139647037456484) (lf 11745419427) (lf 11745419427)) (node (lf 128107668906183) (lf 105559827857472) (lf 128107668906183) (lf 128107668906183)) (node (lf 991337) (lf 130852890460196) (lf 991337) (lf 991337))) (node (node (lf 253963) (lf 9060401163) (lf 253963) (lf 253963)) (node (lf 11879702695) (lf 112155823800344) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 1035947767908483156) (lf 14966972615) (lf 14966972615)) (node (lf 811091) (lf 8781325796003048243212) (lf 811091) (lf 811091))) (node (node (lf 153933305790484) (lf 94564711235595) (lf 153933305790484) (lf 153933305790484)) (node (lf 11585104751532957909034) (lf 981870486714220572) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 999920078253867162) (lf 1103475376589717516) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 14093884496544365527102) (lf 7010483405318030360596) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12819112095) (lf 981896874993221643) (lf 12819112095) (lf 12819112095)) (node (lf 141300197695665) (lf 981879283478380588) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007363) (lf 111060070252556) (lf 15504007363) (lf 15504007363)) (node (lf 3260715) (lf 909828290536620064) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630618117) (lf 3375461) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431523) (lf 85767544340504) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893214411) (lf 8043699260418551283784) (lf 13893214411) (lf 13893214411)) (node (lf 15235375275) (lf 111062083518506) (lf 15235375275) (lf 15235375275))) (node (node (lf 1695919) (lf 9328820248) (lf 1695919) (lf 1695919)) (node (lf 401425) (lf 126450683002904) (lf 401425) (lf 401425)) (node (lf 123709085524113) (lf 1144037459110920278) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023543) (lf 6272640659568023879692) (lf 2023543) (lf 2023543))) (node (node (lf 6862900449933387776138) (lf 102260219002891) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685107373) (lf 8486511165991677591580) (lf 12685107373) (lf 12685107373)) (node (lf 69825364418639) (lf 118757188919316) (lf 69825364418639) (lf 69825364418639)) (node (lf 17249018049) (lf 972886381095862292) (lf 17249018049) (lf 17249018049))) (node (node (lf 87046201075363972919820304) (lf 6711574539) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235342531) (lf 900822185827434554) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 14496727060) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440955) (lf 8560199067492894195748) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1630343) (lf 3457393) (lf 1630343) (lf 1630343)) (node (lf 11068532859376786292748) (lf 1035922479140667416) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12249124496039062568972) (lf 981894676641169480) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1957999) (lf 15570763880) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 837755296490422283) (lf 1543675923) (lf 1543675923)) (node (lf 1466531) (lf 7084324429206577840156) (lf 1466531) (lf 1466531)) (node (lf 186922681532436) (lf 1144037459110953056) (lf 186922681532436) (lf 186922681532436)) (node (lf 25233924214) (lf 7453277316283856453644) (lf 25233924214) (lf 25233924214))) (node (node (lf 88521223397517) (lf 1144016569262653498) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691405471) (lf 864785692092792876) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843297) (lf 134704671260708) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 828750302701420570) (lf 3326221) (lf 3326221))) (node (node (lf 2885984291) (lf 126452897726550) (lf 2885984291) (lf 2885984291)) (node (lf 112163609419970) (lf 1144016568389894202) (lf 112163609419970) (lf 112163609419970)) (node (lf 135805324288167) (lf 127553416003606) (lf 135805324288167) (lf 135805324288167)) (node (lf 3547567) (lf 909828291610361904) (lf 3547567) (lf 3547567)))) (node (node (node (lf 95117487743109) (lf 3219847) (lf 95117487743109) (lf 95117487743109)) (node (lf 6936768500368374268044) (lf 105558753935384) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 1144026463994560588) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449747505) (lf 114362765934666) (lf 7449747505) (lf 7449747505))) (node (node (lf 1946361877) (lf 1144000075715018763) (lf 1946361877) (lf 1946361877)) (node (lf 16577405079) (lf 864776896133988380) (lf 16577405079) (lf 16577405079)) (node (lf 12765696389844703002698) (lf 16443015204) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2105589) (lf 972888579582279692) (lf 2105589) (lf 2105589))) (node (node (lf 8117414157133615939732) (lf 1035933474257109003) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738356162593) (lf 918828887621337132) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709890896033) (lf 1103509465611436106) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375389) (lf 7674701303260138422298) (lf 3375389) (lf 3375389))) (node (node (lf 303139) (lf 123152013983751) (lf 303139) (lf 303139)) (node (lf 927851487757353094) (lf 8043681241621995257920) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7047274597) (lf 108862389141536) (lf 7047274597) (lf 7047274597)) (node (lf 3391821) (lf 999913478834339920) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 972891882009526342) (lf 1335431)) (node (lf 3288653861) (lf 1117019159478976523) (lf 3288653861) (lf 3288653861)) (node (lf 128107668971721) (lf 8486484164185122619456) (lf 128107668971721) (lf 128107668971721)) (node (lf 16644907238) (lf 104464745218086) (lf 16644907238) (lf 16644907238))) (node (node (lf 1187975) (lf 85771235328024) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 1035940071326973976) (lf 12819226795) (lf 12819226795)) (node (lf 5436448841) (lf 1035951066443415636) (lf 5436448841) (lf 5436448841)) (node (lf 2023669) (lf 7010456379322219577356) (lf 2023669) (lf 2023669))) (node (node (lf 85231410240267290920763402) (lf 1116987274648551468) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105016045559979) (lf 1116978477548601372) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101305051) (lf 1103466581033435156) (lf 15101305051) (lf 15101305051)) (node (lf 140204310388927) (lf 6493992585651732906004) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14966579355) (lf 1035940071326973963) (lf 14966579355) (lf 14966579355)) (node (lf 9445602264933595545760) (lf 1116987273641754668) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 59930430972003) (lf 82473304375316) (lf 59930430972003) (lf 59930430972003)) (node (lf 3440941) (lf 1071957877122252832) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074117765) (lf 3506533) (lf 11074117765) (lf 11074117765)) (node (lf 12550758563) (lf 85768618082328) (lf 12550758563) (lf 12550758563)) (node (lf 14698537163) (lf 109956934828104) (lf 14698537163) (lf 14698537163)) (node (lf 129757540335786) (lf 108863462883376) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 3288473613) (lf 123154362794008) (lf 3288473613) (lf 3288473613)) (node (lf 105564995961004) (lf 119853479051288) (lf 105564995961004) (lf 105564995961004)) (node (lf 1008921229322158224) (lf 1117019159478976598) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800679) (lf 8781397853597086302220) (lf 8523800679) (lf 8523800679))) (node (node (lf 8043618172539877081226) (lf 981886979388424203) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12684992669) (lf 1144000075715608604) (lf 12684992669) (lf 12684992669)) (node (lf 140202833862875) (lf 1103512760522489876) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195139) (lf 1044953870738718740) (lf 3195139) (lf 3195139))) (node (node (lf 106113677893777) (lf 136348502523988) (lf 106113677893777) (lf 106113677893777)) (node (lf 1613893) (lf 9150485882748046737466) (lf 1613893) (lf 1613893)) (node (lf 65428391780423) (lf 84672461881366) (lf 65428391780423) (lf 65428391780423)) (node (lf 3162431) (lf 8560081975002093977638) (lf 3162431) (lf 3162431)))) (node (node (node (lf 352267) (lf 3359091) (lf 352267) (lf 352267)) (node (lf 103915728511147) (lf 900822184887795736) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724082829) (lf 8486511190180933402696) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718439) (lf 108864805060676) (lf 17114718439) (lf 17114718439))) (node (node (lf 5570224147) (lf 85770967351324) (lf 5570224147) (lf 5570224147)) (node (lf 20669939748) (lf 8043555121041219354652) (lf 20669939748) (lf 20669939748)) (node (lf 65426780905495) (lf 1117019159478976612) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303956185305) (lf 909828289194442764) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 103914386186389) (lf 105562176651328) (lf 103914386186389) (lf 103914386186389)) (node (lf 17114341567) (lf 864785693166534700) (lf 17114341567) (lf 17114341567)) (node (lf 193520556818464) (lf 1103512761596231716) (lf 193520556818464) (lf 193520556818464)) (node (lf 3260687) (lf 7453232287984164061210) (lf 3260687) (lf 3260687))) (node (node (lf 3422904355) (lf 139647037456470) (lf 3422904355) (lf 3422904355)) (node (lf 112163408068740) (lf 8486484160886587736122) (lf 112163408068740) (lf 112163408068740)) (node (lf 127008828350631) (lf 93468823470106) (lf 127008828350631) (lf 127008828350631)) (node (lf 3293509) (lf 1071957878195994672) (lf 3293509) (lf 3293509)))) (node (node (node (lf 112711552868493) (lf 3441021) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 105559827677208) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6376005711) (lf 9150593979034708475980) (lf 6376005711) (lf 6376005711)) (node (lf 1657385143260479568) (lf 127557308317776) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 5704425477) (lf 864785695783780396) (lf 5704425477) (lf 5704425477)) (node (lf 1107989974287270054) (lf 9150449837458353291292) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 104576584825607806998102042) (lf 2007224) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2007277) (lf 1044953870201847820) (lf 2007277) (lf 2007277))) (node (node (lf 2214846491) (lf 1116998270033264704) (lf 2214846491) (lf 2214846491)) (node (lf 175926222913568) (lf 9150503889449974857772) (lf 175926222913568) (lf 175926222913568)) (node (lf 9445746397716005191888) (lf 130856380227694) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3490077) (lf 972888580521803802) (lf 3490077) (lf 3490077))) (node (node (lf 303109) (lf 1035951066443415563) (lf 303109) (lf 303109)) (node (lf 1035941177349128326) (lf 8043699256020504772672) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032807) (lf 127554087092256) (lf 8121032807) (lf 8121032807)) (node (lf 3539277) (lf 127557845844072) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1597579) (lf 3342687) (lf 999917878491463760) (lf 1597579)) (node (lf 162734700625958) (lf 1144050653854679160) (lf 162734700625958) (lf 162734700625958)) (node (lf 1044953874296258756) (lf 9150593972437638709312) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16644907208) (lf 114360350015526) (lf 16644907208) (lf 16644907208))) (node (node (lf 1302667) (lf 102258473893899) (lf 1302667) (lf 1302667)) (node (lf 16040583343) (lf 123151745450008) (lf 16040583343) (lf 16040583343)) (node (lf 5436416017) (lf 136347495727188) (lf 5436416017) (lf 5436416017)) (node (lf 2023651) (lf 8781343810401557757964) (lf 2023651) (lf 2023651))) (node (node (lf 102815008792731) (lf 1144008872681259052) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911211163) (lf 85768618557468) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101304989) (lf 1103475377126588436) (lf 15101304989) (lf 15101304989)) (node (lf 1153061708850118846) (lf 7010555462912068419604) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 8191210140627843104918) (lf 1144026463994478603) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5033730115) (lf 7527136375461634375738) (lf 5033730115) (lf 5033730115)) (node (lf 57731139018789) (lf 91269397528596) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375413) (lf 8560054952304818077732) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221798021) (lf 3424615) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 837764092583575576) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921925) (lf 1035937872303784008) (lf 44535388921925) (lf 44535388921925)) (node (lf 893005) (lf 127555160834096) (lf 893005) (lf 893005))) (node (node (lf 5436219409) (lf 9328951320) (lf 5436219409) (lf 5436219409)) (node (lf 105564995944592) (lf 1035951066443415576) (lf 105564995944592) (lf 105564995944592)) (node (lf 6107603027) (lf 9150593986731289870426) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 7305676342096147333132) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944730714125) (lf 102263910334522) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244511) (lf 7379535393577343860780) (lf 35738356244511) (lf 35738356244511)) (node (lf 140202699612367) (lf 1103509462390210586) (lf 140202699612367) (lf 140202699612367)) (node (lf 3449251) (lf 7010483406417541988374) (lf 3449251) (lf 3449251))) (node (node (lf 864779649745649808) (lf 139646433132555) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 46734412161093) (lf 9150503897146556252218) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798886) (lf 96767089967126) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309887) (lf 972874287944171562) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1400971) (lf 3375481) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 981886979388424216) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 1144024264971419720) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718383) (lf 122058944790596) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161191059) (lf 85767678558219) (lf 14161191059) (lf 14161191059)) (node (lf 12819308723) (lf 7379535384781250838556) (lf 12819308723) (lf 12819308723)) (node (lf 136354476007624) (lf 134701583917098) (lf 136354476007624) (lf 136354476007624)) (node (lf 9445854497302812360920) (lf 7453340366678639755276) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 88521223348365) (lf 981890277923356683) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819325087) (lf 7527172396562072010796) (lf 12819325087) (lf 12819325087)) (node (lf 123710025212121) (lf 108864000188486) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211543) (lf 7453250302382673575962) (lf 3211543) (lf 3211543))) (node (node (lf 15235063971) (lf 1008926172627337306) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 1035930175722520634) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805189808295) (lf 111061009776666) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342663) (lf 972891880533131312) (lf 3342663) (lf 3342663)))) (node (node (node (lf 112711552966797) (lf 3359103) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228259887) (lf 918844280247222296) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 1144026463994675276) (lf 6375989319) (lf 6375989319)) (node (lf 1657384043480219696) (lf 127558247841886) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10000416900) (lf 94567328809004) (lf 10000416900) (lf 10000416900)) (node (lf 1107989973884518550) (lf 8043681221830785957916) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 121510733439179) (lf 16443326538) (lf 121510733439179) (lf 121510733439179)) (node (lf 1941693) (lf 7305586274501646270484) (lf 1941693) (lf 1941693))) (node (node (lf 2080595991) (lf 109956800512011) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389089) (lf 1008900880974118956) (lf 106115691389089) (lf 106115691389089)) (node (lf 9445746397715736690848) (lf 84671790792716) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3277089) (lf 8781587012478017601562) (lf 3277089) (lf 3277089))) (node (node (lf 94569074278532) (lf 1144037459715145824) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874311) (lf 105558888316992) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274569) (lf 12349374500) (lf 7047274569) (lf 7047274569)) (node (lf 3391829) (lf 8560172060188781084734) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 1106053) (lf 3424599) (lf 972891881875308612) (lf 1106053)) (node (lf 11544076420) (lf 136347495727115) (lf 11544076420) (lf 11544076420)) (node (lf 119310502125765) (lf 1116998268757901376) (lf 119310502125765) (lf 119310502125765)) (node (lf 8121032805) (lf 14496858148) (lf 8121032805) (lf 8121032805))) (node (node (lf 7527046286980775231620) (lf 3506559) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 1035937872303685656) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 136347495612500) (lf 13893198023) (lf 13893198023)) (node (lf 1007715) (lf 7010438364923710062604) (lf 1007715) (lf 1007715))) (node (node (lf 10671546515) (lf 1008900883859898412) (lf 10671546515) (lf 10671546515)) (node (lf 34638576115739) (lf 8043699236229295472668) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245001371) (lf 16443572328) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093884496544902529118) (lf 6272613642368306118676) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6375858207) (lf 1117002668079775816) (lf 6375858207) (lf 6375858207)) (node (lf 106115557171361) (lf 1116987273641639980) (lf 106115557171361) (lf 106115557171361)) (node (lf 6913024035) (lf 96766418878476) (lf 6913024035) (lf 6913024035)) (node (lf 3457321) (lf 828759099197227040) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 10994520702000933650442) (lf 864776894657298456) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 99739700883462732043010058) (lf 9372062987713613070400) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040878283) (lf 96768432144426) (lf 16040878283) (lf 16040878283))) (node (node (lf 1695879) (lf 112155286503435) (lf 1695879) (lf 1695879)) (node (lf 401453) (lf 119852807929880) (lf 401453) (lf 401453)) (node (lf 123709085556937) (lf 1117012562409111638) (lf 123709085556937) (lf 123709085556937)) (node (lf 1728691) (lf 7453223273088327909388) (lf 1728691) (lf 1728691))) (node (node (lf 120407194820755) (lf 918836583665713159) (lf 120407194820755) (lf 120407194820755)) (node (lf 846779546229620890) (lf 8486484144393913319452) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 69825498701911) (lf 1103492969312894996) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249067233) (lf 1044936278552674324) (lf 17249067233) (lf 17249067233))) (node (node (lf 53330676293657) (lf 123151745449995) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235326147) (lf 9150449853951027707962) (lf 15235326147) (lf 15235326147)) (node (lf 13134568224772871192612) (lf 108861583835156) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3522869) (lf 1044936279626416164) (lf 3522869) (lf 3522869)))) (node (node (node (lf 581639) (lf 3375473) (lf 581639) (lf 581639)) (node (lf 59926403915789) (lf 94563771711512) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 1117002666804428872) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941709) (lf 13960151120) (lf 1941709) (lf 1941709))) (node (node (lf 14027071633) (lf 774704900767711243) (lf 14027071633) (lf 14027071633)) (node (lf 3959840803) (lf 139646433263640) (lf 3959840803) (lf 3959840803)) (node (lf 186922681647172) (lf 9372063002007264231514) (lf 186922681647172) (lf 186922681647172)) (node (lf 2039929) (lf 8560054939110678544396) (lf 2039929) (lf 2039929))) (node (node (lf 1279038238836817932) (lf 1116994971498381370) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11732696719070832476190) (lf 9150422824656682041388) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 9371954918371161129118) (lf 134702523777060) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195149) (lf 1044953870872936470) (lf 3195149) (lf 3195149))) (node (node (lf 1008911880453062800) (lf 6711590919) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 97926681079912863791333380) (lf 102261292957754) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777095) (lf 114359276273686) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473729) (lf 8560172049193664806954) (lf 3473729) (lf 3473729)))) (node (node (node (lf 81000833945388945089052676) (lf 3506553) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 1144016568389681176) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 1144026463994544204) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976913) (lf 122059079008326) (lf 7449976913) (lf 7449976913))) (node (node (lf 14161240211) (lf 1116978478555529244) (lf 14161240211) (lf 14161240211)) (node (lf 16577454265) (lf 9150422815860589019164) (lf 16577454265) (lf 16577454265)) (node (lf 136354476007624) (lf 16442900502) (lf 136354476007624) (lf 136354476007624)) (node (lf 1007675) (lf 8191246158425383026700) (lf 1007675) (lf 1007675))) (node (node (lf 121506572181645) (lf 105559827677195) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325151) (lf 900814490185564204) (lf 17114325151) (lf 17114325151)) (node (lf 123710025113761) (lf 118760410144836) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522841) (lf 909828290133966874) (lf 3522841) (lf 3522841))) (node (node (lf 15235113123) (lf 1117012563684425818) (lf 15235113123) (lf 15235113123)) (node (lf 113812943986883) (lf 7527172407557188288576) (lf 113812943986883) (lf 113812943986883)) (node (lf 9076870068535266164902) (lf 96767761055776) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260747) (lf 909834889216999492) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1044953873959944260) (lf 1597573)) (node (lf 15503515811) (lf 139646433263627) (lf 15503515811) (lf 15503515811)) (node (lf 119311039013061) (lf 1116998268757917760) (lf 119311039013061) (lf 119311039013061)) (node (lf 860233) (lf 93469628776486) (lf 860233) (lf 860233))) (node (node (lf 385035) (lf 126452897726475) (lf 385035) (lf 385035)) (node (lf 12819243183) (lf 112155958018072) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 1117012562409111636) (lf 16040714439) (lf 16040714439)) (node (lf 811059) (lf 6051225687487578062860) (lf 811059) (lf 811059))) (node (node (lf 153933775577108) (lf 94567328940076) (lf 153933775577108) (lf 153933775577108)) (node (lf 11585104751532957909018) (lf 1008892084881096732) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 999920078253801626) (lf 1103478675124649996) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 141304358887647) (lf 972865490374623252) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14966595743) (lf 1008918473160097803) (lf 14966595743) (lf 14966595743)) (node (lf 141300197695649) (lf 9150566939844758159404) (lf 141300197695649) (lf 141300197695649)) (node (lf 15504007331) (lf 114358605185036) (lf 15504007331) (lf 15504007331)) (node (lf 3309867) (lf 936849888300892192) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483200005) (lf 3391845) (lf 2483200005) (lf 2483200005)) (node (lf 11611234467) (lf 85767678558232) (lf 11611234467) (lf 11611234467)) (node (lf 120410282221763) (lf 918844281857867848) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857723248842) (lf 14496907306) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 7600842271574581133446) (lf 9060401176) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751783085) (lf 136347495612440) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229322191048) (lf 126450683117654) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8523817079) (lf 7305658327697637818380) (lf 8523817079) (lf 8523817079))) (node (node (lf 8043492070650799079562) (lf 102263910203450) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685107357) (lf 9150593952646429409308) (lf 12685107357) (lf 12685107357)) (node (lf 105785658228184424395685918) (lf 1103503964429336596) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17248821441) (lf 8191246162823429537812) (lf 17248821441) (lf 17248821441))) (node (node (lf 106113677910173) (lf 9328951380) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161633475) (lf 8043681238323460374586) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 122055723565076) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473723) (lf 972891879727824932) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1138699) (lf 3482023) (lf 1138699) (lf 1138699)) (node (lf 11068532857727317475340) (lf 1116987273641295896) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12249124497688531337228) (lf 8486484168583169130568) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8523735143) (lf 15973417070) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812111379) (lf 864776894657298443) (lf 1812111379) (lf 1812111379)) (node (lf 1466515) (lf 7379472334386467536924) (lf 1466515) (lf 1466515)) (node (lf 52232641470487) (lf 9150621011627589025888) (lf 52232641470487) (lf 52232641470487)) (node (lf 25233924200) (lf 972874285930905612) (lf 25233924200) (lf 25233924200))) (node (node (lf 103914654638235) (lf 900825487650652224) (lf 103914654638235) (lf 103914654638235)) (node (lf 140200686117051) (lf 864785692227010604) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332689952801) (lf 1103503965503078436) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162383) (lf 7010483408616565243930) (lf 3162383) (lf 3162383))) (node (node (lf 2886000675) (lf 126450683002891) (lf 2886000675) (lf 2886000675)) (node (lf 918844288368394372) (lf 102261292974138) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608413863) (lf 87971265249306) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178821) (lf 936849889374634032) (lf 3178821) (lf 3178821)))) (node (node (node (lf 112709673787525) (lf 3375485) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709976289488486564) (lf 105558888153112) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898083468) (lf 981896875664425036) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315726417) (lf 127556905664586) (lf 7315726417) (lf 7315726417))) (node (node (lf 46731190542357) (lf 837764092583575563) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819259559) (lf 8043645193033766928412) (lf 12819259559) (lf 12819259559)) (node (lf 12765696389844703002650) (lf 16443031590) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2105581) (lf 8191264172823892541452) (lf 2105581) (lf 2105581))) (node (node (lf 8117414157133615939724) (lf 1035933476740448320) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 175926223028272) (lf 918828887755554860) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345441489) (lf 118761215451216) (lf 141302345441489) (lf 141302345441489)) (node (lf 3391773) (lf 8560172040397571784730) (lf 3391773) (lf 3391773))) (node (node (lf 6778298403) (lf 123154362826848) (lf 6778298403) (lf 6778298403)) (node (lf 8486430125394151096454) (lf 900825485301841984) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 114359947362336) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440973) (lf 1044949475108126800) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1597575) (lf 3211615) (lf 999917877820375110) (lf 1597575)) (node (lf 7046750245) (lf 1117019160754192486) (lf 7046750245) (lf 7046750245)) (node (lf 8560262142083443769540) (lf 9150566950839874437184) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638249672) (lf 107763280150566) (lf 15638249672) (lf 15638249672))) (node (node (lf 1302673) (lf 94567060045848) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 1117004865827602456) (lf 16040452267) (lf 16040452267)) (node (lf 6510223437) (lf 1117015860944044116) (lf 6510223437) (lf 6510223437)) (node (lf 2007267) (lf 7453178237092054122508) (lf 2007267) (lf 2007267))) (node (node (lf 85232590831888008332066826) (lf 1116987273641295883) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105016045559963) (lf 1144000075715477532) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832853197) (lf 1103469879568367636) (lf 14832853197) (lf 14832853197)) (node (lf 140204310257855) (lf 828752501322055700) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12819095703) (lf 1117004865827602443) (lf 12819095703) (lf 12819095703)) (node (lf 9445602264933595480224) (lf 1144008871808630828) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 57731139264581) (lf 84672327663636) (lf 57731139264581) (lf 57731139264581)) (node (lf 3457325) (lf 1044953871544025120) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221601413) (lf 3539301) (lf 13221601413) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 1035913683047514136) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698504387) (lf 981894675970031688) (lf 14698504387) (lf 14698504387)) (node (lf 130857051963562) (lf 111062486171696) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 5435957261) (lf 123151744958475) (lf 5435957261) (lf 5435957261)) (node (lf 97318457409680) (lf 1117012562409111576) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008921229187940496) (lf 1144050653250650198) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523800663) (lf 6494019602851450667020) (lf 8523800663) (lf 8523800663))) (node (node (lf 1286173) (lf 1008908580172857402) (lf 1286173) (lf 1286173)) (node (lf 864795044787617948) (lf 9150620974244193681436) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123710025195679) (lf 765696607303057434) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227907) (lf 5903651740395191353366) (lf 3227907) (lf 3227907))) (node (node (lf 123705863938193) (lf 136347495596043) (lf 123705863938193) (lf 123705863938193)) (node (lf 46734143692867) (lf 918836584202731578) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029808136231) (lf 87970996813846) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211583) (lf 999917875672891430) (lf 3211583) (lf 3211583)))) (node (node (node (lf 614411) (lf 3391859) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 918836583665713176) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849541) (lf 9150593976835685220424) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911055) (lf 111063828348996) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 85767544340491) (lf 10134659219) (lf 10134659219)) (node (lf 20669939732) (lf 8264916049926136627228) (lf 20669939732) (lf 20669939732)) (node (lf 12618104422856248672326) (lf 1144040757645852772) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141303956185273) (lf 936849886958714892) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121506572230805) (lf 105558753935371) (lf 121506572230805) (lf 121506572230805)) (node (lf 140200686117039) (lf 8486367059599694495788) (lf 140200686117039) (lf 140200686117039)) (node (lf 1585320401457250336) (lf 1103478677137915946) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293455) (lf 6494019610548032061466) (lf 3293455) (lf 3293455))) (node (node (lf 11208532131) (lf 139646433148939) (lf 11208532131) (lf 11208532131)) (node (lf 112163609419908) (lf 9150566947541339553850) (lf 112163609419908) (lf 112163609419908)) (node (lf 135805726941383) (lf 12349292570) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211591) (lf 8560172052492199690288) (lf 3211591) (lf 3211591)))) (node (node (node (lf 95118293049477) (lf 3473789) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 1035933474257109016) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449747535) (lf 9371954907919625748556) (lf 7449747535) (lf 7449747535)) (node (lf 1657385143260479536) (lf 130855843250256) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 85771907383428) (lf 918828887084204043) (lf 85771907383428) (lf 85771907383428)) (node (lf 1107989974287270038) (lf 7527172387765978988572) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122610379350227) (lf 16443228222) (lf 122610379350227) (lf 122610379350227)) (node (lf 2007261) (lf 8781695091172493295628) (lf 2007261) (lf 2007261))) (node (node (lf 2214846487) (lf 1144019867529101376) (lf 2214846487) (lf 2214846487)) (node (lf 106115691421873) (lf 9371864818334892130348) (lf 106115691421873) (lf 106115691421873)) (node (lf 8302034753247350751392) (lf 1103509466953613406) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522845) (lf 8560199061995336056858) (lf 3522845) (lf 3522845))) (node (node (lf 827429) (lf 1117015861950873696) (lf 827429) (lf 827429)) (node (lf 1646665) (lf 918839883811356736) (lf 1646665) (lf 1646665)) (node (lf 7047274569) (lf 91270471270436) (lf 7047274569) (lf 7047274569)) (node (lf 3178833) (lf 1044957171689521246) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335443) (lf 3375457) (lf 1044953874765250640) (lf 1335443)) (node (lf 162734700625956) (lf 1144050653250650123) (lf 162734700625956) (lf 162734700625956)) (node (lf 1044953874766045382) (lf 1035933474257403968) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16040960227) (lf 14496874534) (lf 16040960227) (lf 16040960227))) (node (node (lf 1433739) (lf 102263909990424) (lf 1433739) (lf 1433739)) (node (lf 8781505959783715651750) (lf 6711574552) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553310987325458780586000) (lf 139646433263700) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023635) (lf 6272613637970259607564) (lf 2023635) (lf 2023635))) (node (node (lf 120407194837147) (lf 864793392096739386) (lf 120407194837147) (lf 120407194837147)) (node (lf 102816351084699) (lf 1035913683047989276) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832738461) (lf 792714906532446228) (lf 14832738461) (lf 14832738461)) (node (lf 1153061708849987774) (lf 972874286467776532) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1318945) (lf 9060401236) (lf 1318945) (lf 1318945)) (node (lf 5033746499) (lf 864793388674187322) (lf 5033746499) (lf 5033746499)) (node (lf 59930162274341) (lf 96766955749396) (lf 59930162274341) (lf 59930162274341)) (node (lf 3391797) (lf 828759099465662500) (lf 3391797) (lf 3391797)))) (node (node (node (lf 882795696851353733) (lf 3457383) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 24741897609229) (lf 864785690750451736) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 1117002666804412488) (lf 44535388921869) (lf 44535388921869)) (node (lf 892973) (lf 12752191550) (lf 892973) (lf 892973))) (node (node (lf 10805715085) (lf 126452897726488) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 1117015860944044056) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 1035947767908565082) (lf 6107619411) (lf 6107619411)) (node (lf 2040055) (lf 7453250294686092181516) (lf 2040055) (lf 2040055))) (node (node (lf 18143888187405) (lf 1035930175722176523) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956091) (lf 7527109346167288709164) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202699612319) (lf 101165808181280) (lf 140202699612319) (lf 140202699612319)) (node (lf 3482023) (lf 8560027923010472411158) (lf 3482023) (lf 3482023))) (node (node (lf 1008894837821505680) (lf 119855827861590) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 55530505183301) (lf 9371864826031473524794) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777123) (lf 12349259798) (lf 131407277777123) (lf 131407277777123)) (node (lf 3350935) (lf 8560081977201117233194) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1663115) (lf 3408249) (lf 1663115) (lf 1663115)) (node (lf 130303739125901) (lf 1008908577555300376) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724033677) (lf 9150620998433449492552) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773452495) (lf 127556503011396) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10403111059) (lf 981870486713761803) (lf 10403111059) (lf 10403111059)) (node (lf 12416606375) (lf 7527109337371195686940) (lf 12416606375) (lf 12416606375)) (node (lf 15034163400) (lf 134703731400778) (lf 15034163400) (lf 15034163400)) (node (lf 9445854497302812360888) (lf 8191210129628363997196) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 103914654638229) (lf 981890281211904064) (lf 103914654638229) (lf 103914654638229)) (node (lf 17114325179) (lf 900814489111822380) (lf 17114325179) (lf 17114325179)) (node (lf 123710025212113) (lf 16443441336) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227927) (lf 7674611231267590848538) (lf 3227927) (lf 3227927))) (node (node (lf 11476983971) (lf 119853479051275) (lf 11476983971) (lf 11476983971)) (node (lf 56630687883331) (lf 1116994970223149114) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870068535266394310) (lf 114359544709146) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408201) (lf 1044953872617766960) (lf 3408201) (lf 3408201)))) (node (node (node (lf 6346382602072256233604) (lf 3383707) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 109956800512024) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 9150621000632472748108) (lf 14027448523) (lf 14027448523)) (node (lf 1007735) (lf 6272559594774731063308) (lf 1007735) (lf 1007735))) (node (node (lf 85771907383428) (lf 94567328825388) (lf 85771907383428) (lf 85771907383428)) (node (lf 16711688377) (lf 900805694092541980) (lf 16711688377) (lf 16711688377)) (node (lf 121510733439131) (lf 16443375696) (lf 121510733439131) (lf 121510733439131)) (node (lf 1810621) (lf 5903651739295679725588) (lf 1810621) (lf 1810621))) (node (node (lf 4228112411) (lf 109960223178824) (lf 4228112411) (lf 4228112411)) (node (lf 106115691323553) (lf 94564711563308) (lf 106115691323553) (lf 106115691323553)) (node (lf 9445746396616225063072) (lf 87970325725196) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3326241) (lf 1044953871141371930) (lf 3326241) (lf 3326241))) (node (node (lf 11544076450) (lf 1144037459110920203) (lf 11544076450) (lf 11544076450)) (node (lf 57729796874309) (lf 981890277923520576) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032805) (lf 104464611000356) (lf 8121032805) (lf 8121032805)) (node (lf 3424597) (lf 1044953873557291070) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 1138821) (lf 3490135) (lf 8191291225207982391364) (lf 1138821)) (node (lf 1368103) (lf 136348770959460) (lf 1368103) (lf 1368103)) (node (lf 119311039013063) (lf 1144019866924777536) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047258185) (lf 122056797306916) (lf 7047258185) (lf 7047258185))) (node (node (lf 139275) (lf 3539327) (lf 139275) (lf 139275)) (node (lf 7449600047) (lf 1117002666804314136) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 1008926169741606996) (lf 14966972619) (lf 14966972619)) (node (lf 1007699) (lf 7453160222693544607756) (lf 1007699) (lf 1007699))) (node (node (lf 86871553228934) (lf 94564711235591) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638576050203) (lf 918820092602056732) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 16443621486) (lf 120410684874907) (lf 120410684874907)) (node (lf 14093884496544902529086) (lf 6493974571253223391252) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805829787) (lf 112155823800331) (lf 10805829787) (lf 10805829787)) (node (lf 106115557105825) (lf 1144008871808516140) (lf 106115557105825) (lf 106115557105825)) (node (lf 13060754226330580041762) (lf 12349177868) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3162411) (lf 882806692772347936) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 1409392645) (lf 1409392645)) (node (lf 102816082665643) (lf 900805692213133336) (lf 102816082665643) (lf 102816082665643)) (node (lf 12175202411205714526218) (lf 918844280784126024) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040878251) (lf 12349423658) (lf 16040878251) (lf 16040878251))) (node (node (lf 1433759) (lf 9060384792) (lf 1433759) (lf 1433759)) (node (lf 4362477613) (lf 123151745466392) (lf 4362477613) (lf 4362477613)) (node (lf 114912724066449) (lf 123152013983830) (lf 114912724066449) (lf 114912724066449)) (node (lf 1108019663920054450) (lf 972867688861040652) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 120409073901723) (lf 918836583665713163) (lf 120409073901723) (lf 120409073901723)) (node (lf 855786745484361882) (lf 9150566931048665137180) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825364451415) (lf 1103496267847827476) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249067201) (lf 972881983049285652) (lf 17249067201) (lf 17249067201))) (node (node (lf 53330676293649) (lf 123154631229524) (lf 53330676293649) (lf 53330676293649)) (node (lf 13624729795) (lf 7527172404258653405242) (lf 13624729795) (lf 13624729795)) (node (lf 13134568226422339960868) (lf 111060607123476) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3359035) (lf 8560172045895129923620) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1237127) (lf 3408241) (lf 1237127) (lf 1237127)) (node (lf 11068262641749675245580) (lf 1008900880973791256) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12249124497688531386436) (lf 1144024264971305032) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941677) (lf 1769656) (lf 1941677) (lf 1941677))) (node (node (lf 14027202705) (lf 774704907143184412) (lf 14027202705) (lf 14027202705)) (node (lf 3959840787) (lf 1117019159478976536) (lf 3959840787) (lf 3959840787)) (node (lf 186922681647124) (lf 1035951066443448416) (lf 186922681647124) (lf 186922681647124)) (node (lf 206716307161192) (lf 8781415867995595816972) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1279039888305586188) (lf 1144016568994218042) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953575611) (lf 7379562415175108132908) (lf 12953575611) (lf 12953575611)) (node (lf 1144037465621381278) (lf 1103486373316771876) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3244301) (lf 1071975468637208598) (lf 3244301) (lf 3244301))) (node (node (lf 1335331) (lf 9060515926) (lf 1335331) (lf 1335331)) (node (lf 112713432342723) (lf 1035930175722389562) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407277777063) (lf 14496743446) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506497) (lf 7674755355251759988778) (lf 3506497) (lf 3506497)))) (node (node (node (lf 81000834017446539126980612) (lf 3539321) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 900825483422728216) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 112156897624140) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449944145) (lf 127556637229126) (lf 7449944145) (lf 7449944145))) (node (node (lf 1220629) (lf 1116978477548142603) (lf 1220629) (lf 1220629)) (node (lf 12416508055) (lf 7379562406379015110684) (lf 12416508055) (lf 12416508055)) (node (lf 1794139) (lf 16442933274) (lf 1794139) (lf 1794139)) (node (lf 1007725) (lf 8560181039900245147660) (lf 1007725) (lf 1007725))) (node (node (lf 6936696433977169445004) (lf 105562445217856) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9371810785588751483038) (lf 8486403088396713525292) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123709890961617) (lf 1103509465208782916) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277083) (lf 936849887898239002) (lf 3277083) (lf 3277083))) (node (node (lf 8338730055520019054755) (lf 1144034161180262490) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007083520195) (lf 900825484228100160) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870067985174806694) (lf 12349341728) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342667) (lf 936856486981271620) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 8560289157077627813956) (lf 1138823)) (node (lf 15503581351) (lf 139647305891940) (lf 15503581351) (lf 15503581351)) (node (lf 128107132035269) (lf 8265123235300205346880) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915977) (lf 96768163708966) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81605370723245044590002182) (lf 85770966892568) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 1008918473160097816) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 1144034160575987796) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 6272586616372495335436) (lf 679987) (lf 679987))) (node (node (lf 1269787) (lf 1035922479140667403) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957843482) (lf 85768618541084) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 990912328639266970) (lf 909804098797781004) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 141304358887615) (lf 8560009907512451268628) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10671579287) (lf 112156897542155) (lf 10671579287) (lf 10671579287)) (node (lf 141300197630113) (lf 1008900881242652716) (lf 141300197630113) (lf 141300197630113)) (node (lf 1859779) (lf 14496661516) (lf 1859779) (lf 1859779)) (node (lf 3375405) (lf 999900283084193824) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630683653) (lf 3424613) (lf 4630683653) (lf 4630683653)) (node (lf 12550774955) (lf 981870486713761816) (lf 12550774955) (lf 12550774955)) (node (lf 13758980291) (lf 8486421118188385828936) (lf 13758980291) (lf 13758980291)) (node (lf 130857723248810) (lf 12349472816) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1187857) (lf 119855827861528) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 139646433148952) (lf 106114751766673) (lf 106114751766673)) (node (lf 941365585509941392) (lf 136347495727190) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147495) (lf 7453232280287582666764) (lf 8121147495) (lf 8121147495))) (node (node (lf 8043618172539944263818) (lf 102263641784378) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953559213) (lf 1035913683048103964) (lf 12953559213) (lf 12953559213)) (node (lf 105785658223678075989245982) (lf 1103509461987557396) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 1157564758855778496) (lf 972888580119150612) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 123705863954589) (lf 126452897726548) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235375299) (lf 900822186766958650) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 127553281785876) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506491) (lf 8560226089090658467876) (lf 3506491) (lf 3506491)))) (node (node (node (lf 106507) (lf 3506545) (lf 106507) (lf 106507)) (node (lf 11068532859376786243596) (lf 1144008871808172056) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912724082885) (lf 9150566955237920948296) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927759) (lf 108864402407486) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812127763) (lf 900805696709787676) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 7527046286976412385308) (lf 12550824099) (lf 12550824099)) (node (lf 47834326425623) (lf 9371981940512506298464) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775456473) (lf 8560081960708442816524) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 121506840682651) (lf 918839882200645643) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953575599) (lf 8043645201829859950636) (lf 12953575599) (lf 12953575599)) (node (lf 193520556818512) (lf 1103509463061299236) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211535) (lf 7453223280784909303834) (lf 3211535) (lf 3211535))) (node (node (lf 3422871587) (lf 136348502523990) (lf 3422871587) (lf 3422871587)) (node (lf 918844288368394372) (lf 1116994970223034426) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407143526599) (lf 90170288537626) (lf 131407143526599) (lf 131407143526599)) (node (lf 3195205) (lf 999900284157935664) (lf 3195205) (lf 3195205)))) (node (node (node (lf 95118293082253) (lf 3391869) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707655931444491223180) (lf 981890277923356696) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465227) (lf 9150566957436944203852) (lf 5436465227) (lf 5436465227)) (node (lf 7315529777) (lf 14497218640) (lf 7315529777) (lf 7315529777))) (node (node (lf 5704458261) (lf 837764098019508268) (lf 5704458261) (lf 5704458261)) (node (lf 16577454231) (lf 864776897073512476) (lf 16577454231) (lf 16577454231)) (node (lf 12765696389844702937114) (lf 16443064362) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2105565) (lf 8560199054298754662412) (lf 2105565) (lf 2105565))) (node (node (lf 8117414155484147122316) (lf 1116998269764829248) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 175926223028256) (lf 8265060173910305767468) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709622460577) (lf 134705745428584) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440925) (lf 7453376403172240179226) (lf 3440925) (lf 3440925))) (node (node (lf 368677) (lf 123152013983755) (lf 368677) (lf 368677)) (node (lf 1035937878814244998) (lf 9150485886046581620800) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731273498697) (lf 14496825376) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457357) (lf 1071971072872398928) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204363) (lf 3244383) (lf 1044953874094161990) (lf 1204363)) (node (lf 7046832167) (lf 1144040757645852683) (lf 7046832167) (lf 7046832167)) (node (lf 972891882211819716) (lf 1008911876358930496) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 136355080093896) (lf 108862791794726) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1433745) (lf 94560952975371) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 1144026463994478616) (lf 12819226791) (lf 12819226791)) (node (lf 5436448785) (lf 1144037459110920276) (lf 5436448785) (lf 5436448785)) (node (lf 2007251) (lf 7674539165976971395084) (lf 2007251) (lf 2007251))) (node (node (lf 85232590957989897410068490) (lf 1116987274916986924) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 103916399648923) (lf 981870486714236956) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853149) (lf 720657312494387220) (lf 14832853149) (lf 14832853149)) (node (lf 140203773386943) (lf 8560027921910960783380) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14966579351) (lf 1117004867103031372) (lf 14966579351) (lf 14966579351)) (node (lf 9445602263833815416992) (lf 9150620983040286703660) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 55531981545509) (lf 87970862596116) (lf 55531981545509) (lf 55531981545509)) (node (lf 3506477) (lf 828755800930730020) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11074183301) (lf 3359079) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 1116978477548142616) (lf 1417261) (lf 1417261)) (node (lf 8043708269824413548682) (lf 1008916274136907848) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941613) (lf 114361021104176) (lf 1941613) (lf 1941613))) (node (node (lf 3288604689) (lf 9060515864) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 1144034160575987736) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 1008926170010091610) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 828755799320117260) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888236565) (lf 1008908580441292858) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 9372062967922403770396) (lf 1564735) (lf 1564735)) (node (lf 140202833862863) (lf 909811795379175450) (lf 140202833862863) (lf 140202833862863)) (node (lf 3318163) (lf 7010456384819777716246) (lf 3318163) (lf 3318163))) (node (node (lf 123708011454621) (lf 136348770959444) (lf 123708011454621) (lf 123708011454621)) (node (lf 46734412128323) (lf 8043699252721969889338) (lf 46734412128323) (lf 46734412128323)) (node (lf 65427854647335) (lf 90170020102166) (lf 65427854647335) (lf 65427854647335)) (node (lf 3244351) (lf 1071975469710950438) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1155211) (lf 3506547) (lf 1155211) (lf 1155211)) (node (lf 130304007577771) (lf 102260219002904) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871749) (lf 1035937872303915080) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911023) (lf 114362363281476) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 85771235786780) (lf 10403094675) (lf 10403094675)) (node (lf 169328146415636) (lf 774704904525938716) (lf 169328146415636) (lf 169328146415636)) (node (lf 12618104422856248672278) (lf 1144050653250650212) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956054201) (lf 1071957875780075532) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 103914386186381) (lf 105562176667712) (lf 103914386186381) (lf 103914386186381)) (node (lf 140200686117023) (lf 9150449846254446313516) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401457250336) (lf 909820591472197674) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326223) (lf 7010528444612839030810) (lf 3326223) (lf 3326223))) (node (node (lf 11476967587) (lf 1008926169741606919) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 9371927876426256826426) (lf 1630279) (lf 1630279)) (node (lf 135805726941351) (lf 107762474844186) (lf 135805726941351) (lf 135805726941351)) (node (lf 3227975) (lf 8560181059691454447664) (lf 3227975) (lf 3227975)))) (node (node (node (lf 112710479093893) (lf 3506557) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719403) (lf 1116998268757737496) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 1035940071327170636) (lf 5302214727) (lf 5302214727)) (node (lf 1657385143260282928) (lf 14899937374) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 85771907383428) (lf 918828891312324652) (lf 85771907383428) (lf 85771907383428)) (node (lf 1107986675349635222) (lf 900805693018800156) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122610379350219) (lf 16443277380) (lf 122610379350219) (lf 122610379350219)) (node (lf 2007229) (lf 5903633724897170210836) (lf 2007229) (lf 2007229))) (node (node (lf 4228128799) (lf 1144019866924613643) (lf 4228128799) (lf 4228128799)) (node (lf 106115691421857) (lf 94563772039212) (lf 106115691421857) (lf 106115691421857)) (node (lf 9445746397716005191840) (lf 81373255860236) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178785) (lf 8781559990880253329434) (lf 3178785) (lf 3178785))) (node (node (lf 6778363941) (lf 1117015860944044043) (lf 6778363941) (lf 6778363941)) (node (lf 44535120453701) (lf 8486421113790339317824) (lf 44535120453701) (lf 44535120453701)) (node (lf 860263) (lf 93469494558756) (lf 860263) (lf 860263)) (node (lf 3342673) (lf 1071978769453793374) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1597587) (lf 3408225) (lf 1071975472529522768) (lf 1597587)) (node (lf 1400875) (lf 1144050654123114616) (lf 1400875) (lf 1400875)) (node (lf 1044953874766045380) (lf 1116998268758032448) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16040960203) (lf 122056931524646) (lf 16040960203) (lf 16040960203))) (node (node (lf 1695883) (lf 105562176487448) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 126450682986520) (lf 1450033) (lf 1450033)) (node (lf 114912858317001) (lf 1117019159478976596) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023603) (lf 828750301761896460) (lf 2023603) (lf 2023603))) (node (node (lf 102814874558611) (lf 864793387331960843) (lf 102814874558611) (lf 102814874558611)) (node (lf 855787295844221098) (lf 1116978477548617756) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1826911) (lf 134702523645972) (lf 1826911) (lf 1826911)) (node (lf 1153061708313116862) (lf 882806691967041556) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 35736342732825) (lf 5772050443) (lf 35736342732825) (lf 35736342732825)) (node (lf 13356277955) (lf 8043645209526441345082) (lf 13356277955) (lf 13356277955)) (node (lf 13134568226422340206660) (lf 12349243412) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3424565) (lf 972874287541518372) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1105927) (lf 3244399) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 900814488306286616) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551710789) (lf 1144024264971288648) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315693645) (lf 13154844740) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456909) (lf 136348502523928) (lf 11879456909) (lf 11879456909)) (node (lf 483379) (lf 1144037459110920216) (lf 483379) (lf 483379)) (node (lf 14698569923) (lf 1117012562409193562) (lf 14698569923) (lf 14698569923)) (node (lf 17114783975) (lf 7674611223571009454092) (lf 17114783975) (lf 17114783975))) (node (node (lf 10477894764999764770828) (lf 1035930178205564986) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 69823350956079) (lf 837764094328520748) (lf 69823350956079) (lf 69823350956079)) (node (lf 1144037465621479630) (lf 1103475378200330276) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3514795) (lf 8781442895090918227990) (lf 3514795) (lf 3514795))) (node (node (lf 1008911880453079196) (lf 119852807929867) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 55531042054213) (lf 102260353433658) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643271) (lf 107762206408726) (lf 128108608643271) (lf 128108608643271)) (node (lf 3375425) (lf 909828291207708714) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1155085) (lf 3424633) (lf 1155085) (lf 1155085)) (node (lf 103915728511141) (lf 102261292744728) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323533) (lf 112155958083660) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773452463) (lf 111063962566726) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013723795) (lf 1008892084880637963) (lf 12013723795) (lf 12013723795)) (node (lf 12416606359) (lf 837755298235498524) (lf 12416606359) (lf 12416606359)) (node (lf 16644833497) (lf 16442818572) (lf 16644833497) (lf 16644833497)) (node (lf 9445854497302812229816) (lf 7453367388276404027404) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 103914654638221) (lf 1008911878707740736) (lf 103914654638221) (lf 103914654638221)) (node (lf 140200551866543) (lf 900814489246040108) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025179345) (lf 134705745166440) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277079) (lf 8781415875692177211418) (lf 3277079) (lf 3277079))) (node (node (lf 12013854883) (lf 119856096378970) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 1144016568390025274) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394278) (lf 127553684439066) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457353) (lf 1071975470382039088) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7526974222789667537028) (lf 3408255) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 109956934729752) (lf 4228243499) (lf 4228243499)) (node (lf 14027448519) (lf 9372062994310682837068) (lf 14027448519) (lf 14027448519)) (node (lf 974947) (lf 828743704692031500) (lf 974947) (lf 974947))) (node (node (lf 10470203524) (lf 981879282806915083) (lf 10470203524) (lf 10470203524)) (node (lf 16644571321) (lf 8486403079600620503068) (lf 16644571321) (lf 16644571321)) (node (lf 121510733373595) (lf 2007256) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153055660864929980) (lf 828747003763834900) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 6375596059) (lf 1008916276754251848) (lf 6375596059) (lf 6375596059)) (node (lf 141300197744817) (lf 1116987273641623596) (lf 141300197744817) (lf 141300197744817)) (node (lf 1859683) (lf 90169349013516) (lf 1859683) (lf 1859683)) (node (lf 3309863) (lf 8191093047033168429088) (lf 3309863) (lf 3309863))) (node (node (lf 94569074278532) (lf 126450683117579) (lf 94569074278532) (lf 94569074278532)) (node (lf 1477237857751474246) (lf 1008911876090396736) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 7047258185) (lf 108862657576996) (lf 7047258185) (lf 7047258185)) (node (lf 3473749) (lf 972886384317087812) (lf 3473749) (lf 3473749)))))))
set_option maxRecDepth 524288 in
private def p36509 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10da042c0570109020602b808084230124108423580b608d2827c05b209d1b6e35486da87db012c1f6407f80ae01fa03ec05700f9020e02b8082820f011c08346dd8d521b7236fc6a90dbd40ce02c9032825b0164096412b80b204aa098c05902610fbe02583ee87e3012c1f85081874e42028c3c7250dfd46162c78022a307117425747958f4205a6426879482cf05a437e8166a303192423147678ade06fa08bc051022d056e0ad803101fd0fce0c685610379089602583f2822f045c3b38224a2ff158489bc18d0a8d1d9e89b8766a2fb031425747bb90321eea3f3c7bd0fcd45ee02780b3047e00a4031410181960424080517984e645de05f82b8a2eb007c1e9517380b2064c8b65171831202b28b7c095013215228b6c0c722d712040565107a20e019a8b4c0ad002e041a8b3c28f0571214642887cb0f920dca3f0c86b0fc1459602d82890159458e024828b0159458604c80ab05691d5e04c82b8811f1d5c04747b9812a029c15a4753811e1d4c42087b906851d363a6808ea2bf0c1c1a2485590e22154348515d814e0ae28adc28d05e51d3e001808f0e9e1cca3c6c8190f1945660238107032a0bca8abc0d522a5455605584b2a2a7011c0cb8106822705f402881128fa321643e8515183ae09c23edc7bd0fb51da61bc82b882270d0c08987bb10321da2883d107011d453e019825b229b075c0fd514b817e0ac28a4c37905f508861838220a28f12f429084eca28b14846655143832245061468366a26b029c89a513f81ae05c289ec2a306e544ee19e836ca27321fc3d4c8710f5144de420878aa26b025415c5129817e44a2899c6d905fd44c606182b887d7012c23f839f07d544be01b80fa8e931e3440c8748a25b02fc13082b0a257217c3e1512984c20ad2364c6c9224f1ba442e887110dd44963d08785909a1e12891c4bb21e11cfe39f8800a2431ab4364511f90fe202e438880a88131024257511d85520db242fc86110bd1d563aa808ea237201c41288848ff721c43fd50d7857e0b523d3d0d70f4d44660db83948e131ad42928708a22f0afc16950e78bda413243dc87d10f6439a88ac48301591e2615f91148f0f088c047874f0f111d76434878682070104047875d0205445616990c90619444e43e87a6a22303142b781c2a21f0b4c87286c88e8b21ac3a250518d221ba48288852a21b1d04384510ba06e20aa3bfc6910efe20aa884c86b0f11441e3a688690e851d463a8808e8faf21643eb510580ba440e23e80ac8ebf1d7c047475d8eba21643a8475f8ea61d7c080475990d21d62880c1f5194d1d3e435874e8fcb1d9c42087e48eef1ddc0d4412f80b204ba3bfc87d10a51cde39b877e840b0a3405f82b483fb07f400582048267016406e8132a1ff012414b81d5042143f6441884b8cea1cf639e884aa1f740e436350f980960e7c1f750f78e0e1d0643d874110db21b437450f580b204ca81dc6ad207543ce0548366a19343243d341df83be078435350b18662147485850f1898e43be40086cb0e7f1cfc43250ed8342154a875c07108d943a60888140a1cf1ab486550b9a1721e9a872c85d0f3b21c43ce473b90be1cec3e1836ca1c70a7c1b650e18972131a86fc19906ce43760558546a19b1ba42aa90cd10dd436e35e86a90e560bf436f50d9834a154a86bc7410f7d20862a984b9104243563fe84c6a1a706941b750d18a9e433e3fd90cd90e2207a865c6e10e111e7e3cf836f0e761f0a864c87d0f35431e16a90838dd2420c3cf50c58932153a861c76f0ffb21843fe4809901221f43b550c18d721c6a0ffc03703fd42fe40888250f5d42f63fc90bb90fa202285cc87d10b542de3b790b590c21e7a859c51d00e206d40b650b1836601c40b650598d2a4162857c3310dfd42b61498234a1571914854c5150862118a422c6e10e0a19cc43d887d1089429e2a784b590be218441044ad895a026425a50a58e461b72851c4b909894286004801f0799427e0eb8259046942762459074a1370d341905061874e418284cc5eb0bfa31f284bce6f07f6398a84ac32b0649424e04a80990a811ece43487b2a1231c9c847c32f0dfd423602583ea8ebf21043af45c98b7e1724353508b813e029401150898c72421e2d390858dd220bc841c86110e507660ec81db0d4d4206025848507d541fe35c853ea0fb012c36d86bb07e541ee24780aca0f3036c26150778a3211a283ac18d0a8141ce00f80fc838b146423641bf838a02540df50718d521ae436f506f8aca41b624084b2a0d7029c0e0506981860ada833c0c307120ae2832c6b90d7e1842831c28f0cc1418602e8485086d158e2b1855d0dfd150e02e83a120c114fe2a180a90a7d4186227847d086d417e374836d10de21c43e0505d8c921a5c82dc51d06661bfa82cc33120af147437f505589d6414e374880920a321f4436504f83ba08d2826c6c90b42412e42e882d90e220b2824c249208f1ba43ca884d10e94116352869d031e064417a504380ee1bc437786ed095206d4236803902e111e6371852909e611e4382504181b603940b5503f894612ac056503d8d5a1b842f185e70bd2192c81dc6c90e0e40e642d903790fa21ea81ac6b10d9540ce072812ca0631b2c817c68305a540b631e82a70cf540ae3718521097a13aa814c63b088d409e153863d04914096249849918e5) (ReplayFast.packedGroup 6 0x27cc31986ff062624f43729216862b48b44c9863b136213dc4f9853324021c7438c83370c3e18a418a8a130d521bfc9159216a46703c40a2522b80a2014c372922b1a69485e0288055009e21bc37487730fe21ec422492170922238c2bc819d02850c5631d83152463217466dc60b0d8e1ac44e64315866e014402987a90fd60c3c66d8d35127a0c5437f52018c76015402786ab0d72284c365885d0f964804225522d89ee27cc299922d245f10c4284522d886213dc4f98533111a0134286869d0e3a064438c829b0d2e191432c86ff015a0c5425491dd036a15e2915c3151279487602880552439488e02880550a2648744f05221828a03c44d844f79a7213da909d1130ed5481e117862e9a7318e44ff4cdd862224f227bd2130a96014427b922113c233744b59223127a481c37f86a9142648a490488e30246137c69c52298ede1dd442f92278dd219f43655207809e014c903832b0ee2243c0b481ef0499488e372805100a6488a66ec05100a6337449e92258dca488e43682bf22260c4266ed21309ee48844f086c100aa0ca41a686ff0e3a1aa434c8a13213627fc4e685050d6217f466e86c8a4431b8c028805520a648768fd89b0a43308bc18f521780a2014c196830f127913de27b921d11c513de27b896b24121dc43ba87ef2432278437186e889ef1b040288055242e24f41a6871d0a3e48844f0851509f213dc4c98d3710c2482a910c05100aa1b8c90fd05309dd487602880550a2e14744d889e1132647ec905921b8fde203a90bc6e50d82014402a8053242e0c3c19b871d10a621b428f87ef217613bc4f09219a41614544c952178f621ba290ac2bf0621484e31b9211241619144c9520b80aa013c905521193fe1fcc3cc8637009e014c323890f241f07c4126520da24e1b2a905c49508911c5638a8320a41301440279204a40f0144027832d11c648160d18142a4071ff42629201878627fa8ffc19d072547f642f86caa3f712ec27851f980ae02f405651f7801207ea8fac51d21620cc4056805702d947ce28a850ea3e30e7c202908ca3df00d403f47d5806e08023a2c7450fa945ae0c680c522d547b60138041016247b408087598eb21d0a8f6c13d00c547ae2c4862c8ea709ec1b58752a3d3146c0b851e79de216d477151e5831e037409551e38c9211aa2bdc503206515d62bd86ef0ae9478614682b48ef3018c3bc81a8a3bf035c0c381490255019e05a802b088a019a8eec12b025e039428451db856a02ac25751d9806203ea8ebc5710dfd47560c581c2a3a7031c15a51858b2246128e8c4e70a81175624085468b9f173c2ea86a6a2bb1b0438c43ab831606ea1d4d15d03750e3e1d583a90d4d0e1e1c783870dfd473e23f83eca39b12ec27551cb8312041a8e4c0c70571471e2b281c287070e0c37f51c58c8a18ca8e1c6590e3147061b3832d236d46fe14782b0a37b0a3c15a5171808e45c28ddc0c7095d46e61be828d226146de1648324a36b0d2c05651b3851a06648b6507b833241ea8d8c661235f162431951ad87320f7a8d5c03b079946a6083801f2119469e0d480650ef31d143bc51a5874a0f428ccc48f2331468e2458224a0f70a6c83d51a189160fc28cfc5890bc546760ca8858a337122c84651998e2e462a8cbc01d01f500a611e8028a32b0afc18551939dc616bc7775191804208028c7c7c106d909a62e2822484cf09a413386fea31b0e7c84647778db213823a6c74d0eed462e14d8660a31306642a0510d873e0892884c01303f5441e0ec8202a0fb12341cf83eca0e70e641f0426f8c8e09b2135c26f0df609aa838c6390fd540ee14d870f06cd40a632286fe90fb42142d24879803a03f243bc0c108ba02023a4c64704e100a601481cb00c61d2411148758dd221ce3e4836e874b0e941d186a682ff05fc3a648718e4641c23a0c7410e0921ae43788699046153a430c7f110dd216606a81068f6b0fd426e42f9a2121ed2178c2f10d3e0be242bc00d20e52136027910690871b84886422180a60882420c6a920f904060ba81008f131b943c4483d8dc240ea279c6e309e513be37184ee89d71b8c2754067809e019a111c05304450456028811487c301141f04063809e018a213c055084d0f7e02283de87c701141f1420980860822212c0550849019602780649077125481447058dc21c12185c6e5061513c637184f089db1b8c27643118dca0c42187c6e5061d0c36372830c8e0f1b84383470b8dc21c2a417c8611075201643088048ec721843b1482590c220ba3f5c87110ad1f2e43887ea8f2321c43c8476d90e21db239ac8590e691d36434874c8e6321a439847c98f961f223d8c7cb0f611e963e587a48f331f2c3cc47758f961dd23b2c7cb0ec9208e4128822902320944084807904a201a400c82510011fc641287f08ee720943b94837909a20f23f7c84d0fdd1f7e42687de90632134418473990fa1ce23dec87d106d161e3de858690371ef440d47f78f7a1fda40cc81910851dee420877a8e6721ac39947cf90d61f3a374c8790dd121be43b86e890af21bc374485390ea1ba2414c8730dd11a4642b86908e73214c34845879052161a001c73900051cd639a80028e671ccc00147318e62000a8a3c6e3228d1c263708708a15b016c85650a58d52429284ec5612139427e02d909ea0df0314837443780ba)) (q (ReplayFast.packedGroup 6 0x49ae93586e8a5f7420c88b52f990ba4bde3ce9116a5eb017402c85330a194bce28d81b702d94bc630085a0a5df03bc16a88d7a5d222ae25d84c69127224c07580f11155224e44980ef11ad4bb626392eb85aa4ba63d28802a5cf015c00b800700b203ec0b352e58e4e1c72971c5bd0d4d4b86429873d0ce54b7e19792dd80ae001c02d801925b70804139484b9096214a96cc85325af20c42cf52d584e24b4e04e809105714b46003801904014b3e429873d0ced264631d863913214b3637287eaa5970afc86352c98a4613b239fc73f098d4b1e04e80910569435686a8828a58b499426252c38dfa0e5a960c6c710ba4afe41687eb0d0a168295ec29103ba084295dc28b256d09163ce87eb048a0b6295cc1e303ca1a9a95bc1d504214ad6933833300fd4ace2a392b1812a12c2957c0c709614ab6061838905614aae01880bf04aa0202954c191063604aa953c6b30e0d4a9606192a3831602b2950c38905654a7e061929d831a02b294dc56f09b94a6624683f0a52f0a2415a5295851209440eb8234a52718e44d8487b90f6216a948c4bb09d94a3e01d91a4a51b4a04056805906494a2e153905ea51319d439e8862a23f447c27652878c6a191421b52858f92204a941c82310dd4a0602d8293015949fe322862ea4fb038c87a527b8076008a93bc7250e3149ce2c586c30d4d48c6157832f0c9201cc138522d84ee072c11c8222a4430cdc10f831ea3ff099415dc0bf01010ace15d8097056534e685a87c2942f0d1c164831e9427147403d817093ff19342fb86748ff31fe44f9d0370e09278619b91fe936316042d049938b021ce2487c7090aa6238e411888489ef1cac37f40ff81ae04aa07cc0ff001203e218ac3150ee6013c27b88e300a2488218ac315142e1b8469c44f789ee264c31b8315142e1b8443744f7921e13dc4f0499393fe48c45098639062a285c4c989f30a361ca435486e10dfe214c0b4922c932727fc02a8051062a285c48789e1247a42ec4b5c6e1127b18e4436490f93fe18e49188a130a2e243c35489b10dfe1cac4b58315142e1b840288053132624f492bc33d24571ba43d8830e932748c45098517121e1aa44d886ff13fe18e4395896b062a285c370804f00a6214c4c981692455264e09192311426145c48786a913621bfc39489f313260144027805324ee48461178e8e921f01440298333065a243c49e82bf06221eb40b4863d2459264e28b923114261aa418a8a1700a2014c4d886ff0e56264c4b5816f02e2048c0ce893d067a0c3c3d487c105520dc24d8d2110c6e01540278645136227fa4c9c5172462284c18a8a1700a2014c394872b13e625ac93d890f00f6264c31d920b0fd2444c939812324ad49ee9188a130e5625ac18a8a170dc249e602780530c7a0a9c823824aa4ef145c0a89273862a014402a805324e610c4322850f0a1a3d6c350862d052a49d62478660a4e70c5450b86e100aa013c4c992718c761254937c861089149b606084b0a4d71dd40a243d58c8e1bfa1e5c3cb001a0f52934c8530e7a19ea933c0c101014996400886ea4c7148c2a95231a46227fc31c8315142e1b843f552618ff620b42cf868b098926c64c989b124bf0f0c225525d8a4e13ca92dc4b90ff6131292cc3b32155495e49e9255867a0c3a929c04f00a6488a928c63b2415493e3d590b521ad49361179094a49706dc1c9522f8a2a48ba922c517248949263b9886ea48f207c2a752458246142a921c6670e0948f629184eea46b014402a91fb243b12ec86a880ca4071a3c18852018d5a1b2a66ec29306cd336e0d28558939b125431d8448862b0c544ff44f79022487218ac3150e4e25ac39289f309ee1ebc3b9920911c61eb43f7911300a2015431c886d24161b8c372899313c224f421881231a6d13de4ff83150e4a27cc66d885d10ca208c3e5882d10be1c8c50984f7139a278428f86390bfa153c414920b09221a144c990ab0766167a66dc3150e46336c50949cd89ee147c02880550dc648f427744f789ee27844e6885d19b9273618a872513e6014440591471399337627b89e124020c543918a130de21bac3608cdd0d4e480c49e835d0e42189c18f520380a2014c18886830d9533760288053057a0b2466e5201862a1c944f986e30e4e25ac37886ef0dda014402a84b709e22034409881110161ff43ba886f103e482431d863d11c6264c487807b111a26c28fec4910a9d223626384c501ce0ecc0b8846d033a12442ac44f7862a1c8c509872513e61c9c4b586ef0dda22340268055009e13dc25b86a1139a26c43589201132610c428686330c5a0a5432c91fd0ede4824471811d015a01c42348eeb094e136a8fec3150e4647f45095201862a1c944f98055009e125431d92030fda112227bc3150e4a27cc393896b0dde015402785090a1610c44c984950c7611243f987ef0eea214c90486e524690c5627b89f3240227842898314a4831a74284523f8c7621ba900c6e3240248f64088d399a7221ba91dc32b0dfd48e6895836ea46f06d40d780aca46b24f409188e2a45b013c0298331066625ac915c90f24470a9c125521782d21eb2900c4f713e6488c90e89e1062b14cc9168993062a143428486970d3a1a8438e871903220a6c27b89f3111a013402a804f00a6196405692010c423af406091f90af1480619b863b09ee) (q (ReplayFast.packedGroup 6 0x1f5c1f1800102054f86363873910b54f7e2b08daaa7bb1b0c2f353db9b4220f438b89d2a7630fe472b4e21a76238829ecc5810b3d17963ce82d88bc3179434d85e0a7af1ab438253d3886218b29e7c64900f611b29e1c37b03854c2648981f7140544b642e8ff18f3a0b4a6e6c1f5222d35f698486cc935f26bc6cb8d771af704e46ca49af935e35f409d8dcc935f04f409b8d7a8d9f028404981c3277d15462a886df135e1b64367804b1c820fd400ac015000a0fdc1e88e3e8d9f3fc436f89af0d9e1b642f48049008e0bdc15e912d0c1e22dc9e188bca25b228c7f8c6df135e1b649e780a10126004400281c301f64efa3cfc79f21ad37c60258daf07f636924d7c0a1279e024c9e981c3014a028c0248047002200144d78dcb1b9236e42a080fb1b26085c10a88d31b7636dc28b82b104be44b40b849af81424f3c04993d3038602949ec8df11fe2151c6f9804b1bd601246f185af008e4f5c0088005135e03ec0778d96a7b34f3c04993d3014601240088005021203ec6d78d9b042e0ae46ce53d78bc61794351871705f54f5602580471b960fec6e050a58d7242929e9d3cf27a54eb619693aca7a7227c0518093116e0ae430082a91c754c7e320931ea7a3012c6d283f71b454f3e36f93270db24e4405280a10a8e39229e6c015000a0f429e5c63926214c9e35e82fd264d1b7e0518093009200140098e1d21b60ae436f53c98f824f1e1548372a78b07d44b153c383ea40829e0c2131c71408694992fd05a51b7e71c8201042638122a8c6df0aa2028c0028013040240847028e6f0426472471c5021809238727f8c0a50142408236fc2fd0aa23fc405280a10dbe1c8c2a346df814a028436f90218d72151a2a8c0a5014215442a39020a77f379c6cf8047277704246de53af8022001407d539585fa070a810d021272639c2810c0a10aa202942a393952776154405080a50a8e011c6e4855120420bf49d753bd81de26729d7c0a1014a151c0498011000a070c6f8810901f636b29cac6d908263faa810c551014a028c05093af277a16a49ca84130cc2151c461864d20414e569d78551014202942a386d927294ef69d786d90aa202940508093117a183c25985471fd527ce4f9881ca75f15449d793bb81460284024804705e21af417b932705920d9a9dcc86921954ede3268704a75f154446186d1275d21a64348884a76b0db49d9c7c9110d4ebe9d782fd113d4ec61098e3aa75f012402393af066e0cf417d82c911314ebe025804905520db43df903721961c2c359864b0bca22f2509c33314254eb628b812302d54eae3ce82d4a733085c6fc4551a7321b642a853a99bc6085c6f253a58146024c15c45518d720bf42a853a386520e52447c8d3111d4e6e0f781f512111546008800501f6028404981c3273a4e6c6cb85570aa24e8c4a94557925203bc44c45518022001407d8d970aa2268c2ab881f104e1e743e4911706e608646f9455181de22cc9d28550a74f145c37f539b8022001407d80a301264e6c9d3895f116603bc15c82a91b394e9e9d181a51132153c9d2c81f0f3a445c0fa88b6a747255c44f891d274303bc9c7939fa5d2435a9cec049008e0d7416482faa737229c4d181a512a54e6635c90a509ba104c7225397800a004c1005343a686491a9cacfeb2727029404984b2a7230124023835305e14e3e07790e0a5b71bdc96d538d8c5218ac2ee538b85924e261958320a70f063c08347e38a2e05c23e8c7d10fc54e1624683eca707162431a53818caa4dfe2c485dca6fb11649bdc3a1086d4de6360871aa6ef140c87a537580fa020482bc32d20ad4dce1d786a6a6e3024c04883a10072008a9b7c50520c14db613e8208a6d700e41e95239a4721b329b4c7fd0f854d9e0dc84a90af14d96199816d23d24d8e06b90f4a6c348dc9a54a178652285a9afd35f146603bc587535f81d603c454e488f911e03c445348d381d603bc4695169808e45a29aec04904220064056535b90ba20b42cf48099012050a9acc3290dfd4d5e35f8718a6ab1abc36353538bfa4482847c72d211d4d4635e86150db54d3e34682d6a69b1a0434192eca697146c2bc52e58d820d4c97253498bfa4d2441885a10cfe1a3436390e505ad4d263d0886305ae1a0c36351198df61bb488c534783164a029a2c63903ea0b5c3d087a3106220042d0868b098d4d0e31c85ff26830efc930533f908e19ea99ec43108d54cee3f88832a673190c030933790a61fbc22653358dde1bb42158468a667148c275483b90c220ea998c3330c9201ec1385175801245d2997c64103e20a8c127532d806a02128d7c05d00b646ba995c391053e19d2424c82510914ca635d93278e561b72992c829216a0b4a989c05d00ae006c0039312a6470cdc38d5321847e3ada98fc1f10b4d4c5628a9314a63b124c339531b8b02414298cc05d00b2145c28653178a3a4c5602e8057262a104c2088464a62b027c048805d00ae006c00384b326270f442325311a506154a987c4a50af94c1602e80570036001c32293048d231a4440084c4a61b015c00b800700b203ec0b7530b83ee445a77fc51d08d139fe7848eff027239fa97ac51325e94c2642e93078f3a435a982c46b08d212941e8530385aa4c063d288670d954bfe02b805b25a209aa97ec8310f414bce198805700b24bca746c1f71d19) (ReplayFast.packedGroup 6 0x1c5c2a241cd839a4db26d6c7250e39182635b86b10d6a33622fac5ff0bea18246694da7987203c457e4d939be636446e591ed1b5d35e6306860b18b1234e64f83c318f921362f585ff0bfa317240dcc590be6315a3f2c8490ce91de6072937681ff064c07f40b5816a11d442647778d5a43ec382452d81ca141c87a43e3890e14142a242098c8a163c217862c827307bc0fa8ad6822b08bc13641038d361a5435081df05160842068c03500f900fe31f859e80571abc2c0935b0d8d0006000802b008e371a00ac51d02e100060158047000200541fa80d102063712000c03f0abe15bc023802b002a04e400083f519ca36d46e48db1041215b408a83e31af1045623d80470126001440d92b50a5a36fc21c84531b660e646e180cd026e13a421287e502290f8e023802b007e339409c8015041215b42b7855f1b9236c46da85670a96000401380b1027a0f8c11b833311a61de21f1c02b008e01246dc8ce5002a028c04983ff1b6e084c1f18dba84130fd4104930082071ddc9ea403f87ea04e401593cd27a100ae081803f0002005409c8d930212369c1fa86d9005612447968dad07f237a26c9c03f02720fd46f88d9309c537c6081803f002a04e46f888bf0db200ac456855f09a2396c1fc8e7a9be300fc1fa8dc18d8a13826dec4bb098936b67398f2d1be536863fd881f0ab1364e6f885509b1f1c1481c86ca8307009c0c1473b8e761b324e3d2830ab12226282812c8adb159c2b6474b8626427a2b6c56d0dfd0f6626186a684fb208c2ac403f82721d2c01f83d9115900fe3a58001138e37bc00a8139111205d40248e1d01960fd40518093007e04043ad8d930ebe02e405880b71cde363c71c881b1cb20e64017827d1c5a095415a4d938092387413c82831c72368472849c787ea04e44e38e6f07ee4f3472c49c78e9604e41fa80a50126271c2594d8d86e615646c4c8230f8d271e2b28df11ced1d2e09c800107ea028404981091bde040c72c83f71cde1d2c0e185651cee13449de474b8e964e4a4e0c69d0d4a0bea00ace47020600040738015277e04e41fa8e3f07ee3cb4722401587ea27047228015027127061fa80a5012612cc0238dbd027222b472384d10abe392240dc0a50126460a3a5c1b7111d1cde0af86fe8e6718e437445b18a2a11a2296c0a10126004400281570b6201f21ffc00522110f8e1c182b082b704f40ad427d80a60734399415b8162019209cc04b1cc6012c0ad8e4107ea138436c93cd0271060e09e91a682b7056c02580471b8200040c18deb021209f40258e670bfe22da13ec04b02b6060c6f58e630bd2000402580471b8204242488e410db23ca41ff4183809615bc731415b80960004720804b008e37041fa80a10126398c2718551272639840ad93951bd5056e084854d116500061fa80a50126000425981030096056c0aece411c7e0fdc722415b820636b409cc04b016700ac7298e6107fa399a015d3b11cba0fdc73940018206270400080a30096011c01f91d7027209f49be93db0166394c6f58dc11b4a15bc0ae81831cc2056c2398d89005602d422290671c6609e4426866b047639a43108e2881670fd402380b31b7e37a4268856f2762271c30d8e5c816702cc2b793af1b2d02ce1cc83f708f6152c05280a3007e4e749e88ded030613440ad8d8d20ce38dc05987db10360f8c29685a90b6a1c043308e748167013c13c80b3011d09f609c81031382012c7208e3f1bce0fdc2b78e448273475c2a58103138200041fa804b02f2364c6798d9f1c8238fc23d83f7073239142b393e10272361c9ef81630e6d04e63a580a5012600fc008804f016200ac047828304fa12bc71e8e270872019409a8139255237529f0c04b1c82011c6de84d108f6029405187db10360f8c29685a90b6a1c043308e4c9b27012c6c993af1b494f7e2b686ff014a024c22f84ae9b2700044e0810307ea011c9d78da31b260fe42688daf138e186a9edc011000a159c28d80f527394f460238dbf07ee37129d8c3fb27614e769e88da8a6fb004400280fb19c1271e36c8e5d133a0efc4e3530187ea011c6df83f90eee372a8ebc049275e366a0aec15d23ad3cb62b793929e531f7c45f88630d9937c626888ac9b63011c0bc81831b690e0e1c583829b5b270436c8da787ea13826d0c3792749365632685b899c71e9416c4a038d8e439416a49c1a75e36aa445c4d1138121ee32081f70ed30b643a8d2fd0b4d0826052809304111cde008800501f916de43d912082bb0044002815d01e916c6195812a89a71ae436d445b84263872142c6530e35082622d84ae83a3048c1648320839f1b049ce4001a75e00020e4d30121ad034e34182d48003000402580d31e524f44081c3f52799034e02580011e5a03442af8f2a81a30fd49c940019b5a0fd4000855109c636aa000c0491b36011c6c98d9f014a00fc9ef8d9702ea36ac2af8da927a237c423883fb07ee02e436c800107b6133c26980d10206034c027805500a235dc6d38d950a0a4df2081c0491b36028c049828304f236843b48d9c81a705d43aa8737041103466d58d9f0db2338c0248d9b03920744068882b10b6168c3638a0281a307440e787388003338c0248d9b008e364c01f888b139e0a146d882830ea2040c3eb800101a2034c1f185b70b624f826d8d3db1b610a162da82850ea2)))) (q (q (ReplayFast.packedGroup 6 0x42229a4c1e905b14cf607780f114614c4e19e8788a60b1b843f5885d22414bc61549268a5b70a2415c52b5834229ca959c4cb25534ba416c4979800225e2952c1a302814a0e2099282a52718a438f528781e2068c7865283880e1782937c6b90e3949ae89c8706a4bb131c929c68f05a948a6078926aa43f449c36652178a4a1dda905c6b1241940862f59020a307146c9b2515f80760f4a015c5ed0055060e0588182a2bb1bcc96d4d958d66365287dc4812565430613f915e9e5b18e479641158c8e045284fc5192625426e28a933ca09f0a349524d0f897a4972110c27f0441222628b8d0e87c7064c1f1415b83262222013c02702b53dde28e93ce9d030a3c8334e7d8a324c1273ac0dd270d38d62f59292820301040804e018652426a6abc7271ce91de60c9877882071704081474b85261d2a269c72309a515ee0c9857a9a6f1c8c8604d358522413a687c1230a192836091850b0d4a0c924d2c05100a648524bdc48f11730a5405648619c02084c71a47f3891647c2277c4950a9d112684f863700aa013c029864708921b8c27788ff13ba26840fb83c3049a1fcc22544ef9d02112469a86e50dc2191c277909f08721bec3768055009e014c28288611aae343c506808324de02f405f831b07291fce3cc87f290c3427c31b81231a6e49bc90589a488933a0428f863700a2015490f863710c2191c74084ef0a3e427c37c86ed0c6e0154027920b089611244d28491092628340db857d117225ec4d588f9134226d48c185330bfa1ddc4dd4a0d8c6e1bb437c909f1d0213bc02780550896482c4d284490922124c323843901f228342be81b9010639f49af83c311aa03ac4544a0d917225ec46a89ab11f222a44da81f701d64d22277d09f0c6e01540278f770c8e13bc37488530f321fbc929844b24524bc2277c637213e3ddc2778647242e269402a804f0dc21b8c941844b21f628341e189baa1f714cc8ae90faa5071fcc3f7879926fa494c9415217a4161fcc3ba87992412494c46244ef8c8e3ddc84f863700aa013c277925325e2485c42987ef089648a61e188f8a42f18dc37186e51a6a23fc09192a889df147c84f863700a20154027878f0f2e1e640b490bb0fe21ba49bb84ef2416112c37089a51a6a34dc4ee915d8786268269bc5330246252269ac05100aa014c69b86231a693dde28f909f0c6e014402a864722ba1e3c3cb816921761fc4277920b12b6269429989771d6b1b844294e819d023ddc75a863700a2014c914891f0c8e0afc8ae9217062148a69378647245149be3f987ef0f324db2914d09f0df21bb431b8055009e482c2258449134a12442b988b9125623e49bb816924a53dde84f86f90dda18dc0288055009e3ddc937844b0892124424985790ae6067445c897b11aa26d49148142a4df191c376863700aa014c3f687f30fde217c3cc915d10a64df4929926f0e32187c3108d56a2bb013c02988f12213483c4b24f778c8e427c21c86ed0c6e013c02989a5092a482c3f687f30fde217c3cc937d27624d6c38c4eb58df61be475a81230a161434352862306493ad684f84390c6e01540279393134a191c75a8fc710a6442431b8f7710a53f1e37086e313d13dde4d286f90dda12442b9909f092618dc02a804f02d21fbc225897b11724ad4370882910be3dda45cc3c311713dde4d5935313693ad637c86ed00a2015402780531f8e12442bc8eb50c3e188475e814b1eb53ad637c86ed1f8e12442bc81b50c8e1bec02780530e321c7c34f869b06be0adc7bb8325250e3b1c3358eb49eef014402a831b0c463ddc3358f609f8f1bb47e3915ca50f18d432386f90dda052c2bc847d24ce00349434fc78c8e01340288055009e014c30f86210cb619647e38ebd1eb6499c060811b000a02b29c9d09f08721bb431b854b092a482c3f687f30fde217c3cc864727264e7438c93b18c42015402780530c3e19647e3926d1d794e7631b804f00a6191c9add26f0496093415381f712c93a0684f86371d02269490587f30fde1e649ad53938c6e4df642986e125694db6323936ca6ef1b94429536d8c6e214c37292a8a6b71bec376863710a61b84372864725524ad41a6871f0e3a1884980c69f063d4ad602780531232483c50652a9809e014c49c920f11d943be14f83949d03427c37c86ed21de15cc2bb80c5036e4aa421c80f90c8e020c73e80ef01e2224273ec055009e014c73e86231d0143be84f863725524ad445cc055009e22e44c18493077611243f687fd2146272245cc4d9140a22e44e486b121de4e3a978c64712154ad684f863700aa013c1e1844b0fda1fbc3fe84c50d0e214a954d09f0df21bb431b805100aa013c029864711f226ac0fb824d0f2e1dcc3f88449092215e40ce81b7028623524d2d09f0c6e015402780530c8e240c4f781f7049a1e5c3f8844b07862692941c53311fd49be35586bf0d720c5448a85f30d8d475e42f86c6a34f06dc9a550fba1f627ba4bdc4d913060f0c4bd518380aa013c0299047049619ac93751098fde112284fd09f0c8a263a87dc53313b9427e87d8647213d43ee31b8053009e07dc1268793216a1e6416986890dd1427e32288f49e5b07d49784f29869a1c6a73ac35326f139a619b93789be317c40f886411361372600e80090401371631c859e9b871a8c2f14db38d4a0bda6d8c48f0332) (q (ReplayFast.packedGroup 6 0xb52abac2a50cf1111e2498446aae705ac8ec816ca56703bc95952eb81de4baaa79c32d29e540e636590390e0d55c639e87c4aadf192c28f9292aad30a9cab4556d8d7e1c6aab5c0c5038602a42585569a59e417cab3c64b066e34daab2d48d0dd1558e1528674aac30a9c42552cf854e4b3aaafd0bb09d9557640687fd1b79556e29293b6aab30a9c5bc5557806a05baaaac3bb2589554e170831eaaa30a9c33a554f803a0084261547f81de51faaa6c2a505522d42aa5c0990a8d55261dd90a2aa8f218c41b85baaa8b192c38c54f1821e53c23e6c0ef11551cc639887cd0789550e28f871caa8306941b9553f8a3e542a853d0a70d95414e8299290a44f489c3d282d30d121a0c90652c989764b22a9ec68905a554ee1528248aa7312e496255378002228aa9ac059001e54a2a99d521063d54c606290bcaa5f121c2449292aa5b0cb4a8c83212a57062c0b5552986420c8c02d9520aa4f016402d8322aa4b123c83a55238122026c0e192e6aa430b3c1688022aa3f070c0b6551d869a0e4aa8dc499205954660b5816f017a070a913c867244d545e23580c109655456153836caa270a5438d55118dda1c6aa87c31f2a1b189c353550b8e4e0d3438e55098d5a4c0aa83c521248e40aaa82c52510d24f5aa81c1b30729540619b94ffa76a1c1aa5cc347059252e2a7ec1ef05a5528ea5182d2a9f74a24890534981ce4d22a7cc48d211953de08784f0a9eb4fc43c954f3824653b2a78c19d02d553be08794ed85920d7419054eb85920d7418f54c183ee4b06a6092c0a9d31b8ca5454e78fd653963e08372a9c7068ca70d4d1028d537e0fb9086a9bb149487654db847e0b626cac3db1b293fc63568ff0a9331c8ca2e547b83424c42949c72328f5413619492930e4e52627f8d121209a21743468ff0a9b300c403e54d79022535631f886ea9a706840a054d18ede1dd485a86e90d120b52a67d2fd136151062919440a99b42d49a754cb8b1a1a9aa64c4bd1965531e2938523195153160739446a257068c89554c38d460c7aa60c683225952fe1648359063d52f635482c929771af435354b9820e0beaa5bc4bd16ed52d68539120a9670b24193547d853e51f2a58c4bd190943ae32087eaa17b14748754819878642f23ecc8190fb152be07784c68b2b1654828502f8f4a40baa56c3bf098952ae01d83d0a95312ec96254a787864982a52c527194d528e15e831ea94303bc902549f843e09caa4ec3c327f5526e34986950bb952661a69300a5d74bac2655463a8c620caa4bc5250e09503625c940ca1cf160435790e6a1c70cdc87154958922271aa49d2fd05b15246164948f8d860bdaa46c7c922791d8e3e187630219522e28386a6a913029c0dd5481a90221baa3cc32d024651e2a43cd3905b1521685a87fd281e0b5aa41c05f028d5206400938ea8ff4bac9c7547d833a0dcaa3dc6b90e314cee225933b0b49283628b832d14194dce1d6937299c7338c37454798a1651de34b86fea8eb1e9416b547386520b241a38320a8e312dc263546f81e24812a36c03300fd51ae0d18874a8d320cc41a87a51002519416b5467853e09b2a09c5ed26a948169a6941286e31dd43e481a30656425418f810f066e48141b8805f053e09c2a32c68f0991518e40084caa8c307d44d8545f8f461e9440086e90d0e1322a2ec35d0d821c72929d253099120862928820a8b71494988487390e6221a8dbc12d236d4c06980871ca8b30b24a2bc35b063d515618f81910259514e84285a0a8a301e4138544fa1864382a26c47d0965512e35d85e6a893068c0cf8ab8a88f4fb436554458e0a19942a754438d6a149c42152b5a56a2bbaa20c525194550fe19784f6a87b068c24c8558a8771c8c937494d80022532a1cc293286f06441b354358d6e41426c4cd8906e5491e4059246a42b043c90a54078c72501aa19c01f001a03ea446c88d0d9950c600e90f4a85f129c056542d833a0dbaa15c6a90e521bfaa14c0ef2245509e073810f02dd509608d816c911b147442e88650ff6208c44654238e4e1c62a10c6e50c724b2a864d0c92329507e37292caa83b0cf489090b92329506e4008832a1cb435c8729120a8331afc2f34e698c9639a2a0bc2f5282b063c06e812ca8271b2ca08c85d0f3a1fec92e540f8d1e131aa06d2e9098d502e06284b2a25b44b43665293869a4a4aa04c85f0d99501e2fe921ea80b217436640d38fd620a442e90b501a61b1aa01c1a3028d50062c085eb0c724b629ffd2a9098d4ff607882d8a7f7499426453b78d664eda9fcce350cea4fde10985baa7eb0d6c17a53f38d7617729f8d0b505b13e167e68f850a9a3f3a9f7c0f101de28e29f6c5e510b94fae25d9332a12f425c73c50bd897647ec85e84c4a7d303c40778a24a7cf34e41b9512b86e644ac36350f1897243c29f2d0bb10394f8e85a880ca7c3003410053df8d261bfa9edc18707294f561578274a5271c9c94944f78d5213da9e8c0a7038512d625a86cca79f48548649116a79b0f6c2dc53b18d6e1ce29cec33d17b9243e292833d0346243a9c9c0f121c14e1e2f385df0c1e42326d0c0f103463684870537d894a13642b950f181e243c24c9c6b7132543c635890f0a6ef00ec236536d894e34ce1e4846c9a5b07d478b4d239a5a348c3818d32a6cb1934953535b830e02b29a9c1f50c02) (ReplayFast.packedGroup 6 0x1ce637282bf0e7124d670885b51c811cfe39f86c69167012c024804711171b0cb2686a305f5178645989ed03ea18e444589f50c1617843298ff113f524061959218911700044bf88b30096011c00280130aa2183c4f682010c0207d479e888b1f5122ce2f080a5014619844f889ed0b0207d479688350f4a445c0e789348bc3257c000897f116627d42f089f10bee27b42a8851f252627ec000897f0bc227c4359864d11064d9419b8049008e0bf417848838b0218e443f8881110620b4417873d27f1178602580490c1e1782459c95f1e7e27c44598d5713f522ce35786cb10b640dc42e879d0c9a4d9419b8fd7120222cc86b80ef13452406480893506523f667d9822f29853f5e30582a50c7a53ea7d9c647240d257e4af8f3f8092012c2c493dc92bf257c154809301460ae44f885f71f66184c154804b008e154428f929313f619347ec888b1e7d3ece02580491fc23f5c2da8fb2ab9b1764b06537d8a324df2860c17d21815476393951ca3c701ec8f1530f8a324c3aa72c5172b99469e39691a6822b0cac08a509b8c8a426a937c72324dd536e28b95e097af1b845eb475f81aa472a3a9c0410ebd119e0bb875288cb119c37c8464a7cf090ca6d4245a7ce435a121c6e704860914a7254db8fd620a43e090b529b60dcab3ac2af055a02b2b2fc7250a26597ab39c637105159c601c90a101ed49be35c8719053649bab37c0f121ad59b629c8578acd7031488a5669a1d2599e85b90d6accb0afc0759302abbb17ccaee50c3897603b426390c321d1598e1c89661851e4a7a1aac35706aa02b288cc72506aa1c6c1479118acbf14cc2bc551d86525472ac1d5832c4d59760d18552a7ab01bc9ea565b806a00e40b356598c5e34d42f3551f80b2015ca8f565780ae0174235565580b2017428756239cb2588c73c55ef80b2015c048809b2bdd54d6196805900b6026c04e91c12a69594e0848dba8c131ab430445d78bae1a9ab28c331036e47a2b27c19906cd593636185e2ac9733740c5819102d9592604b93d0ac8f05c40b680d7225d59160c58166ac87008c08f9528aabb149443553ebaaba4faa175c2eb0d4d4eee6f393bb1b3d590615f9638ac7f064c0b341f383e6445ab12c1ef2c492f5e37186e517ad58f610f9194ac77062cb0a81c2ac5b016402d8324a6431bc40b84fb99f724c847cb5431a86208d2a8fc0910136547a7ddc05d2c593e662a283e31d9b06641904ea79d4e3eec766823d1f3d3a9e7538239047e3b02753cea704763e62b1cc33d061958de2ea850cac6b024404e82b0abc30484af056338a8e1432b18c289051e18bab17c19121e947de00e91f6ac5b0e840114def9b56371c0848dee875b0eb421b5159a2b20bdaae5d4c7194a149465d46098c12572aad7c27f2b5d58ae14b8210ab5f0c1cad7562989160fb2b13c33d06dd5896a8a8d39222d588e1fc8e62ac430474285561f8d86584c353561d83de4f3ab04d6091bf5586e28684c2ac330bdcb0bc0e10d4d585604b809506cd584e165961290ef00d443b50b9a1721b32b04d6091c5d584e1668022ac2338cc2688dbaac1f372c2688e66ac1b0a6410850398d5a40e2af9cfc91ffa0c1c7be4d8f8d5a363a89cd5f32a310c3e19e90cb22720c3ab05c19506cd58261098e1093cf27ec4f3852113a5448e07786af2245581e03d8efea4d70cf4935830e95630cf41854aa5954a2ac42938aa6956f2adcb02c521155d580e01c80faac031af4afb55ff8a3650aaafec63b1769036606c80db0d4d57ee0778820abf3026405481c2abef0b3417955f583160d9aaf9c18d02d5478e28e91e2abe3145c28455ef8386059aaf6c9350a4a24baaf5d2f9224157a619e9364abcf124caef55e58c761ba2af1c06f02d9460e91b80ad00de460aaf0c4c10a1517962f28846abbf18ec93455dd8c761b22aedc499092a30aaaecc2a91095575e1178a16a36b0d248da55d58c8e146c84755d3866601bc1578270aba30a3c38d55cf891610723a8c75105a55736091850eab971acc65955c983ee2e5aae3c5730afa14dc91b55c583e22dca9a5c51f2695570e1ae9378ab831ac436455bf897612e460455b7878656da7d3c6d91f4d557eaaf886ca2371ad488d8704ab7b1aec39484d92b77183c36d511f8d6a149c25e911f0e094c3e39484d9261d56e6196836102360c82adbc3bf186156d61e183bf185552de25d94b6a96312eca58551386be544c18f55b38952128405655b1a4420db2ad7c0cd022556b60918320a237446c26b55a38c82568aaa2c51f2a8956ae36194b8ab53048ca3955a78f221f02ad2d2270fd653a42cd9404ab4707dc91355a18a3e192c39052e9a5d21322acfd55f0f355676a8180acaacf20d441687c9108e0db4ab38674ab371ad425e8527223e432aaccc72324de56042a0559780ee0052acac8251c69564e087816aa68b18049a25591a5fa3cb2ac7c495138d5636077940f9052431c3fe940eab130aa4ac4558b81de338aac4c6010ce953d63e0913c93e727cc2a94aa58a461494552424d83ee53d4126558783ee4c7c126879910692146428867aa68712649a1427d834a09f2ac2c2951a6d560e69c82d4ab031c8c69b848f24dd465e0059196aaff121c2a0542f893e50ba2f7c5ef136155f6091952caaf7125493455798a42154aabbc3c31b7a506c2d353e3a7c6))) (q (ReplayFast.packedGroup 6 0x123cb3056878ca64a4ab42c43111115a0e247848723d53b360c98eccad031afc32985de9c43388470441ab8a9a06aab3fc6f90df605b2b3ec0210032004c005832d2a6559ee0ea87d4a3674a4c8d98d36acf3148c9eb56778a26146c09647d18736109c3e883c4acd700cc933560f83ea2d0aa45c25705653d2ea45832482b7191c1178323063e1a8c071815b0c6504eeb07813b1e95594e229803124cd589606b80db0a1521162f5864d0d662112b08c05b052a59aab07c13d1e9557b60bb80b9011d578623f83f0aafb1c9c1aa871caa870ef401f540d8ae603142bb4f4b9d3e04dc748413b82763d2a9fcc60b0c0217dc66953c38c7a49a2174c21105d2077a9dfc33102d94ef695c82349ccb064418d91dc9cbf39942748e5ea76b139c09653aba57242b29cac6c50c353cde0bb8f36a657100c1f543e1873a11dc1f053038c7a18e45b2526d812a02a42575243832604aa90cd6531b39442e02980511d1d440e19986472bfd2cae5958a35034a2bc285bc7290af94056a8c818902d537ae24283a704492bae9b282a9276929b653681a5034628b2536ca6d03422baa6ddc28f0eae418a6dac43123e52dbe28985330a152db607793aa969342dc87448219042182c5b94a1b8076080a410cb6d16d617a450d86bd264e24a45a48a4116de069407793a1271e208459e87fb16ea207c391945d0a3e154a50dc60d16b527ee35e86dc93eb18e45b849f187d217724f3c5fd139f18e496049b98c8a13da4d8c64d136226e44168337108e4caa4e5c4350a1126e69b2910b1c6926a62ec841a933b00ec7dd494188a649b2497c81f10fe490c2a749298e52136436d48e98c6e18b245ec32d06421a64459c64520ad22b60c38059018a440a3acc1bd037614641c34737830e04aa382c1610e6d1b3e0a8812c8bc31624112429180b60a4405641e5846a07943164027804e1d6408045518e0a1f02266c7fb0fb9072646c81c90aa2273c26688ad0bd21b3442e879d277a435c0e7892e899b13342a884df1c8d13360e488ad0aa2273c46c84cd0092011c2f0835305f622cc15e89cb0d5e23a22f0c2ff0aa3072445688d9099a17842a887230a3e1c7436f93af133a03bc36790a5117a365c28f81a525ca255a367c6d927221b3a45ec0a101264f0a457d40d21ad229e19b9542839322bc28f88d90aa2073c45381c9128240d442e87fb271e24a20e4c1cf114e4e844d9903503922174077879d222e07d44d448a7917e229c44c48af91b24b9446c88af0bc222f40d281cf123a4e844a948bd9372024c05081c3009622f404980a10386011c6da48bd89a237aa0e4c6b1039122be00088d91146073c44c82bf115e229c45f84d30c1e22dc45e89d383ea4082453c6e5206a21743ce87fb222e229c90590a30b3a22da457c5e111b226e429088af13a6137c0e788990dca4b9444f872328760cdc1b787c10f3a1fac86b888f0a2e1aa431b86ff0666589444a49d3a5ca227c02389d3274a0aa46dd49d38bc24b942a680011146012c024804709a2398470b84132c1e4e9410b9610937b0ce41b649b99cee154426f49478b123eca46cc8d9128e1b1426f4947a75e251c4568947277a251c4e78551137a274c05280a10a8e13342a885e10142024c4dc82fd12ae070c0d28d96937302840498049008e00449df86cf05e20bdc0de901529720cdc35285172bda142c087924f0619251e9d789f5099a279c05280a10a8e17840498551137a14944a381c312ea06946cb80ef1371251e2f085510a4a028404982fd277e06f428b89470f561ff44f849478092011c17882f7066e1a94164850b128e043c2cb49f593ea178246cc8d91c8d27d645f89f50aa1236605280a10a8e17844fd8a1b243227ec900885d0ff61ab49d780a50142151c04980471cee26f44ce88ad1bde03bc0de81c9098e04d425b88d8a43327ec9d780a50142151c0239219139e22b46f780a101264e5290cc5e11437149473b49fba75e274c0508093008e230c6f781c305fa27ec50d483b8c7620ea903c1230d4a0c8280ac0a10092004415f94b92bd93fc69d996268e2b1a7c34e8123248a0cb438a48d991b249144974fe181760dca7dac5172af93ea60918f3f865a0c82508c4210c591c163d48596899b029405086c10a8e133438286c509be39da505c111228d133636084cc93db41342844597857e0c32266c5e10e0a1aac26689d30b2e57b415f89f511d34ef49814597899a26f428f869d248a23642f080a10126004400289f501ea06f407581a11b2d13364f684cd0bc2149438286ab206a21743ce87fb11d2251c37282bf222e21544dc90a30b2e282a474c7050bc240d442e87fb0a4a26f428f869d248a23a450890e11371284607889b893db178438286c113da14944fa89fba06a21743fd89f1a71e26e24f6c7050d82274c4de851f0bc21aac34e86cb10ba1e744fa89ed248a57b49de90d693db17840508093008e004400289f111b11c16360870493cf17844f680a50142151c4d98011000a22fc07d84df01de3cc2382c5e10d7a286c4f680a50142151c4d989cf009601244f38fb5202a1c1443f87fb271e22fa382c6ab0e0a16d43618a1093cf1af426f49bd8bc2279c2928523137927d64618525115927c607a81bd034203ac77b49ed943614944e749a3a10a00fa4bfc1091be5257e351869b05ed) (q (ReplayFast.packedGroup 6 0x39ba714c54d1f053896320863f16e904ee09d8e7e9c474e7460f4e2198020cf45e24d858656361270ccc0501e22bca70ad3ef1545384e236803d0a3a03e2707ce0f01d603bc5684e0f948603c45104e0d8a2e58826fec51d08c537d60778a9099f733dc6fa8cfa8ea71234ae685d900420892065c0cb0ea5357626f8d5c9bef00c407e4df5806a0e84b614dd9891a08926e8d2bd257609ca6e7c6a905fe33ca6e1c3a107a1364e7258e11042a37ea6c2d09503220c7a588ca3501de2c421cecb6d1b42364c1ce82171b7247b46c0439da4320e746c2813d146936869d48df29b13378447ec2151bc515162a288fd01592db66ce8b6d1b5d35ee071812a96db085c6cd4a199c422db450c8df916db388410c82151c1d286610b8df4942b0afc5b64a0f9886369c8704a018c7e1faa4fcc1a51b12154a4cbc3fd202525ce1e88021143525b60789465218d259e19e96a092970184a70400f8c16003a4a2c4950ab10c9e02e805b00b20c8c19386fd0d4a143a490c0f1218d24160cf886f0ee605022f0c4bb01da131a17cc51b230d003e00782f9140e17ac50a86531241003e4a282f9001e027c04d8547013e006c2f089f9143e24144f28523140e26dc04f809100ba006c003805b238a12c44cb83d3092a0f0c803490580ba016c02c88fd0a221be4350863291fb027c04d805d00b258ca17cc00f013e006c17c822491f71bbc378951e85f3027c00d800f211a17a499382f8918f49948704821898652f217cc92105f2003c4a2809f0136024402e8057002e001c02c85e91296101c8f881c301f611940b3893b11e6241447e88fb1042231c24a8da085f308dc04e809105f1252e35d809f013a017402d84d30db61bb48d842f9856e08dc003801904060be24a2c00f013e006c4b9908d2b7a089249fc3292c5924ee32391ae926f192482d4923a17e13c2490c05d00b64e0a488c69f0d461772486c63d2515227615f9582902f0ae497f4815833e03ac78347e1a36218c2297c4bd09d911de37281a329cd1096164962c87bf016c02c82c921290f3e6bd8d96873b38cc2d78e0e85f3015c02d82b1928a0ac46bf82391b090ac611d823d1bf1088634f8dc2801f016c02c82b1001e0d74a59400f8562227400783cf2db616ac2d78701013a015c003805b003201642f490a5042208046fa8e0d1ba2360471181cb047a0e7470990c105f208821cec70105c61c5c6dc839d1c3d0f3e04e800700b6006402c85e91402285449f932712da084410081f5222e373c6fb8df50f3a0c1c10b918e8563227404e809b0bd20ac41e78a15143224fc993836712da0cf404e8007003208441008e13042a37f21e7c2b1113a003c2f485af0be2027404d8019140e283c49d932706ce259c19e82111c250ac644e800f013a001c02d801900b20b2484a8203056216bc2f8890d03de08446fa42b1800e006402d8059059242541018a17013a0244500891103ee084415893991be90e7602c8dd102f6017470c839d08ee006c00384d109d214bc40b88150fae1f841ef842507ea0fe421c83cf1c29227636185e926fe17a46ec919f113a0b8404f809d00ba016c2f491b10dda1b744b9489d9bb225cc02c805b296617a4993809b0122001c00c82011c52252c712893b113a248430381f5124656f449b81c3034a3782712c0070032080402d8059067a38944b3494b800e0064100805b00b2283c4a58e2583ea3892714c007003208046fe809d0122086415c8e309c4b373c1838df69c2f016c02c8dff86520c8a6ecc5e9122d25ce3008a06928b360c6fb823f1c49245e35f85892d25003e2f48e171bfe390400786f9235d003e02c8dd900b638a467c809d0122397ca9486bf26fe1c3438b8e4f001e0c1c37d894526b248ec4b982b7122e0a9c71955299cbe54a4b2a809f01361522a94c69d0d421a942f182e100b2376402d8e291c9e0c9cb1a4e5f80b2376402e8e5e801f01646ec805b1c52003c00d80071c9e54a4b1ac307128937fe02b809d0122001c02d80190bd24c9c1008dff2c6a5b7615c826aac6b58d410c8e32adb717c45034e5f8a1a397c4f24e17813a001c00c82111c2e08541008dfea7db18140fa93ed2241532e35f94caadb3007c25f91f324861422b6bc32b04aa0a34192819101595a463029690ab3b0cccace518b8912462a825d04b1c695b568b185deada7121c247862ca32300ec8c883d0ada307d40f78b8ead9f07d484456cd84c207f2b65c68d05a55b1e0f796c6ad931aa430d56c783ea2df2844c6390b4e20d43d2953d21115676b3a959ca24f449ca0954c18c825302b62c1b70aed1dfe3bf859ead8711641e956c18c72160496c56bf818609d2b5ec6390c76319ab5dcc3d01e22c02b5ccb2d01e23252b5bc1f715855ad60778b12ad6717ac64f53378c7e4cdab58c0bf02e12ade37a8697013e59542a04aa5954a2adc55f56af8d860beab56c6472d57162431756a983ea57aab53d2e52cc2355ab31c34d2b0250ec69b83290e4e598aa87c31d0af6543ab31d6632a395a962c496a38ca618bab50c6e520bd5a7e2499268ad3b0d94083569b85e60bdc0ca9619020d5a661a6839081ff47cc07f8508a6470db43259322ad2f1a9c17685e6ad2b192c97056938ca61772985d0b526155a460fa92c0ad1f194c6ab568d8dc620a2b45c4930cf55a263258d56acc3) (ReplayFast.packedGroup 6 0x487abbdc2a918495de62fe92c0aeef068cb13572b8d465caabbac0f125955dce19e8aeaac2f0efcb0b4b09961251bc6325667acce5cfabb8d76f15be03bc511576f81e203ac52b576d8c722a42bb5c62b0d4d4c4e0f49312ae9304dcb135747993a51bc59957238d461a7c2ef82ed0e355c2e25e852709a95bf6ae58cc4aaa318f4aa8569d8b125a72a53c63f294d5b660629748ad8b0b34b7e54978d6a525a216c42d2db1056e195815aaa070cc4a8148458c722112b54c6052d51471e0c691c6a7ab0cc49ea439b88760e6a1f7c69507dd430639696c488e31464860446f88e211ba8dfc0c7237d5a060c4911094371624b4041db83b6286a55bc09b156d250623e89408523012414846098e021822a3cc01b28f14d9e28c9366a6fb1ca49be56438e4a5c8ab0cc1492e15442e027910a8267063c0994f99890e3e62ad2c32d2c85561e1669618a70f1b8cad252cf8c7a4b3a99dc63f2675119e35d9386816f02dc23355778c7e55daa9ac6412b0d483e320920e849b19041265479800e54d29b6c51728f14d9e396936680db01b49b643eba1020fac23448b98c5a18cc24688b8adbf1414b6f54318636025404b962f2862035c72750ed83224a021bfc37506fe1bfa6d9c69d1b650fbe34d86a307dd17b62c085ed2e8d12d625a90ec887f12ec43794e9102210fc2755769892210846fe55dd8d5e57726c6c1a31b195d9e14f84910cf55d962c096070bd6506c01f53b98a4a4ee2bb1c2a913f15d8615494e6aa8b1fac24c881f25c255142a7575f8d4a1a74a8585031c015d762c085850e615d6e32692e0ae431c9cb9054518c920c74a289520aeb317b432086c8ae8f5d1c851510d883e443420e53298c1e4ca29a7c63b269d5d5e17e9662aeab193444193b6aea70d4c7de53b38d6a0cf489d93b321955d4628c9186aabf0444aaf5289a5121b1aac9c0e72b255d3eb238274ad8b146cb62574d8c9248eaba5c63d10515d2624192a2ae8f506c2cf574586c64de2ba1c533252554ee31e953aae83076c3ea573f81e20502b9ec1f720414bf62d092fd2e5d5cee29d86592845411e0309047049d5c061529700ad3b194c8f586350c8e34d207fc6c105e65a7417b40f7886203fc26080f7007200c484d57398c6618b4b9bc2950cc1588632696208f0f014c3c3573580720f42b99c0c303855cc63e0913a83cf08cc0f3572f857e0b5aa49d4931c695cb60fa94931e595cae17a82f7052e41cab90d7210e395ca61a697212a15577e24a95deae4f07d497c56998e4e0ca4b4c52f990a61ba441887a525f15c9632081f7257d4be6b6585a09f5754343508db49f034be49004f3da732177a384c33d0e113aa678b8f811d523cf47d58faf087a009a87ed0fd0e15384e709843695d303ac0778ae88ea30afc3a8475981861d62b91c6bf0a6e197438c57218e4e0e4c1c896610e355c7e01c943307a15c7602f823b1f7152261c7908c90f3002c43c4b11812e522254fcb1101e203ac54f4083817a020ab8dc03523495c663969358ae2f11f421b443f887610fc43552b181524ac2b8ac16d006205aab89c037006605bab88c8290d0a167ab87c647287d43a692490e8ae1b035c096570b81ae061c0965709806201fa1f7c38f07dd27ce29189f29c1b154c9f284ea9037572c66845f58bea206a29ac5351c194f4e32293d2a1831a4c8605707804208d414a8208addf07d4b7782d8ae0b1644a864de39bc237941098de2ae070c6c3bc57018c0218f432687e51be15bfe323822f065609ca9a7c4950ce5387e416879d269e1682703c63b260923f6b7f88fd1bc2381c2a68e0291fb23f410a8e1f0a9a386ab7fce731be6153473d56fda8e6285c1a380dd257a0bea9fac2c927e900fe1e1803eadf71bbc23656f9833e03ac12256f78d625bb465156f5833e21d2b79c6810cfa4352b78c33302d55bbe97e85a2addb18e4b4856eb8c9209ac13a86fd0c5211a2aaac63b2aa95ba633e921eadcf03b486a529d81de03ac5854f9b972212545b94efb80ba121c94e4ecf9f363b3c75482391d89011602080451df55b9625281c4adc718ec31c8c6cadc318e466556df832655fab6dc19321e95b0e164927cad271a7435282f4acab5834317524b8e5a0cc49254e319c62398ab22c6bd2c6b39d417a56338c9212bab10c6390bd6160433988490b3d585e078939f09951e56123879505a5581e25c83c30989560e0cc8546aa53191c1178632aa1b10c48e254e1812654c4062899d08d152ce37786ed08c611aca32c0c100f94ea63719052a73b1924b0353998d461a6c17953839cea52ca951c29b25454dfe07c93ba8d9f035c3674fbd86620e527cdcf9b1f7a08f47d04f9b847e08ec7cd53218dde4c82426c1912c89206e426881aa5c719842448632a5774a5c6bb526580ae0cb49325297817e095494b527b88a6020a932c0772c8546b6215919f8c8a47aa8c7c7d720b54456257901309664306324908ea0e7077c108505b88e20fdc8395013895e14642594f838c8e09d22edc0c71f05174e2e985db0d4d175e2e885d68e271c4ca865007851e02b415c848f25c90bae16680e105d53e0e147911488df0fdc8d64427818645c21cdc46f0736109a06fc0df2c2d39fe1d2927a9cbf493c2cb431386260ccc85645c38b864b8a727c33300de05c2719d5151a7253f2718ce5907ee))))) (q (q (q (ReplayFast.packedGroup 6 0x230e2fb860118ad22fe0788af4916f11bc393945c9147542c34e851313d9225629992e4911f194c9ab46df89ba21c22abc5330e4a15da237c6e50d12294c5d5947f17510fce0008a0d248a08acbe443cf8b12194c31786ed26ad0dee37190548293061c0a481ba83930c6c09740f589a211ba06fc0010c8e459c11795290c621a8c6c285da814b030c96d40a3818e458a049c0df020d00162c486470c6a34d4a254001800a029417e80010dbe0012000c001000a254c04940a18bd626c2049c3f31145012621d84ea808f084c67640139bce39242a68e448023191c31740058392028c0498005002603d40508047056a07ec00889791129004607a80a1008e004402480ef13650126008888f01ce0124009800503f6028c04982b5143217a4052872d066206dc7de816b066e0d1c08785572172165a008c013000a07ec00880fb27363662050c0a501420044b3b851b28e62394464888f0097182c6be4047814a0f3c0258049008e4e5c323908f0d321a4c34a93af05f60cdc1bd837906a6378c50c8613116e22fc81e88c2916f011c6728899821233821e7c0a50e5a0f3c45b832f07aa146c9cb8898916f028c0498049000a004c15a83ff83f658221e7c049008e1a6434982f681eb03d445b96ed117d03d61ff8909272e03ac00280a5002204d407a8093079e244c03f864919c2423a489c005002204d407a83cf0c8e02941978049008e423c13a86990d2645221e7c0a5065e04d405080930022001437c96770a3201fc13a8d7707120f3a484d397026a22664a680491b2617a40528047002200149c882f106fa0d1c07a93bb117e2264461888f21c90ffe1ff89090146024c15a8913261225a2484c0a301260ad4484897983de25a61528df892135bb4484496389b2436a22dd41b1b890fce4bc800112fa0294049804b008e004400280fb0392258c72380ef036e0fcc4b440a5814a54dc89993971c0a116c9d28e389b1336246f955378092028c04982b9272e28620e8c32d03a14f162738436a5af1af4494445b8092116a80cc82d0f3a5b2c7964fb78b1259327a3c33300f63c86324827492df1ffc31c85eb12dd3be6392956c93471604ab385a08b2b165496249758c7e16044d1496f8b024b5a4b4cef91e4213447914963808e4eeca9b40a5814a028c04982b912af0aa4717495389b20722052c0a30126001400982b9040202944a6c0492c1124762c09546913f0ecc0e7c491215502964b1889f12d216040528975278a3cb441a87a5222e073c48e489f929a227c4b795bd0391227e0528975113e25a4025804911b316243299418913f255c35785f30d8e21743fd889f271e254a052c8d905fe1c044a680a50146012c02480472b7a13644b486610d6619344ab90191e8e3edc26885af2eaa258abf7c5810bd6167a46cc70111b1578e0d995e2afdb08cc19255578072555abf5c2c924990c76353831d27795ca6194834d2a4e5ca2bf4c62d0c660a549de57e7893212545d357e59f3a1b647cf545fa8be0b54344868f27f54c7631d931cafc71bc40b557e18c725f7e0889224a6b701649ad57dd8dda18b26bcc6011af15f6e0308d769d4708e4751499787f2265a80bd00d202e0fdc80e4e95809e015474a57d98d4e5f5e280848707595f5659b8b270a4e2c7a3e7c1112b351d6e3ad87cf078930366068c250a4e3052be9c053009e015475e533787864cdabe8c63b2d415f3e25e8bfcaf8f5f1c2a057cd8d4e5f2626097c8af97146cb7857c9897e008ab72c6492dc902de02a80b6af8f1524392871a9fbf19c43338fde9f9b19a47e64ff99fa219ac7fc56d98c76125433b864b2526147c27756c18afa06342b951bd8e4a36b42bb96d90ae53d3637196c09e7754a42448fb29e6f00cc1004f3580e65bfa0c0c6e10dca2f8a0bec63f244905ee3238591045a18ba0b9c17302f605d40c08f4c82e73cd40b9817d1e753cd679b8f34a2cf0cac11787488e8b03c4671446f88de1d14033497b80b625ea0bfc05102fd35ee0c883191af5445606391bd090644548b357c5812a02a425954a5a94a332abe1c34d2f830ca418f5785a2a60bea80fc1f725f5185e30b97849fb7407c3348fdaaf7f33642f58cd6af7b144c298850caf771c6cb30871caf73059c0b885172c5d5ede06384b29d77014c0278ebaa54b1c9c1a68fbca24b449410e5249a4924a92a31c3c328c600fa439c87326c95ed634f86a30bbd034623480d108c55ecebd98c790c862e4abd9c6410c7e2dcaa67cbb318ba07d46e685f1299d5ec6199832b15ca1b9459897af8c725e82bd6c1f50c021d42bd5c63b10d95ea636085331b595e9e218919eaf4b196c31757a3a912179a2a8c10f0aa15e863009726af3f18e498d50c38342430a85fd0bf24795e76077939eaf37125433d579988425e5e32991eaaf2b207c3e081a521a6229c2a945518aa20dbabc9c489086d5e4602b826aaf1f0a6c1b3578d8c7618e463d53ef84224af4145826a9c2b4fbc70a80eb16294c1e98387c0af1718e431d8bb8af1318e4b93540d8aee0624a065667822203c4b3357878cae47aaacfc1112b3e435a6d9d693052e36cabc2c5f51fe55e0e94e80f115315036a0681bb0aed2d2686b819f16915e0605e81baa73f4e7c45556b5af0203acb5a5781954203c451b577f867a1b84436884322261a0cb1c577d8dca) (ReplayFast.packedGroup 6 0x43523ecd52f086e008439186a9043e18a43118d3725261bfc856851f06661f62189c28120c20c4c6188c2d0bfa18e456d86af175630ba189c28120c20c4c5d5c61b122d19461978396862711bc6f385f50c7611bc6f9863b1ae60f0ca74428186260c2414087230ca22eac5ad8c2f185a18f46194bab86121c8c328846f1bce18ec1848bab18522d7461d8c3388de214c4188df0985318ec1e1846f29512d9e4618b66975718ec61c84bb08de21bc40094af150527b630a90a48eff1964949470f918611bcab487eb108e21bc40084bb2aa2192c949851f18860dec21d90a28ca31aa423786470c661bfc2bf8333084630ac5d38c27185a30bc61484bb0c720afc35b931a884718ec2118c4b186a3104ada84b90b65108e31d846f084619445d48c3b18665eac15f84bd2761194625d83c30b6711bc61f8aff01e24fea211c46f175e30e462b8c4309760afca1a428186260c24237870f0bea0a046188b5b185e18f46b5428186120f2c23782811bcd0c262c486530c690a0631d846f0bea18446b98df30e0211bc25d83c31f8a27b47b69003084617b418383091ff61c5c31a90110afe163c140877f2c5240042d9865107c117b61e18bb3176217b45d5470f88de191cbcb86310bea1c3c623cc31185a30bc35789938c721b22387c46f1bce18ec30885f5079611bc6b88df307863f144f68f6d0e2e3fec1838d668627087c1898e010e1e1aa439186b91a6e50ec95c865b0c42189c28f82350dfe1a9c19982bd0fb31f646158ba7185a5f8457a47d988de379c31d87d91326311c25d83c3187e11bcaaf8bb0987f11bca00499388de2be457b8aff2f5612e44c947d9987e2bf2387c3131c0211bc38787d918622d6c6168c2f0d5e5d623ecc3130e1e1f64700c6bf0ca65444bcb47d98c7611bc2fa8d730fb237ce61e8c3b1ad71abc36447d987862d9a328c7d90ca12d9e2379401210e07dc5b34d679e9a2ec2387c21f1ace35ac6b386472f2e11bc6f386472f2e087c3874d678c8e5e5c2fa8d671adb30c46168c2f0c7235b26b3c6472f2e11bc6b38de7989630d462695b52801359e32397971bce18ec30885f50796359c6b94de788de5ec419995dd15fd359e323979708de359c6f1cc3d1ada30ea6b3c6470786359c4f686ff0e1a18b42bf9085007d35ce31d8d718bea316462b8d6d8d5e2b6a69dc43b2d292b6e23786c88627087c19b831315b61aa435c93ab0c8e5e5c69d8d6b98562e9cbf08c2c9a7718ec6b58c4b1a7630d26b5c63b187e311c69dc3c308de21b4a009113232a2ec261fc63b2fbe2eba56dc31305260cdc10f846f187e35c411a81e31a762b6c6b64d3ba9961bccbcb4adb852608d42c881e30bea184469d862d0de62b6a69dc7170e2634ec6b584e91ae935c619b8c3f08de191cbcb870f1adb312c61a8c4d07865002387c63b0e1e311ebef8ba88e1f18ec23784bb01e252742fa8c5918ae1abc3874c3f88de30ac5d38c2d022218e49154bad818212ba189c29306261bcc3238adb8d824ef24f6d00f200613a47b6470f8e7e3162189c29307960c4c11a81e503c61c5c32987130d5227b2189c337043e11bc116870f0d521c8c37f831315b62bd48ca91132f551c3e1e5870f0d2a18b438b865313db17d43088d6b1a7635d46b384e9189656d461a470f845a0cdc10f89ed0e1e47ac2378bad185630c45d38c27185e30b425d82bf0d5e5e7a5d6c46f0c7621b48899195175e2ea45d69387176527b623786ff06265ec457e8af90c72482a489c22f298654a2467c32d240e5392464d631229522de45b831b1b6922de32284312a1a18c42c49198907f48bcb4286a11ac911be370846f0d1230fc623947f15111c46247854688df27b446485330a3e20fc388846f0dce35b445b8d3702b6194c4678be715ee30e461b8b5d187659742f581f7257e207a467c83f116e34dc32989ed08de35b4464853d0a761ae43918913119d358e4239550919f1a243438d63119e2bfa6b6c8c929e611ba6b2c51508625434732850c93db20fca4c846e919f00042378689119e2be457e89ed015a4084bb28acd03d23cd457a4d6381e24bb24f6c68915fa27b48104a0d987a56dc62c483f941a136c46486e11ae216a435f85890ca64f4c6b983cb095a35946b68475116e1c6c6b186ed050e47ac3289081107e463c6b44d718bea18446b849cb80025f244e580229b27144c29986a10d3614243128952941b2324392853328ba11ba38fc6210e3d2226444936d0c462832624c1f7150527b60fb8afc93671a9c4d8c001230925f6000853325ea46f44a949798ca6251a4a9c53324ed253628a902892270d7c32d871a921344f4ab8955091cb158494948c98dc61a246208c3528fe2a0245bc35d08dd1c46000846f0cfa1b9c371872706520d3470b88b70e2214cc29c853711ca313c360871b0c96194c32d8c4d015a17cc94481b921dd1c4637188c911ca313c62488b70a3e11bc33e89090d3e1a6c3888e012dbe18b485386452bb5242637188c911ca313c45b846f069a0ca4393867d0dce1c6c3258653091e31342f99289053e41d41ca48c9916e11bc29d890905fa2322484c001069a385cb9496992a3a1a7c94f82312f852326237834d11921c9c2718d710c22419414248e5800211bc1a68e172ead2326237834d11921c9c35f8284919317d42f484dd09a5)) (q (ReplayFast.packedGroup 6 0x52522ccc00100f6284c7bb91e3115a05ba2cac0010a662fbc31c898508de1fac3e086c112a636b419b829b06ca56cca16965e8b2716542c985990d2117b61b6821f053e4cc22f0c28104911686124846f0b42501c61e45a184920a0431c846f186220a43fe9607188909262d08c59187200142f08c5128de2bf4124863726060ccc03d84312f2e310c2fa84b91119178600285a10a2a1b04270897c8b731c942998515260610c46c9922f0a1a543434e905d1cca36b22d0cc2d0c76092662c846f04911616324943e86af000428a86b90a6649bca1d936706ae55f4ad9952f2f7a469c8ee4583878618e4930881f108e13bcab7934e8847125480242c5866601ec8f1816f084253da124d20b188502162c49658800b001404282c504922ea461c8a7d0c7230d42378423203e2d72211c7230d5211bc1978649126e5d4457b8c3701d6068487443c5866214744dc4249878a001412484230b062d8454082bf01de07dc16b87a1106205a471a8c4d1e5a54ec2bf821f0c8a5a8a2c1c005010a0b141e2824908464c0c25d85830b0a16e42d083af218617840768b6310060afc0fb94748b73000485288710d720cc498b83128b0b21c485286b90d52161407c85a125ca14e42b093bb0126162430a45a1947e289c62480f111ae5cba2c2c3532495160e04282fd0589108e54193a1188509269818baf1676191452980ef03ee5cb416c94930afe1e845d882a502d2194c124821f0c5d0f161628085000a1aa4324832f2ea20bf436f43af88de289c07790d4858b0b14186caf518710b16162830d0c020eba19cc0ef15050c363008bae858b0214002830b06720c346258beb16c207dc31c846f2ac2214c325864505890c3625d830d260611bc37487a51b990e663229796861b4c0c2378bed16ca1c3cab0886d0842192c8898d37066e0c348ca43398d521c8c23789370672312c57d86392ee90ce63548723126e2bd45f68afd1506067cb33430d843e1914318430b88de5ebc5d742c7866e2432042c0fd1af202142379788810b02146258c591aae194c62b91231505021604280fd81fa30e2162c169106218e481385a1043e15fc31740fdadda30f2066c64900f609ca042c005019a02141408c4e810b001406686390976001406680fd0c8a11bc36086e90f6202141408c5d0b125e5c329862f0842087c1bd851f0e420cdc8ca428188de501a042c5a9010a533a07ec46f280e2eca066cc4b175e31645f680cd18ae03f49818d790c8a5e5c21084bb0502147c275940910190a0632986c10e420cdc15f82810d9903f600086452f2e10ac21086530b1218bc36084bb08de03f41bd90d529d2043c088851f01ce0ecc57e888f0e4214743788365250254c40b540cd98962ebc3608c590976260c4c0843908de17cc35782c50e7e1b1c36480e710ba4c0c31e87fb101603346de864f005e1f4427584f10a3e043c088871915fa1bbc378807b02dd0b1662c86af175e312c4c18981087211bc3258adb0c7a033635784bb0e7e1b1c42e88630f521fec41b8dbd005e0b1434685850b060f14bae87d3019a1e3418683110672088a162c8550b720b1c16283990e610a0642e88670f521f24186830b06da044410f829f26622bf2042c46f224d001600280850502108c6168c2f0c7217ac237972688471f6431d8005010a0a0421183c30bda3134bf788331002581c62045ed8bda108e31d8005010a0a040878c4b08de21b482994e92176147c8fd9293118634ea140c6b90d525a1c2c48779032649f435340859436021207ec6530b1221b482990bb0a3e47ec44784212fb902162fa8d6d0bea18ec6f1863b1ae60f0c2378c3f29523132002c0850d2e1a7435086a501fa1c8c14084232d0e194cbcb969d000a0e3c24584668fb330e431d87d881fb03f450dc61b14352bfea5394049437245c50d90612d3903f623785f5188e17d431d80fd1bc50a0634e83ad2fae470a07ec0850c7612dc6b983c308de4b12042c0850df20a0421185892f2e418407e4423884630b457ac6390fb1108e31d842318721f6623797a08847108c1e1863b0fb23134bf788331002428c62047d9884617b61e1863b29d1108e5d783af98965e74541431386a65c82140c0850dea1bbc37c82810d7e162432997970e364184b4b428188de17d462385f5010a18ec6f1863b0c2217d41e5846f1ae60f0c7b68313078617b40888c3f05010c4ea008c4c85032bfc28d84ad18a61254804408588de0a04210906106261aa439186b92a5e10dc1d786a7057a03f40428c2b174e309c6168c2f097618e42f5858108462d6c3878be518521bfc1988af503ee03c497e470faac255bc1bd4423985a30bc2c086391856309c25d86a908de191c37f833315ea414407896f281fb1aa435c86a70ca6512c1768d36810b18eca978437075e003401087230d521f6407e8c35175230e461d85eb0b02108c5ae80850c3e34dc19b85b31aae2f9a2d9c46f121902165ae8c3908de18bc37f864b2ac22f9c1988af7010a080c03081111d19108e35486470dfe0ccc21140fd8c7611bc07e8c4b189a56d484297ee81fb03f41e184bb0c761c8c5b386a90c8e1bfc19985b281fb12ec31d952f086e003400f87230d522eac5b2870f17da03f4614c61f1aad03f65b286ff06622bf46d380fd010a5f6a5d5c6a908de191c37f83331b4e) (q (ReplayFast.packedGroup 6 0x1fec49746638a4a24bc33187ea9fb31b8487b4fc580da29ea331c66d0cc654127ddc3510159363e2928d8e9edb0cac7ec4dc3a73a3ddc01d8dc29e6b07a4a4f4efb95022cea2ccc51d0b313a3625d92e921ad39fe28c857c9ccb10d43164e01866637ce03d851d02d9379e39681b71f79378e31c9304858b14741624d738caa195c0564d718caa4e0424291ea86170c2c8f54d6d869a0ca436092e51aae543c50b4809901213c2615cc2b0e3135ae15496f89acf025c83547218d7e194c3904d3b813202a40dd4c2d8c7618e46164c5382362bda626d1e1072530a6393837d185131262c0972c88831104623cc47087a10ec7684c479fca111476944419daa3fa42208fe6988b19ac7174c418e360a3c1ca4c3fac5e43d429c8dac987b1c74a92871a987743d49df4c27865a0b241ae95b92b5a56625d9ca7f0b712c06bb38f7695f707a457cc0e7117d2a1e3f59794944f1ae46159292873310c41cc48bf942651f47a340cd86660332451d17904d9108e73a901486af1a8435297a284932ecc45680ad018247a207ec1912a55001607e8249000a0d3470b82fd184d0a060d093ca81fb0a0407e431391461b04a3992e52d8a14e40964281800a0924189842308de0d5c1408c45150e2c0431c84b92dcd108e1a683290e4e22cc32286990d265f04adc950b0e3600040d99503018e01c485e971f00290c4e45f84e508460a061408312917f001412488a3117e30ec30d8d7909c203e451380f11e65289e5808af915f6289c358942898771c9c459861b12f735e42708d6e917f25ec00282490c3635e461d83cb09c203e48068f33078622fa61dc34d1c2e06dc952851b036e1c9c27090c10afa355c29c85da92f7001412488a318b2310c62586b128522a0a451c533114516e628d85b8800300044bd4c3580024d6a619c0012f9930be00097c8985700048de4c2980025eea45cc0011171309e000966297df00048764beb80025c825f4c00128a12f960008efa976700049b04bb1800249925d5c00122092ea60008e7e933b00044ce45db8002176a5d3c001200d2da600092a296cf0004b6b4b63800256725b0c0012c3d1516000854496bf0004b534b5d800255f25adc00123652d1e000961096770004a994af7800259d21aac00106a92b9e000966095b70004ad24acd80023eea540c001236929fe00095b294f70004b094a678002460a529c001285d286e0009520942b00049a34a0f800245924c2c001253d260e00092809303000494648d78002413a461c00123f122b60009236913f00048fa4889800245aa3cfc00120f51b7e00091728be700048b640ad800202b21d7c001207d008e0008022861b19042f94249861a11bc1248bed0c720ebc1248bed0dbe1c8c354800508de22cc5f283c326a5092657a879f049200142378c5115fa369c0d188890ede20a4b9f9303021e0caca7648898ffa4384621483383464f1a3ecd2a9271d092636f8af504911c3e195870e84931c8c3548005049218dc31d93032476146461647d3833e0dca3cfc6df0f3e2bd435480050e4622cc2378c51185a18ec43787eb1046211c2ca479f8dbe0014196879f2bfd1f4629988888f3f0d74a7586211a6d1e361e18a7a8e7f26c47d947318c76563a211c4ad079630c4506842318a91c3e11794ea8dbf2bd41ab45f383ee1d122f3c533245d16e600087252b8d0d5e62c8313a9422a0a185d0810bcd0c0e9208952800b001418641cf833e03ac3cf4005800a073c181830b06ae0c4c28a85850d7211bc98185b9214a17a42f98829104a1ff4b9d86df0e1e0ecc98f470f8c8a10c428a951721551b7e566939316bd17ce0e7800506061454185858526060c4c23788290ffa283a2dcc1cf05fa0c2a189c001039e0014181830b06620d5c35c82fd10e2429498a831286af4bd41ab43af90de200457380f121c22fa2185c30b08de17cc31c86e90f4a16e41d7966f15f10ebe23786390dd21e9425c966f075d17ce2dc830b1b4e22bc62145b9839e1c8c3548303126e0c2c00293030be616e43548937168e11bc80f45b98b72073c18583030e461aa449b9303000a17cc36f851f0c0211bc3f5881f108e193c19b8d370c96558433a8b6306d6154a36fd43b066e193e15496a08be71c8c3548937260611bc5f68b652ad221bc24888011886496485145e1886214322dcc1cf000a0c0c18585b90c0218e435c85331b5a0cdc23785e10be62fa453f96f515f117ce35c85331b5a0cdcba1864b097211bc97084912cbe067443a8a672dce2b9a2f0c6b90a6636b419b87230d5211bc49b85e117d224345af45e18c725d0c23784b90c964b8444f92c48b731ae42998dad066e1c8c354846f17da310c54185b909725b9c57e893716ca0a9c1b68a150f8116ce24a863b10d516868ee850c86072bd41818c388b2b0aa4b6c4303985a18ec124c46f1886520454141cf8616001423782490b42178461e863906064b9428f853318aa311425c87eb258a207c1d981cf0a9d164e3249090860718e461e846f17de165462a87eb1052207c3fe83030a3e31142a7889f21450c0e31c8c3d18aa1b042f98b69188a0c0c35b8c5d0ca61c8419b85b286071b0423785b30c7220a43fe90a309721ba43cc83370e42192cab085930b360c0c81345f3988a11bc61e88290ffa438485180e707665aec5098f77033a) (ReplayFast.packedGroup 6 0x29fc83b54b3a6e611aaa54c6ed2966595ca545537ab2a20a2886d5cf221940960598004941b409450655339c46335aa98ccaf21c2326aa95c86f10a6200441885a50d1616042648c9eaa4f1b0417a91530e3954960c5871caa4318bc318858f086d4866097819103261c726f2d2191bc90f661d283d8aa1f0eec1df8b069c4b3894a874e65a7f6016c4d88e6500452b560d28ad4aa3b182c90f45bb8b0216ea984d30908c5545e31c863d16854a9620984112155359631e8b8e8bcf14cc6c985e71aca4a9238fc71f063d5446322975095ab067c56a547d8c7a18e45a94b2d8c7e1ba2579d47d15e60694596550f98f6190c5ca4cc58dc21b8c6624af394ee51f45795505833e2422a7bc535015953862c4927f1a6a177aa61c0c72985533e39788ad02d9532e03c8022a8db18f431c8b9294fb51b451b497f92fe36ba3c6ca7d0f1a2a0a7ffc5911ffd531687685a0a98758c415b54a9a6e6008aa53cacd20ed527e31e86391491449e2ea9126a89b51342354fff93623ffc02d93fa897f048c28b84bf086a143a8bfd5f922fd52662729096a117163cb83942ea02f025c04c86609fff26c4313861d013a422a3a0c6e10e81323e37086e3191d265e80b8997200a0fec7ff43e5874e0f94b9c5025a04a526464d549d8c8a4714a04862ca9330eec1df8c78a04b0ef41df8c629513409454446058c0a5efaa4ac4a50c8a0712a3ec1a1033e306aa3ac63b0c7231e2a36cabd034629daa31c63b2ed9514655d8a74a893171c31754418dc61b945ea54358dc61b945e85145a28a330287bc64d21ed422e2c793fb21161982a17c42f238950b62438630a8531b945ef49f58c7a18ec4fa481bab96206cb7e852119694ec69d88c30a0fb41f484b53b1a7620f42736c4e91cd9505e6cc82131b35372e00f83d098ab35cc0424c319cb239bc1fe8e78951330c424a8c5492ff25fc6e54a858932124c5474a3f95062a245429701147d4b8e971862ea8130a5411a5405a7f6418c971858f21154fee317863100ba26c29e0ce1d278238129f4c5d925314ec61cf9096a3b7025c05381bca0474234718501d818e476a7eeccaf197e149c66b4fdb9fb6408c7ee866b20394ebe8d0929925254e965568ca903422c7a9cdc05700ba11929cbc0c509614e4629292588997124c265459f90a620c41df859f0d164b12266c5eb0b02518a265c3bb01da100426684ca92fb1b044be536dad825e029b0c35d2f514d6e3608952a6af5904ba490d6a6a718fc9825347892a40b2991c6c7263f217442f882d2e214b5602d805725a9155e2898556a6371a2c26453198dca1b226dec8ab1b7a4c5e07382c4a62b016c02b8272a5fb0ecc97e53099bd6105a7efd5bf1fbd4bf60f48b00a5f70ccc03d888ca5d32a448008ab296a306845a84b4d854a2d3296dca1325733d1c05280cca56b40045e852a9a6be3c22574d3e915d229aa952c69d1b594a8e7bb8acd27392c065808f46a48b2c444615207a48a512495a8c16864f0c9c9034f3d85163cf21f9d31907e54a7e19795e2a51b1ad4b8552598d6649620bcc0b902f135ee34f8d7a839306440e452818c725fba489c32b122549de1d19078885b145421651c7818a471a62dc00518b5452639291489d2b014474a52658636543a930c6e52abd496e17e9644a1d31b948744be980e2538207bc51501ed0c5e18b8be896cf015c5b348838c02220a92cc6012ea906ae14f971c82f305e40d5524b8dca4bea59dd527167549165778a33034a2ca21abc69d06ad35ee3528d7b16dd2a2e1df83bd1515260603b803c86c3219c3e488630e7a0a9c991955086bf0d841af89809fbf5f3c5fd4fdb9fbe3f6a920c1b70a36594406b93be9f1f283c18f42c587660b127c6c32d02e13e2637686f104d90aee06b80fa84c3098415d4f39897a149caaf4e9f827628ca07acf8f1f1a3a7c7c38f8901ea3ce2891d441224548de08f8022832b065c0ca871ca457107420f83e707a53b36093922b0a1a1a94766522b824e143a905d63f0a81481e1968a1b2b593bee1948efaa3e70f0c5fc5169a2d209b26bdc5331af636b2092cc2f024a47ca8fcce752d860bea6eccdd923461c628c7d2bd231d47d60398468a3872bdc0dc832f072946f607082f4a36b00cc01b8170a3674adc17d50af8a361cb4857503f8dda40fa8ccc0db2c05463e108828b04d9461606182b4a307137c886517987f636a28b9d2bd2ca945b63728bca95772cac0cf81a3157545ae0c8978ea2d351b41384ccf8a42333a8b2c099015207028a4c6c106ca14e438e513381e24352893d0ed01a1441628986fe8c0b18148825123a94a32da882c5f919a943be0d6839283cb079431847e386621f8a876c0952a95430e36284e2a1731b0c17982f5041e04148b45085853e414a83dd25b10fd41d628486f50d4d41ae1f384c30ba541961b180aca0ab0d641ad80ac8a8f151c0c9850ea0a709b479b8270a09f14945c1504788c65c6c234503f8df215f20c1c183049d40f60cc80aca03f536cab95015a5ca123c6ab501185920d1ca0b9472a01f07a4a62500d897a567a803c3c708c5400e321904692fb144c4be4f3d8d860a341478f3c9a73445c69c913a98571c9461550018c765a327fdc539075d3fa629884330a113f9e73a82fa9fcb0834b26465f891e2d8a32ec65f0cba02b2497c52521c2)))) (q (q (ReplayFast.packedGroup 6 0x8bc1b84a0386c22b3cb538b0686c30c4c56783610c1618ec5ba87c314061ac436386c90dca218c39e910d21e2378c648510d96522b8c7f4934715ad2dd6305910c94072b3c58d946f19010d8656791c30c1618ec3e191d7239e1ac436386c90dc61b9450187250d822dd4a1a8fe906c22e2a5bac60b159e4d845ba51cf8c16473a8ebc60b260a2c6c59986b10d921b8c3728b2326c22b8a0f3c2cf03cd473e06980f11901470e3058313159e443657794111801419637094289fd30b2485c4a03a60a280c64e4b6b8e4a2daa6f1c1a32d2d2dae8a486c12b4a1c649bc853720c92c261e184c88f871f043e191d70fd52b3e7f4860b1bc62c245b582c906ba24045674b6b9fd24432567c9f5159e530406980f116d544363058639221a034c0788bb50dca1b243588c5ea21b5df456e50b99202438c08a50a781e20b642ce92529bc7182c6f150938b122d827f4c63f2d213be627390608cff4c8c33f867d25b1387e3708828959f53045674e07a3de105a6cac5811b292a2e5488a9d07762a0a3c6ca8b0f19280e07880d381a619f43448a028fb303bc3ec4d6d8e4a59b20f3c59103cd049600481248b330ccc2cc4d29859a473a61dc58f285d198e35a866297d70b3485c40a18c7202825f4c09123852d7e28e8be8824b026c0924abb86d22aea4e5cd6d28e5246e3729400916f246c4e5483f916e20fa4c8c6392f591f8e35a93b88c3304d4bc145b7a862072218bc059062d0c4e2db968f0b6e355c4c8828f202a182c18983310d8a184c30c86470fc62d7c0d688c300b609ca3f1d2e72cba137c73c46198b6e26446ab828f06a6182c18992e50d820cc415a92c70f7202fc5f586190fc630ec84947e386a61b0419882c928e6554c8fc46198b6e0d4c3058313066226446ab828f056a02fc06381b325ca1b1428b97a90fc605b4090861309be50ccb01910d0c3126462db8d570ca616dc305831306a61c9ca818d571f7a06b436286132bc65692189d6ed0b6e355c32583131322575c69496e90d8e1b2443186e50e7a2f649a78bb89a534b9428f95990c7656d24c8d2e50a3e40546ab83530e4e4524bd48d29132250d436486810d625bdc5e69261163526464c8965c9a530f7c50b91c300012c76117815b26010c4e18989f52d210c4e2db83131aae34a44fa864b1c0e19f458e885324961cf4b6881ef269e2dc2703c6c51c0e194c3094e0793ea4c647034d29a5ca355c36086c50652285ca39926501f24d7c26f8d28963b2d0c425c2a510950c4e2db83131639381e5a181ef1aa2483258ec9f506a65ea46c7943516390c4e2db834d0626363e3298ef896eb2b8ca088bc48b6f182cb7685b693271b94a0345b78b6e2dd4bc6899316ce5d1a4c9d77d17bd16de35686e1132616dc35686e11c3e381c9828c670d5a14946c78665214d387eacc920c96cf191c08a96ff27aa015c03a8c5315023cec35189b1023e49322dbcb670b6e18e49a9969d22422174b5481f51c3e29522dbd6a32242217c5ba86472baa4f5434b85b7055a3fa498292e90c7653dea508c609fd34bcc28d8fe929ed16de2db95d496cf2dd4b5192f32baa1a6434a8b66ad47378cb5156bbaa523cec21b56a7a8de3182b51ce07160e504463056a1acde3182b4ed6a917692d9e32393d5022a5bfc79d8b6718a55a5e366886510462512629c22f122637fc7b6848918a516de3628de7066e16dc682851f234e186a712c647045e3ecc6c28d7325c52dd6b4b8e250c1653045ba476981e21da2712d6971c4a2e540f79226ad331a0c423879d29f95a5e305969696eb2dd457f8b809c3f03bc70f569793ea4c12875d35f1c1e43ac42e569585360e5248dc05900ba1432479c331274d23be48d88ef067a23cab26c32d29d54c7684980009fcf0b247f38320888f4c742238a118c9628427f9c2ff1fe52c7636486b10d5e2c74b268c82a1e702ac8795675841a0beab31c6a12e5557de50b9473257a50541785241abee454c1784c3b836e146c9208c3aacc3082c971565d8e5a0d4c6ab90152292470cad2565986a61b045f55655881e10442b9541181e24d34a0886c6ac9b03c406956458c765e6ab20c6e515c158fe21893d30a2a54a4b9c848f01521682b11c6fd04e9587e0c980aca3af19f48eb561388624f4cb9c9017090603428d3d0c10826469aaa9d2bd2aa5173e631806116fd170e2e185cf2c21473e36091ceac2302cc20c8004abc7026c048809d013e4d7450c48179362024440b55dd8122027440b49a98b8e26a2aedca53083921864308f52ab9f016c02b8091013a5b72ae5ca7f2a8e230c73f55c786ca4192adfc55f14fe0d8c6d651cf86ca041417d5023a046001230cc619000a588c8e78c31000956de26f841cab6b2c1c25a8a9086171624185559585525652ad9c42b0159569ead38246a51318f494455ad8c022e4aad2c65b0cb202b2acec5f7199946263008c9a84c300cc13044878d7e194c447871b090e4622accc63b18e156561528b56ab1f18ec31c8bf4a83318045ee44878ca616241f484872d3a5062386c4310a2a36d428686a10e1a4f4a4bac3c312e955f66648b310346307aab8c6e30dca2d02944c2a5251155be31e863b148155b62529716aad332541e18c728b3f17fc2cf55618d7e191c2c4888f2fb25e5a6b2c6391ac9557e31e9560aa971b8c3728a5aaa8f) (q (ReplayFast.packedGroup 6 0x3f9ab7dc3372b7d310e23797af18855aee99196baad3307d44b656858c821804ab14d63ae4a358a944c63d25125a64ab15221921a4884824567583ea54ec3c9c793216a2094a7e963f8d1a3cb2aaac2a92aa9584e352869d2ce955561528b52aa6f1f243d287b126ad4d3e195822f236d451635e82fe9a431b8470a8d20933b14949d947d78d4e0764071899c85d30a6417482dd0bad1d1e3a387d720b616a430951238dda5bea88dc601240d3066b6881a5165707d40f78b5295772cac55d81a1183141ee0f78b7c9c87015c02e84689bab390c72484e91ba941de8a2912319613b3631c9536963b0cac393834d18a62c72583c5150c8a58fcb09484b90962c1c8244d39a49a1a8ca94496d855234e23e8c8870e111d6e0ce96268ac71c943e844d5865a145c3228431269e5a1476686970d42158c83b43dd89725552080c3c312d900be25c86b30a4a525c83d911b10fe220444287fb100a208c87084d50aa600bc08083dd0eb55a2e306968aabc34204af090f908c5094612881fcacc3171494c5173a57a59848b9573f863249f2b9dd54f03b145168919144ae5f0a941548a3ca7a3062c0c6943a8cc357e480b93d10cc15cae15482a516955ca61c78dd8ae4329b4553571da87634dc29c95a4ae3708a4139571184c60aca5a6c2a916991d5e0558756ad9705c4b65816eae175ccc05391309c3b39e470e82171c71372e0048dca921319344845707a6e610dab7ed5f928155be61468d36adeb37944bf8b6d1b42085c0848db8ade702b48b8818b2d255ba68d092990e315b9e2419292805309dc01456dd8d820d4c92092e49fdf19c47f756b7ad6e2932ae9c69d2ba54b0e37792c2adb338543268a9e8f9f335ca9987cf17b9029613980a504e95b5e199974eab83147c2d954b5ac56583469b5453a57a58ac18f52178c16206a868c52321a222aa332c6e12b82485c33294b4a4c714542c250cfa19e498a6d9cdb328a55b2e0c39732a19f433c45556c38d525b0a8ded1bd0d4d50a6a148f76ad871c8c49b46dd8d7a1ca436e56b38dc614842d956b18a021502435c4bb0dc653a4435837b07665da2b2cc3312cb1212e31e884aad5b1494471c54f11c64edab53c6e10dc63302b51c1d522e52c660cf8b18ad3b18f47075635859258d419054498b1234d4a24569b8422553c83955f7959a11a2adcd15f08315016b189404aaf317c466c552b993e03c459a53e5a28e4f94abc5011abee1b0c80853eb9eee4e741d9842127d5498628f9260a5b34b1434592d8aa4f01cc06454ad865e59624f0c5250d6a1b84a2d89e1108543fe8ac90ff256e0bd40538106a89b51342565005827a093a4afc5c112bd2a2600e82cb2a4d108e42c8422941b04442cb44e589ca28341e58a89095a401284cc639213257242f595b903ee52b45cc50998c724164a9596b307864262b4bcaa1192a0684589525b85920d1c92d9472acfb2e4452681a115b159e637686fb072d59b630490caacbb40542a092e4a03714fc40d84ad1512138c80d50ef86620d4487756578c8a0f9421783b08b3f167c1df845aac831af435495d38d421a94b4d45e7812e19142f380710862551a2cfc6390b3d45b6370916caabb1b84aae507ba0f6525aadfc2c9120152b6370975a87d742041f5846a88b71a14343846f295a17fc22d55b983e23e6aadacc7f07863282ad9d22f27a654346da90ed03260002a32c53b015942ae21890ab2136527400594648bbf35cc2ef54df8c82537a24fc645086242ac24f97390d4236d491781930ba941a66b9927e856f0adc83496b0ab2719241318a02aae308b445b551380b6015c138422b845659f2a85d1490d8256fa207c40f08d55336b5686330caa0eb2a3bc00700360f44b2b545386ce5a4a87bc6e121ed50c602d9790a85f0f44b9a9596a6ef147403b9376a85301ec199851d14264f540b64d338a3a01dc69954019ae646b283bc64520ee18b48e2807100014f8608f832488db01ec19986450a3a4ae40668f47142605b4114822d2392035c15c8eff26e211b2388c70d0e214ee608f93fa8e230cb49a786a10e211c36322851d065a1c34a3b934e8e1b048c38648b78a2e536c45b505990525334a2943e587ce0f9232fc51d0c924b7c198872727be164c34c865f20b2417403d8a13277e035c9f093b907294f86b1793d30e2e48ba32fc72706620d34adc95132a16197c38d53d581ae580a9dcd3df0e3a1c6c0c9828f0be643d42828468a76313949d84c5398a6459a9aac41108263dda80fc1990322407a9a3cd73268d4d3e21894e4a68f191493f862d046256ca388c51d08624f4cb428ecd0e214cce28e8431023a143206ac0d52ae54c8e01093e0a633574c54052e9a1ae564c2cb51f5a3ea2b6a932c1fd0625412e82593549dcf044496445a38766168a758ceb10b6a3b9a59dc64103ee41221afc645065608bcb7f807900e630ec02b8a1b1676515c1af95a5085618c2929c1e9217147e603c83d0a3eb08cc59d442d8b12191428a883f238610c42169787233e54341168023024a35cc52991f4a3df1b8cb2050f18c92146473e908f0d321a5487851d78fd64afc0fb9570a39f089c05651c380f20f2484d510d8c96251a508d67914224cca41fc4312a52244c350883ea1e308bc4808f3b24622a026f1c6e120e12dd6a608b3e960f192c10f927e959f) (ReplayFast.packedGroup 6 0x4d247a349138dca18ecbd588750dd2444c0ce891295f307a43e48af89a9b0cdc38e871b0a3e192c866836b0ced17b637786ed066601bcb5f8e4e8aa3154407390d70f361e7488987c10bda46522a8c51d00f60ccc509816f033a15426a3c63919a534be199826e9a4f06749744597867a01ec69387c10f3a1ea486b94270b2d349eb13913b033a0a7c6f98f47021e4c4a489c7a525d10c5e2938cb282b70cbc480822f1eda244c0ad8c3b0d3e0c8c918848916ba418c18b4d25865e191c1178f6d1226056c8268489202e418c8b44d238c92294c69992a29a33068486742d785ae51a43d185a5198b200498d4c2f821e4b225b9c6e5154b5ebc6694a3f99a600f45f089f18c7207d492549cba35e35ca48ec7290ae614642ba819d21b61af436d9661079638c42378c2d2ec211bcbd78bec90d341f4618461789b2289a2f9c4bb206a21743fd880b21c24c5c85145cf8a4a21a4a4b44ff952e125455f44fd890240f215dd267057605c223dc6af123a504a22ac4e70a7d10f626d861686ef1cb437e83770af10e362ed848f0af10e0ea368740816f31f49db8c7e807b02dcaeb81fd0626191492d803d0c260ca450b82330592514c22a8347071a10f4178838303fa5d6a21ece7528e50e3605b838b8c1634120dec1fd008a353a05bc03d2bae496c0fe861327f20114704403d88aa285c11882c9127e575ca3983470652496c05b81bd007a1bcc37591eb27b607f432a8d7306260e2c1ca950309f90e2e94b80d1818e11a201ed5d70d8616240de860b016e00f4b478455142e08cc164893f28e60d1c19486a701ca07f41898645233e40a4b8c853f1fce39d4b1a85c7071a0e2c096809501a25f1421e83c908d653644bf8aa51cf510f601183a529510e2e8cf864501ca046c1c58d73004601c4a1980148717565c03b919908d506f692d968f007a331405b85890d86115416495d728e606f437686eb0d4e0e2c073919901f2054423597b3008a338a1c5d4730592162436181bd0dd61a9c396925b2d1e00f46628a17043e575c1a3838b202215ec1c681fd28da1ba43cc881b008a3dfca9d967c871751cc16485890d861bac35380e5016e1bb48f5872d007a5a3c22a8a17046624fc194925b023635cc0d9817100e201a40608023071e0e9426f8417203506f601e85890d86115450b82c92bae51cc1a3832924b64f6c0de85e91af20e2c353935901ca1884ad5906b0bb90e2e92d95d7008a07f467541bd86520d1ca3995d727b602dc01e85890d860b2492d81bd282a5c3481982fb0d4e1bccb5a91eb0b8e34ba0dec329068e51ccaeb93db016e1624164893f037a19148cf93472a0601c42ed8efe837b5a3c92d803d142e087caeb81bc816f00f4b4786c3142e08c410f82c9127e575ca3983470652496c31180b707164f6c05681fd280235c418985e903790e2ea3982c90b121b0c37586a701ca4dcc01e84c2837b3314bd98045024e2e4c5bf8b732aee2e32093c2a5209102de50b968f0c4600f42c486c308aa08cc16495d728e60d1c1948095013202dc37586a726e60eb48198bb1036641e400a40b7942e18a4a3983470652496c37f81fd024e45bc05b412781320ca408f950303664a5c0638171286603ecb018e12816f07f404a970d016e182c0938d531a9a351c68c87031c29049e05b8139024e1b8489090eb1a45049e0fa9411193902de0fe96b5016d00f62c486c30592575ca39925b2b5200f421885070d4e07f450196b501f202de68c804583ea5d6201ec6c328e604a4093843d29720b2449f8a17046630bcad4857b0d2e12dc2c484550462575c1a3832924b60c0407c80932c6a00f4376872d07160e348f584df0bb20114b5a969d2d224d7a022cf311e5e3c347938f1d008a3cac23d80b6807b162404980f90dfe40a431b862103fa280cb5a84ff0106173c14881bd007a0f2cb2a89f08b9f06e426f8daa89ff0e5415a80c7257615e426f8d2b21aa37bc2e78a2a887b51cc09386c305921624ad48455142e08c449f95d7068e0ca492d85090d4e1bcc37581fd23d65a0c07c84fd072a4a5c2f9846914065ad468c8d251a4e35dcbac843d2b8913f607c86f3168e230c2348a0309cb5ad46704455a8e60b2422a84f909fa13fc27286c30b1241d2272c6f52bae1154ad489cb0a260ca4377894d24b6184c9fc81fd01f2280cb5a8f171a624264bac44558dde0d1c194947308aa053c1ca95d70df21bd4857916111664abc92d8155023e05649ed82c903fa27d418984e5147e1b0c2c4968f0d4e331425b83ad23d6460c2e394b8a307496c0fe834706521bbc1c9947327b656ac17385d908320ecc8c1897f2d6e3aa28c1d2c5231128fea3986ef068e0ca40a7839522c2496c309918288ab0ca41a394732bae1bbc9ed86f50df2285c11882c9127e496c4e59011282a04b4b8690330012007c84996c50d365d741c482b522c2031cb9c8225086e146422a84df1c62105c6f78a3eaebb0ca41a394732bae1bbc9ed812d0dea0b2449f90330012007c8498a170466514c8fb925b2eb7184c50c53db8f724f6abacc1ef1725484e9099232aac718f4ab1502f8dd240bc36450c9a192435aafdc1a52bf55d5e07797952e871e743fd9742aeab0bf4b2c4ff19fe21c22853c7fb0f3a429c3f5574f8652554aba4c0eb034259a2ba1c2d50d1e52baaa9c2c92aa6))) (q (ReplayFast.packedGroup 6 0xbe41998163237e354c255912f09c235ec808c2e10db228626bdce2f1b0e37ec8bd875d8e861d749168e269aa735242f3965f0a2614cc2868bab0e4a1c7480f833312a622542f3965f09064bd42998513266612bc30b8db48bcf179c80886128bcf4d6c36092f50bce19646a9497d949a03bc5bf45e7a02225f42b7935b0a661c94a2e9149112a144c0dd85a1018602f42f386290e9236d22f3c5330e4a517428991490b4235ec9ad86c112fa225497a86f7066a5ca49b9862904d6179cadc84e0a0231b046a4897d0ade5ea49ad85330e4a51748a4889525ea144c35484d9275e364c32c95a50bce354c46b88c31af6168435386290c3e1304a15900f07964092807c6d922b24adc13583348fdb052c922406180c218ec2ff8493077a4ce422686850fda2094aa1494b8342252a7f0d3e7028d3dfe19783d486c310e41b04f31a97a0d7416489c101c22ea24b3c2a912cd3b9e7738523248d3cbe37492690f9212441b9819d216d3cae17e8f299aae5a3c39183532dba2a24b064f278a325d3278ed5370dd1384e078945e9b0308546c04dbd8d6653fa6d1c6431051351e1a593a2992f07d40f78b94992b07d47094c9195025f02403c0451f491d0637b86990649135e6b9894681971ad429284b90dc2516c463955d10de1d0442181770172201c23a82870196135a643c3fd1b450d262839032834f069c7f08558844f0ca4113834906452ffe25490bc858b45846a340cd897636f2025c639192a012c64b870f190d012e64a863919220334643804b01ce4d7c1628ac529423272162cf81240207a442e87a9185d033664a822f0c7232441628c9d0d5a480443387c917fe03348078f1c97ff4d7ca23803d059207a485c8bfe9e3b18e46488c95045e284c998819d053e0dcc01e8bfe858b52849028ac501ce4d7c41f92011566217425d87fb10160b142624c978c72012c073935f1922325415f8639192e07a416987a510ce1b3630586cc992f284c0ce851d06664c346178f470f561ea414f885f0f820dcc3658bff0d5630a264ac6390c7a527ca508b7c985f1474199807b185e0332648c63b0c7253dca314c8794be52845e24bff980252845394b0d8c8e18ca54dc07504e1269e28c942a926b24d472640a199222c344d38a9b05fa4ca40504a9b961a2ffc54d8c378c02321a5bdc6e12f5d269e61b8607134e2ffc5868c8715375ebc3708c96934f2a6c5bd8b0d134e0bf492d94ad22da5eba643c63905525ebcab386851e5902864d38b0d05fa2a6c5bd94ad014232425e1c33d20712c366488639192a5a446484a9b95362ffc01e8df317852a6e78e8df317863c9c79486e10dc6325c643835d1a6e53cc54d864b2a0a2c32794c63d2f423242793c60119213c7664a860b298232426f9c63d192707bc925447b8c7207d4bd08689204102866498c970c7219342f5970116f6028464a90e729f6084c23d40a1865e07d43958c9305fa02826dacf1d1be636d44e78d7c9e3b07d46f94e1383de29226f9d55505660bfc7174db58c1635f26d8c601166135f6aca81fd008a0acc17f8f9c9ac71a24a7e4d53915a35262998953053636b26a3c727056a0d54ae84cd986a60e52669c7271e51313637d86ed189a59e2666c097051e5b522a3c5470a7d330e01a83d2881311fc2044cb38ec2043264fd1a30b8a107a63eca9b034628aa62ec5eb1ac52f86359950097531b04bc2943a8dbf01ec84d8be1086219249e9817b0c621a8435186950d3608a46da86df17523e0a32fc6490cbe164c96f81b3035a1a54ad293d2985f05bc10f921498471a549e94af9857e1b346be912d15f2219a188d0d70f36444c15f8333019a3d1c10f829f06220914087819d1be52f8609084c11b692e5eac882d296e7191c199827504de01d4ab84b3583fa0acc7d04abb856607f47ce4a3f95765142469c98300025f1a36fc51d273a1b7c284456381c652ea18bc317166a327c2b18b7317c2334c51f86392a565344a2f83b3077e234c62e96e500be051408797ea947f334c6668b9719b2308c51f8c7c98472e5c66c86e1062e2cd464f863f10521ff40804b978ac62dcc3878be0954b0cdc087938a947f158c3248c9f062e2cd45b98be1147e308c117883f19860b241b8924d102630ba2b1c317166a2e5c64f952b064e0c3466943278d0e1a24976431796e62f8418b8aa50ac6330c25f81230a2e32cc63e8b9719a6333419681f71e3a0cdc46783270842234cb8995571a9220ea2b1c317199a32cc63e8495154a28fc6118b97054e334c31c856299672dcc5f08317154a28fc6118b97054e334c31c832d0e22330cae486e31676417c374821f066e1e94a514aa596e62f8455286e319862b1e09197ea8ac71b8c9fc926887e736c47cc8630862f351c5b98be107e60cdc1968ac719b20b24190810f0ac6330c371886d2176532418b84ec958f0fcc2b18cc316e62f841968725196612f4a76945d021e147c276880d0ffa327c9c78ac68ac70cdc5b981d117c10fce51f8c230a362dcc5f0832d1c26330c0918563121a2e5c6a98c7d0c7621d40ce93ad2e2a039c1f990c70d06147c299884319b1158e5b98be10dc2158c66c4f1d96e62f8451f8c23172e243437094ed19b1384e3718a3f1846354c63e8cd30c7e35c6154905e9aa728fc611890d172e351c43a905f0dd2067414f87a51426) (q (ReplayFast.packedGroup 6 0x199633189950dc231e4a3a9071103e53740658c628cc7149437086630cc9160e1fa864d272200bc63044878fda052c69d444794be01845bd8a6487b71aecadd40f7905603dc4b1882b01ee56f45308a5f0b0229440308a65109218e43268f2d05521f9207bca5f01ee2bd40308a650dc221241ed81f70c82421c1df8a5687b717bc41540f794aa2bd452f83bd0c7e018453286e11092214ca6f84470c8e28ea030c0610c3e297c012954b2f5d018652f8a5714b2121c511863900c2552cbb788c680c32124415806114ae160c52a863914b212e42438a2301ee5dbc698913280c3297c41580610c1e29841ed8a572eca29621edc82b00c2183c5308487144629541ed954b254a03dcbb78d2a87b707d476640618c7220ac39186b910922bd40308a552a8a191457a882b2a960e6428a8a592bc229841ed8d690db2356a030caf50c72121c5118849077a018451d8647088e214c22d8a56890f29642438a61105621244478a55078a5b0c5288a5f1476527c15381f71345223e2438a6114ae5d9452f44878a9620ac39188490b12194c4478a5f0a3e295c9a18af5090e4f4c2c18a549093180452f482b94c65bb452f47bd855259122f9ca5f14c629643588a5709721b2c42e87fb2726581c5118a550c16530451d833300f619242f9888d14b6009430f45fb8bd637c442495628bdf17bc28c86a90e525d3431c8af50b0a24dc1ce8a51144a1b9415f892114d517be0fa8af50bfe527c2f785a7077e290a2f7c5ef149607d4a4f8835104a17ec70f8a4e8bf71e9488b8a3b0f92363c19b834d223a28f22f7c1f515ea17fca4f87290b0217bc41588350f7a1e9452285fb222e36543258a3b2b86293a62cc1f505b25bbc66287a298af07f4bf28b3498a3417c92586e9053e07a43d8963d04d92bd657a81ce8a8f10c42a3922e98974d7c1fa83bd077e1e34581c0eb1605310e19983d4987f5bec1b7484589325ab2024c4bd0a4e21149db887f105a202c02492809873325492540a58dda029499044cb8c1a132a1abc69706ad1fb60c387ec927f24fc6484a9b86662a6a616c0ed1a312fb6323971a95fb1a6c57e48a78e5a229a5f4c025187d2f66060927a8b1b16347f244d589aa1c42092c01d02492ebe0c8973e8cab19548d6492f8d6a24ba38fc6fb0e3d2dbe3718f3896cb17ac7a64afd8d2a598a541c63d24450f962c783e494bb16247ff4973807625ca453c09517d120f607884bb0222567c4538e5e8eb719246da46c989b221c2120c23f0482538a237c0eb29a50d1e31d902e86735d2c0f793f0839f073c5f6834718b2496c5d782bf187211bc19c90c7273e4c0c3ad8c2c86730ce461c43478d920d1c5d746c998b61ab430586c710ba1ea4af590e5259a07a407386c91b4d1d6e9318c4a8d934c0c6178c2c839f073c62d8c510d924c0c616875b175e0cf42a88afd0346369c44e475b98b60b2441f95bf249a312c19b810f2b36310a364cc5108de1b24164886f107a20443ad81a315fa074479f8c4b021e451c621475b88de5d82364cbaf12ce316a0e7cc5b08de073c3f586c914ba1f043ad8bae839f18dc9818c2d039e2ebc1a3832b134e31620e7cc2d2606316c19e855115fa073c5414a5d98b611bc41487eb0dd242d43e087b10d922ebc15f833d26ae58e486b890d15fa043c07397cb16c91b26364883d866e11bc6b846c995060b242378a5d1886520461c434798b60b2423786ad0c160d1c52e86c8868f316c30586ad0d8e216c81b846f066e0d1c41e936517da192c62b890d128e2d9252ec9012605056e0ad8d248aff0bf4a5644478c761cf43f788312a860ef42bf8446924704444919254941f4154adf40cd8ff6202c06649ed8e1e187a2fdc6b70bf64f323c3c6452152030484d45298c7256620e9c6e30dd21ec4bbf963924aa14a40e98786856f1bc437782b68f2718f4437413d8f2619040fb82a7049e420c16c813d2ac9254e82a8f8e912b1d5c89a80c72392283ca5f475d8eae46ea3a5c2a503de4494a7e461f8c3e02840778a5c8c3f2f642f3d72d0d0a5eba2f0d47f0d1252022d0c4b927fd155e31d968a8a6738bc36c8e3a875f0aa4b45439d8c0e0c0e0fa82a9043a40643c142bb81e20282124c7d90141018e2ff935e804b00942998725111d009629982bb2876179c2ab84d925ea144c35c86a926b6597c6c983030bb60e741d786d9004a1bec16d82e10d4e141c319874b1431009615d85e70aae136428985332cbe009497a806328760c0c9ad926f0e4a50ac124861f26c216821d7c2bb0bce155c26c89ec873b4d8428982bb26b614cc2f3965f00c6143430f942b0c522dbc26086a5004a4bd4937855709b250ec18180ad0182059c6c986a90d72024c2ed93af112a0cd4807823704d64adc1ce43038322178493642bb8bce597c2ab92f522921b046a483af09c1054e7588ef480c714cc289847d09060c0a012c0f9004a1a7434986b916de054c44a87250a260f546da40258bce597c289853325ea35244a980250a122dbc29a8153075e187c17c942b0bea184468240258bce597c4a984831a9214cc392871d026a155c289962525ea1a5c6a98153032205449d383af14fe176c05680af0c421d2427082bb225e00948088e2f1b0e37ec0d5875d00c5354e39286970bce597c4a985330e3a04d428996250aae225428686290c3e) (ReplayFast.packedGroup 6 0x11bc91489b488df18f448a4329828a287437089b500a2013c91992290ed6444c4d28943107e265431f8a04828b01440278c8b028a0ca44a189a50f5e1dcc23788e70cbf48cc4da446f8652250c4d287ad0fde05a402780530a2e281490789150cbe49444ca43298e4e0ca41a6975f13a211bc473812329ca1c5419186290e3511be028804f136a03c4a279232828b051411b8c7d1a4a11bc07c925b00a65dbc17e96dd1a6a3c62698c5c72c1911be0a28c7d1a4a014402789a50f5e1dcc919846f1151349668c8d1fa4b6232a68cc9a5057e1eac85a94fc828b11240a24cc591a2498c46241458d521c9c02688f3028a15fc462414580a2013c68c8145198a1dba68cc0eb01e222a2662c7fd216a013416a868f098e15fc47c4c91a1c224c2645c04d13ee322c2bf8902991731f446f81ef00a2013c05080f1246652143b74c7d8d521c9c1988c7788924e9a62dc6c51b69313e5b9822900de14f4a324c318666145c5b991b5116d2dbe33995a10a9d298e9258a6301de2f225a8c34f1f752c1e28a8592937314644dc4af3a1ae111a04ec05b00ba027404f87e095ab031c2568649289929f60038a7c9527454413a4a858042299253ec01914d529963238591045a2992535c6f904024c52532c62f2f2618ca530c15d15e9297e5798a7c94b71ba486387a5057e0b640f78b4494b300ec20b4a57a6be07c47074a55835a3ef2528cd1f0dfd292e0b092c283ab075479b4a478bee18045604a3bada232540d081389447105c81148419082466a510cd911b0235fa505cd9b042a36624d1c751088d243e1528e0e91c71aa435c97289083122c8d1860f1081223e9258446909f025c8aa484987960f4401a8f20908b4324223480583ea2a423fac565272d0b5e0fa863f07860b5a3f6ce0b1c0619ac6fc47e383fa37bc3f147e58b121714830862c8fc712b457a8a85192a3eb213cc1f504f11f3e84b90f918610f1e1e396568eb3372489745e58bca558a017c5250c9a21144718495272200ba38cc63d0bc11b266e38e7709a2398a331ccb1179a0cf46054457995e1f3c65f436f8d8236b213cc1ef170505fe360832b29da0d74a75945d03264c7438d406da1ae187a020c5fd062d00ae3608519094a0fd421c8725004a152c332802b0d321a8c049806d0e3a1c649be8579175e46e416d829b27f2184c7b48fd11e863fb47fa969b017601042398e11093a09e40bf87f480db00ac28c84a50e4a0dbc73f8457017a0b2c1668645292a01b4a53445780561a8c28c84a50a6e199401288d306de1c9473f91c51bd62f9420b84572f490dbe28c84a50cca00ac34c86a301260af426c856127f2184c1b782ff05b6164cba7908b1cfa19147e28b6a86df3c943f19429153e274c9af402b8a32129433186fb1c861bdc3328725004a00ac364892909b24c3c9be85e9033a0e1429b930907661fb458887592d36572c54f935f0c724f643f28835066e1f241b78ae88fdb146437d8e43176606d41b1971c8eb300ac3648663261e0e1428c84a50df6136498483c926fa14dc39286f71c861994012875916225a6cae587e50e2e0d7419a817b040216c23f2cd3705f61894049402b8e4a198c37b972927f2184c3f287ed076636bcb5a8a9f26be012c01547ed894a58423f2c6f70df60ccc8578db48cc7198ca8847e383fa3d0c7c88fa51e4a042464a46638cc61a769fc86131a09199639285392a4a35b2331c6a92a21173e1548a728b63505c6ce45838b8a466c949449f851e5be2228d3d1222110b6372879284fb12543de827d109d10162028a21147a068c523440595aa2d4456543d798fa29aa1c1c3bf25650a06077945e84970f0c84441cfa22e187a092c5250dc216cc3328583026a0e0c0e7824b121e049434e881f29ba1f9456041258c8a1c04370854b0a2a10c424f8b0707660f243508a5d245e04948939263183a300c31c95388497243c1c181cf0c1e1aec2c18645235e162409a83010dc20a04218842d2f4e543469a90ab0c96087c2f184050806525c36d85b110fe1cac02f879120e251f45a9955504950a061c181cf0c1e1aec2c482810222282c88f880d0c9620142ee83d725190a0630785250dc24c9c608828114dd073e37097af0706198c3f686bb0b0619542c487010a9614fc32283010a4a073c24c87e30b9e153c19e864b103e082493f862d08ce202c846938d2892282c60882fd2e1e11447f547ed8cca1a7440f94dd0fca32f40e78c9909323b9a3f2c3150c722dbc0658c8a8d3b1994370880b20e2282c65e466387061aa42c18645026a0c04380854b0a2a10c43318b070d421a8c34d922f21da41b482346638862145435486450b12195435d95b30d4a411c25997c529890e0e2c186450cca198c380854b062e16241c187e50a2a10c4bd395b30c961a5c34e86a5208e12442e747e58cc614943f2881f29ba2b0c31c8b6f218a313a1c1c5830cca198c18b81350a4a1ad437083830fca207ca6e97af15851f9633186e1101641c45058cbe870719148d797a7085a192c1c146658c9a556c9c88845110a208ca6e802f1539160e33287e50b061fb429286e1111e06849e5884918ed223e54988498c1e4c9a3f6c6e10fda1c245fa9071103e537453447ed8dc221fc44390710f925ddc5fa47e58dc21f94bd781ce8fcb149437084990a9e207c3ce90712d41)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18ac0be408d810e43b404c86a90a2e310c323812100920ccc026804f011a57c421a817d045a18a401181c323be00e461880c704b61aec23386a705ba361a12dc6471bd6374412d41c3886a012428b864702fa18a404c86a918860ccc0278e4f2d9617b4ab5915f038637acb51825b82a61b4c20b861483871aa435d84670d4e0b7476a8ed70cd63b220bec33304e609c489796ca811b01242838055009e362a045c95913aa0cf449840878242047428b80490666070c0b8912f0c8e09d45f682b880930ccc35480870e4631dc024807b0116014402981d3011a262c0be8932811b014402a86e3011a47ea0e9c05100a6261c0be892a811b204c3d88811134a5354493408b8092014402a893913ba26943d7881123f626aa044c9a5123d021e03d8237010e0224045808d00a2096c18780490d5625840e9898c8d57014402a804f00a6226c3f489cd114a253a187c9fd061e266a024c0492fd5097629389c284b7012403d85170d561fc403d805100a62b1c3a0825d0e123d747b5825b04aa0a4cb278b728e13014402984951336249c92a87b1110e1c244c4425d80f6097424a866993360cf4493425d86661aa4028805500a63dc47ae825d04aa18a49d38f631ef619a47b386d51ef11fc64a092b12c6d1d060288053129e247c31d92248d5701ec4c6863b158e27f4370896100a2014c92b861e80931fc4376872300921aac08e812100de01d452e862d0c6608b400088b68d571fc4391807b046e014402a804f00a61aac3a0889b0fd227344a7899b114b249c4c590bf24a9226e02880532226226c4ad89e924aa24ca44dd1132176014402a8053247a13c490189488e83021c044808b011a01444b0898d13fa074e4ec861f0c76074a355c0490fe21c8c3768075023e0f9652e9528861f014402a804f13d227544e6921b228d01261f287f10e460f8c03a86a90092141c45b86bd03b1012635587f10e460f9403d8055009e3f1c452804924e2266a024c0510092259449c89dd13920cf4acd4049a0c2096c4a086ed0d52014c02483150d761624a6687d71136183c20c404983d21acc02880530e820124292894f061e249a452c06f00ea013408d811f09ae1cfc8c595be80930154027858126760f0c4cf804913411aae3f8872307ca096c1f186ed00de01d403d82370d52021c044808b011a01340288961131a27f429489ef0d5627640e9861f0236135c18a804913851aae4b0805100a6536c0918507116e4fec30f81d90c961aac93543e58fe21c8c376807b009a0144029811507ca25842b1c9fd0a52187c3709256822b01bc03a807b158e046c08f822f022a135c5428a5d28090f9602687f10e460f8c376807500f622942b1872312821bb41f283a108321b4c20b48a58fe21c8c1f189410dda052c19988a50042007c2c78435074e43d445886291182463c30a88fc91834fcc36a86d31c8d22c689a8f88914b01343f8872307c61bb403a807b0ac7158c7c488a5116e1d5c21b48a580de01ec532817b023a10cc4e590628ac7052c0ac807506661aa4116862b004641042b1489b89ba38b23f8c1590d52310a3d6c4490dfd091e88182468e8327244988989133e0f0c48d4247828a091c452424d809e014c5414247865a091c196824c848f1d0407785ad048e23b23a0c04f00a6228444b889b134a1eb40b48a82849b014402988f92c3a24aa123c04f00a603bc12685ad127105160a282470e8222a445888d501d616b43f847418e822304458889091831d0407785ad1a3e22c619888a5889257fa3a0c4bf0ede42d43fe80f124b912fe028804f2465091e1238915009e014c4da8a05097e1e5c9074247848e239c0a2872d009e014c1978647136a12fc3d789a5128608bc45291050e82342c0948df701e2346a452c8e700a2015402789e30f9b47ec4098775246512fe12388e700a2013c3b99232848f0514026805100a6091c25f95d5140a1a5431c87cd244a250a3e6cf3b09e7191c1179318897f245450280532ce9091e0a284bf1286091caea86991201091e25f8943028a379c14f81b70e5a014402a804f00a624540f782470f2a1e3c34782bd21765f047d4828913c6474c9a584f2897f014c02893cf03ea2812194d1fb136905160a28329097e23041948145097e278c4da85ab81de48d225fc5ab0f9a12fc40987b1134a1fc692d892a8f9b015402891fb10261ec440787ef101a1ff491a872b0d52013c3e680f1134a226c44888b3139a22922d5c5ab137d16b692789a48b5722c44d093a124b624ca25fc05100aa47ec815899e865305144fb89d9138612f4028805509e2204c3d889a524b6187a0a2c1450652496c39586a9097e252437085ab125601440279229089223cc46545ab8c7a18ec4769263124d12fe39586a9097e11244798051009e014c4d287ad0f5e1fbc3b9923311be4944912863d198912fe05089a50f5a1fbc92889a522261b940288053130e489449e92630c7a242a0a9c315009e014c0a985ad1d563ab431485ab1d65054e18a84bf009e014c762862902a516b602785ad0b5e3ba43148eba897f015402791931d5d0ca619488e7028a28744fb86e1009a251c25f812309aa265492887f10f2624541178b67249a442c0198a1a928f28140a28943134a444c4b58a1c8e2b1fc491f446f928e0c52194c145143a1b84028804f0652) (ReplayFast.packedGroup 6 0x1b64459970720c24e040a941e3809207f4043832d05920c7c024815701be0b84192811f0d7a1aa402681e703c626c40119373089218ca0f1c087065a0b2418f804902ae037c1718325009e014c6c1805500a605640a580771c56003435490612e2e112437f86d70daa10743f140df85920cb4192964d0d7a1aa402a804f00a63efc75b93731f32052c7e181e31f2e079403b971701bd07960298f9700aa3efc0278eb70116037e06f81ef1205078e02980551f7e013c75b80330116037c4fe825d13b1070e07780a082af021c0918049065a1aa435e82c903a2055c19282e104663ed40ff86a900a2015402781990daa4e9c159862310c1066650c81991441055e164832d009a014402a804f0a2e3ea4091835b06b23d9474883250866230c119862b2e2a30ca093c04911e2021c02981ef02ae256c371863d024d055e16494f309aa3ed44bb894f01ce1b849f88da2810f055c043804900a2014c0e181e324aa0cf43d487c106da589c1518903034a225a0f1c05100a6587448c41c38092187c476804f00a6111c0d282a303de569c89e41998512452a0abc04911e2346448f40df9c523f02046c897054e2282045c45324cd021e043808b011a4a4c314805100a6374a046c08b010e01240288053011a442c06f81571e9202f4b248be482af014c0288f5700a2014c1598f5506d60a9447840df810e0124045808d0e2e014c0288f5f01be112431740df80a2014c2c48591062a37ac7ac85b52c563d42046d52f0d721aa43148d3703325ac49d5408b810e1ae402486a9011618a49498d372e064eaa045c087011a5b7c35c86a9009e014ca1d9293032214b475b82db0c4a1a9a043c72300921aa4043808b01be0124028805500a63d6c1498157089207920abc05500a2014c7ad804901be42b40f18d351ea6194c7b28f73062a1c8c35c86a900a20154b9486d91ede16bc7ba40df8092021c028805500a634dc06f8f5b1a6a502431086271ea6075c4648f4f04263d8206fc049010e023639186a90117055c0ac87ac810f1ae43548055009e014c75e8e95010e50ec69b87790c42189cbf440878e461ae4027805500a63af474a86a9215a4eac0f197031dda5a1c769972905c63b8c1598e8709a22d3476540498d52015402780530092021c06f822b011a3af474a808b28764a4cb178baf01ca1c4a045c1c30092023474a804f00aa014c75e80df01163b6cb0a8bee81170154046804f0092022c778808701be08ac1398eec811701240278055011a037c74a916b1db6070c04381331d0e08ac776808b09a23b8c77591f11dbe0f8c187907687c7013c02a80532e6e3af2187c04f00aa014c75e85d90b8a3abc777859b1d4a4a5410b8eca8387021c06f8049011a08ac3bf804f00aa02ac74a81331d0e3bb4a1b8edb038612342218ee2838701540278eed04e63bc2046c0df010e1aa404680ab015254bc2448367061e070c93e852d0c5652ea046c22b01be021c02486a9011a442c18783e30d725b0ca1d8baf2e0d0f8e199910b07c6013c029916b1d7211f49989135086d11f6029804f221604cc7418ec320c23aec221c4d1011510de87a801f01ae44c4509843687c70a3c3a4430f8092442c11580df06664a4c18791430e910c3e027804900a63b1c11592931d86037c04382731d71023635e822b01be021c31492930d52023466e81c324fa14b4bb541c384564a4c06f8087009201440278e991d3609cc749408d8456037c314929300920ccc028804f011a1474b25830f1d323a6c0b78e930e06039c0e1430f866608240bd8049009a061c08c8015004600dc236408d84564a4c06f808700921aa4027906126f610dcb83801f061e04ccb1783e3011611f47448ee51dc2133c221808d12c1110e02a889b103a153c355899b13d2110c1bd447d8116013c1398ee909a23a2a1f1c04f1dba3b6474284d11386275429189be861f08ac94980df010e0124028804f1d323a6c1398e9305b63a42139c703011627f429089e88457021c0248051009e014c115819303323a5474786291a6e14fa115c08701be0124abf822a84b70b6c69b422ba0fe1aa474a90f524fa1de400e86a70a82013c02a80ab091e122c2c482730629037e02480df00a2013c029811b2421037e0248051009e014c908825b0d5222cc024804f00a6037c18d8eb70dae3b0206fc22b04b6037c1189331051e3db206fc11f0092096c19986a91166191406f8f7725464ddc01c80a481bf013408f8d2301be14742278ad522cd037e322804d01be3bfa12dc08700921aa4187825b0d7254bcb83822f0ac60c64885425b861e096c04380490d52013c02983e30bda08bc8858ec3175e11f435e970688fb01240278d7700a611f4afc8ebf1d3a153405080ef116917b60248087061e158eb7f8f6d0c4a5aea1f1c051009e014c1f19210861f0124027805500a608bc75e4273a3ce0844757425b810e0124b7f8a850fa9021e5638086838716b44a44087810e01240e1811d02421924199804d00aa013c029843121361b7c77f8ebd052a2d1c2ed822d1a4609d4991942e838710c474a408786661aa4043872318ed021e28b80490666014402780530e82070c043816d1d1e592c74986691d2a0144027849508664e5c74b41c380a2014c2b1408d93fa0cf430f40878c8e048428b8049010e43b404686a12be2)) (q (ReplayFast.packedGroup 6 0x24e2026c08911e218f40278053009a21743c8910881130224024870f2b7e25dc19b90390c9619342374089809a21743d48088809b012430586c70d622562024c04d01ee051402680490ede1ff44aa939312b101360468049009a01440278127112d02360f782a7009e014c06f4049809a01240a2804f00a62314466808d03de037e3ca868924f102360248145119a013415188c4810f1c8c0bf404d80a2015406f876b2176444c046804d010e2694387893281bf021c0248051009e03dc06f88dd2466268207bc049028a014402780f71199037e0248051009e037c0a184bf033e22a206fc8d50b562242046d1fb09e212f44cf404d810e01240288055009e01344f488eb0f9a26ea026c0df009a023404380a113b2014402a804f0f9901360468087028a014402a804f009a256c3e6814512a9013604680871f8e01340a5899f009a052c028805500a647ec25d88132176248c3ba81252f5604fa026c04d0c8e1ca40438051009e26840a88519131618ec9144151810e0134354923b126603c42d6414b80a2015425e804f00a6248cacd911f10120cdc325819f1eda111a09fc051009e48cc323804d134e261a092c32b1261023602480df11be021c02488dd024a2044046412580a2015468788da811b01240268647010e237402880550f5e023419589a711a2235440c88e081bf021c024814500a2015406f88cd11d6237491e88130f921ec404682c912020cdc869889081bf0514043805100aa013c06f89e912ee068c40484bd13a9037e043814501be48243b587730f8e226c0d18c3e81bf021c0a2805100aa013c4ad923d10261dd407b408781be04fc0a289770296021c4fe92090ede26ec3fe80f121c22752043c12501be25241958087009904fe092802513da052c0928145027e247c495920901e21dbc3fe8c90827f112402687230d520cac09f414b824a037c02686a9009223ac46587230656112409fd23b29da13e4a2e412580921b9409289a50f62235437489a50f561ff4024805100a64f3c46d90a30b3a2382092c12500a2013c09f802502a2028209fc0df00a2013c0a889ba824b0494904876b22262692092c049028a0144027813f1199037e024814501be052c4668157107e247c092895882af052c0a280df0dc2253c38a925082a3484c4d2414b80a2014c06f814b24121dac88992550ee21fbc3ba86e100aa013c4e68733131e20fc49c414b81be1b840248055009e052c41f927111a1052e02480df1196023446d87b10fa1037e323804d0d5201240a28051009e037c46689610e52144c91d891f027f26943d7877301ef48cc4aa40df8c8e1b8402680df065620fc07b898d13de18fc02a804f10a61fbc22583c3014103de289942a81bf0124028804f01be232c30f80f7024f067c075813f0ee61f1c9e340df80a2014c92a87a90f820cf488e408d8092051402880531196495446640878a261124a15404d809a05144b8804911ce013c0298087122a18f4541879702d21dcc90489f7004a3ad450e4087810e18e45024087809a015402780870ee21dac3ba87ef22261ba44d286e11286287441f8025132a27344fb40878092239c028804f0cbd01364f189b50092239c028804f2466014402a876b21760ca2024c04900aa0144046878f2176013419489e2809b02340b48049009a24540438025143a1b8431e8852811b01240268915028a09344b8404d81be2b1c024804d132a015402789e3011a203c3f78a050c7e112c1e189b4809b037c02481352f62021c0a2897100f6281402689e3011a203440788250e7a5bfc0f486391c6a56248868314809b01ec02681232166380474a910b035e10a48e740df809204d4bd88087028a25c40268055009e250c4d287af102202344f18025143a0cf406f899500f610c436f8edb22d63a5206fc9a522261b94bd5408d8092014402a8328810f01244fb808d13c6037c40987b1010e26944a14087809227dc04689e30dc6021c48a80df102221bc22481352f62013c02982c9024e2874291822f2b7e28141f9863f1d8601ec4ca41278092021c387891481bf01448a389d0811b01240438915011a2b1c4a1408d828a01244b88087122a014402986e5134a16b49e787a92226039c0f487c1117e5eac4ca40878092021c4f186e3028a49e44b840878092014402980872c3a250a043c049028a25c438894f303a2265450e83370c861b849454049828a091c0ab80870d521af416480df03ca01249b981e68093037c043822b063611240938049065a1aa402a804f011a3b4c76d814b1d42053c37f86d71dd5052e02a804f03c5023606f808704560c6c22481510462055c0938049065a1aa402a815902961bfc39182b71f8e02347f18f8b06d63f2a046c04f0dae1b548a7808d1bde0b9c0cc408d80a6225c64a808d293e4122115c05100aa376c0f286a9010e0b2435e937302ae037c0f3c62b104107962248151010e0b2435e815700921aa408f805100aa54b4377851d03ca5c1c6ed41e5823e002404c95f926ea059a0a9c6bd2aa50546024808701be055c0a9812700aa013c0a88e950636586476d8ea103c70dac1598eca82a3014402a81511bb5054e04380df05921af40ab86a926e618aca5e80d90985037e04382c90d7a055c024832d0d52013c029832528b20c7c06f82e103c61b3cbe98ec10dae) (q (ReplayFast.packedGroup 6 0x18e405d867501ef03dc42340bb88e60614359864d0bd618e44a8827b017615043dd83430c561e8432085bb107203de41680f68c83084c88b462b8d6619342f58581106220dc9fb8e348c470cb48fa447d83ee11f2310cb9d057e274a2fec5f1184e17ce0ab8b9c8be32ba42f38c008bdb18e460045b58e3a30f490545af86ca34a45d442858d860d74142415d82ba15b472345ad976a504456e45ab8d9a217430587eb260a1b8c11f45a58f7615022d1cb751789032e817867d0d12443a024c04901951676024874c8ac70124af6454f80921d3a001c0490005023e024808e8a8301243aa453380921cd2296c48f0e2e560a27cd7e70c3d13c69dd808889ab0a941548b5889a30224606819f2fa9133e12a8a4a897f14dc46943cf9846253216bc3c303ea18fc16b868d0d1e1694a0d8b08824b18ec24a812486135ebc0fa953c827b32bc5c2863d0dd21f2489e819d10a605a4153813d03ee2c7c9258ce3049e2f3c073805f065a47a45c282a70c7a32a418484d5194a1b8c37487c92a820222184cca9065a2e146348495195e12fc65a83090dc653cc652430983ee0a9c31e92691676243476685e9043e0cdc18b8917079e0c249b78322897f0a9c31e86e10c0249a225ed6ab062d12e661091f3180d122e15293c288fb190497c446f8e0210da230c191032650ea22dc6d902b9114eaf38c6c8897176c5ad4449833e2c5a221c2fd06a60a4a21bc14b024e0efc31c85ff07ea116c96c43f3994a2f5464693a101110d2e07c802a868f3224a378b22824f08fc093834b068d0f8e04b809914cd0d2e1a583e318221c3ca1a8bd1191251bc59183f318da18eca8e43f38c162be21f1c34b0c7217f44c9870f173e273c3e180d303d2039c5e08aff28de2edca0388bf23dd0d2e01e834b0c161b941a6c04b243d0d2e5e885fd03ea412cb478bd282b75bac5014101869a04044bc815a868f08fc15b8127197e11ecbd7831712f25102125c1f504950c5661787a7117d049e11f8127056e36d2093c23f056e08fc18a8b8d197e59d410f8a17024e2f5218ad6ed1716182cb449288856f0adc0a58c37062a328c3ec93a103de2f443878b8a865332f4ade8cb6862b30dc55942b7800a0c3c0028a6f056e56f426c90db18262ff460880ef18910ade15b830f18110ade0a582b7061f0d4c99382fd0c1e0a4a15bd3a10e462e7c0bf8719169d0a4e39186b90e3a2a24a5a924085130a941548b4e84e732dcabd8c6c847f08fc660425d8a6638e2126c32d2bfd091e0779742847f5ebc11ec6850d1207d45cb423b8d1e2232115c63d034655920f3c1e7047a08fc6aa41e79a7e08ec6a041ab9f7206ac11e8f9c83cb182cb5a41e381de24ba0e9c1d31fde3f4a0e9c6671f9906661cc861282b3300460392591805055e4f88c0082a30694050414b9912052c4f88bc0829732240fa86010c72052c9608c8c8297322492d8bfd186e323cbd741458902587a0a1c3310696046c6a3816b02da22f49558dfe827f335c0128cc8824b492c96692e1108e086433b408995862dec564808914ee04942238127857e5a3c4e98316824b022401e8a7682030d341988727163a08bc9808f6d00de0c8c0c995a48113022456140f78be25182044c089156a1b8cbd740df92421a3c89940899586022456480df152a18fc55083c328be5ad4a7981f514c5037e0448ac9004a2af41b48aa107322ab426f83170972160435b80df0be61c3451b81bf01f24a1a06fc6e5057e1ce434890510f36167488b408d81ce30ba044c6e11586023451b813d149a18e4044882b107e2a5441487fd02022a82046c08910560da45638d7c81130cf415f8e33149a022454a8551146e44743e0879d2cde2a82044c63b12cd0156152884a80a7211c3de4051819a4fac40f91fc809f476c444404d8df61184b3f93d502e10126024804d10ba1b32026c051009a0124029870f2402013c3654053809a1ea402486cb0d622694498405180a2014c0f788f880a71f2c3c8813f01ee049a028c04d0f3a40c4024404f8d622752026c7a9024a04fc0278987134a24ac41f804f024a04fc43387c91342202c3ce805100aa01340f482d30d1e13c2027c125027e219c3e4880b0f3a1db40288055009e014c8fd814303d20514044808d24660b64117832b11ba039ca5f807b2662284c8338eb6811307a441f84310f521e74416804905a6022406f868d23c6182c2d1414580aa014440591fb0f521db4027898b134a48cc4938ac711a1050e02a8051101647ec3d480490286280c4c58ac7134a249a0a1c143009b01347f4808c828701341b48431107e022403d8f4706664e745f691c8827f1e44026804f027e050c99788f8828704fc3c8804d009e4cbc47a805500a2202c8fd88ff0f521db402789a5246623b426a88c4827f1e44093c04d009e014c09f41258f2201340278053024a049c09fca831215049e02a8051101626ac8fd84390f5204fc0f48126827f012450189dd158e037a093c0490c161e741698689068d04963e580f7087201243058125137653040e9870f11f10496024860b26a50136024804d0d9903de02a804f0c7e497a044c7a90eda014402789a50111037e4d28938811b202c3d4805100aa037c4d2808c81bf1ea44d2892a811b47ec4994089a466232a026c04d011218e4b488048811321743d489a5007a) (ReplayFast.packedGroup 6 0x182cb22403f8c3e1b34431873d10ba182c4fa87eb0d0a00fc5dc85b52c8900fe366885d105a182cad1803f167916d65a182a7174115060ad86cd10c61cf442e879d0c1602842a086e30dca1a245e0892d176a0b4cb2281e9053e168c2d6c33304de313c7c145418d9a21743f5863b0c72318229dc6390d824d0405084e389322dba0adc15b096a0ccc1f1851b26190f8e3879149004a0f8c5b544b58002316a0adc04b0d9a2174012815b0fd61b8c1a3415b82b6182c366885d0e4a009425a864b26f20d748eb44b580022174431873d0e021fac98f86e3024e0efc33a955902ad056e30586cd10ba1c3c0ad8a0303d21e7488b85ad088318ec065434b827611049bf8a2882b739f43238b6b00e612a40e28001004a1b3443387c910ba1fec30586c5096a0cdc6c7815b09521c9473f834b09c1056e01287250c16000473e8b6b095201cc36086cd10ba1fec43387c90c8e07148a480972a8e0e8425a83370e361c7431486251b1e02644c2827102b61bdc01d809314f646ca25ac3b309c6067491c84b489c70ecc25484b506da0a7ca9344b582ae3f7c262445b89c23fca21ec51928ee129472143918a36310a162c127171a30545938499054e3632130c96f2145080e1e581b988b602ca0d5d2cd17710346b4780d083333ee40d58ea31d91034679580d103324fe41a9820300021c9c1c88d5f03721b047bf8a7d1851080e000832f037307f440341999e56184a068cf2b0c26355c32c92e50fea196c32c92e5031a230c1c283890332080caf180d103725692101c1fd25a24c8c6e4843d0c8e2a4c011803b083d066632d865925ca063446186c1070a0e24393856101a207f496893231b92191c549802300763764b0840d18cb6196479592e5031a230c9fc8385071200047c180451f5e3e6c50c92bd1d9d033619881b3216201c49b1801480c332dc06680a0809f1c74247871a804f37241894001804e0cc406887270d8240541a992e51aae000497981b71bce00f48a4820315ee01849324001804e0cc402780010032001c535930c8003013c01392e5033206b46ab81b30002405406886c515ce19749988613062612c421e932322be107c84e96108333013c0138d5725ca0d4c80a86c10662034439392e71f7a080c5b181931c020c4c6e4912f04c216d2027c6cd10ca208c42e879d25ca147c0138d5706a64054360833101a21c9c932803d0a3a0664986804f1f7a080c030c51d06621ee4162889f00e244fcb6d404f833a154a013d68f0d8a184c02784b509c61b3442e879d10be00f4068870107ea049c01381992d1a545ca4f97490272445a013d2e501a259740cb86c10e4e0d4c61e84390a3e486430586c506d20cbc1ca80f909be01847a28f331f2a09540138ef289c75a3c1a544b58d9a217401e80d10e02013c1fa81270dc611c650181e90f3a1fac1f6d1172f150666b6881ce809f355cb4793950332013c50183ed087b4c8c9c291ab2c210fb6241917c809f0664b4786c50bea013c19793950c920fb41c48d5f2ea210f21f6c04f0c920664197951307da41bc24180c5281611c45ae43ed83325a3c9ca80050d8a4b94434856109c50f3ea55884883330f3c02786590332280c1f692d115ed0fb6027832f0e4e33620ccc659009e191c1e781990e4e0cbc1f68af719b10fb61978019000e29ac72143cf83325a3c9ca80050d8a4a648a4949883331c9c027832f0332080e14796948333120c0278199009e0cbcbdb92ff0969013e9ca860b25ca080c1e783ed009e430c0fe8f9514763ec2296c3a5296512d697283530e4e013c1ca43ed84064e5436283ed001a4ec400243ed800a4e5480a968f07da1b141019498879f080c068809b2cb9080eb479395079e00640038203258e578a1e7d68f2292355c9ca800524ca37043e7865b14fd06661a99149114e02b497f959325bd044e57b82af033101863058ffd1e8a3df4af98fc9019e187c030827f096a044a1a1d3bb1d3d066629c8b5c81a3009436283430c16034428a859309be06646b740d19aae0d4c1a1832f01a24b9429e853b004a1b143938a0326464b4457b8395009e457c26f9023193e288a1a1c03d24ca4b9429e8d57068656943c383b300961b3442e87fb0c161fac98f86e50d0e13145e2434380b2016c7d5421d809648320f8c7272ea5034628b833125ca14f429d81f101a21c9c32392df27be56941aa871a81a34b94068926483e34b9406881f10c8e49920f8d2e50e4e06cc06881f11f7a1c5c28b802511e61a5431696df253e49920f8c2af24c9034628b83310a7a14ec0128727079e10c432290290cb614b455b80ad2a0601c406841838306338a0e0c32b1ace459461a81c106b60c820beccad19062aac0acc0ef0bcd055e60080bb2dda301207bc639139e4bf433f40bb980202ec57485e6817703dc05d8c0302b256f40f88157173a192428e807b08da08bc6e4817c83e32fc405d8c0302b256f405084950c762fec2fe955d180d056607b81590e1e17ca0acc5ed180e1b845f3860d2e4e300207bcc0116960a9430081f12e4a1e0c10e40bb980202ec60380f7180a568c5a586390d9a217438792cd173903de05d8c0701ee192c69b835d0c4103de05d8c070bf618843878b4a817716a438080f70176056207bc6b30c9a220c95340bb8c9a17ac31c80bb01ee19ca05dc64d0bd6)))) (q (q (ReplayFast.packedGroup 6 0x5b2400cc027000e016c00c805722ba4b1a016d24b0c3d009e37a86930d321bdc37586a90de600b4061804301f20114055838906fa294417982f52d6a0a2c8b18107003a009c32a8210808b030c1d44043805a373c3548389020900b6016804319d6011401686a9008633cc17f80b5026e1aa417f81f50d5232bc64d93a1007a2f7205ac6a9008633cc17f8313026e1b3442e87fb007e17a40fa81ef016a5b1c64b80ef115643945c595a90b2904de3548089192a0c4c05ad35519fd010e37a86f72d9a591a016c045028603e42f4829f0d261a643548cf305fe0da41bc82fb1cea3384b5a803f0d9a3854431873d19d233d46768ce702ee0a0c02181372b5e33bc128836119d604e4016823704aa337c02594fb016a19ea0a1c0f90d52139410385e9053e1b3443187850435044637a86f71cea0352082c1b71ab901161c58044815702a405386930d320412022c6930d32011405380a9226a02ac082c38906fa109c17a40ab808a341467986a9231202249fc91350dea1a64375837901565abc08280f90b5a050c2ed86a9011203bc34b939f19fe137c29a83f2820b1aa48c4808901de345444c8d1081571aa48c4808901de1bd434986f70d2e0b9c0c78197020a3f9cab9850b283203e42a08d1302220fca022c6a90b6a1bd437581bd008a0ab405682b90ab240541f493f90bda02ac6ba85bb0af2206a1f4c6f50dd61aa41f4949b09060e34adb45598d52022437a86930d321bdc37586f307120df46af918901de29443af82f4837b1aa404485b50dea1bdc37586f3037a0ab415c85590712357c6a291891b92168a2acc1bd0bea0ab6354828b055a0bfc2ac45f58d5216d437a86f7015a17d48948dc9225e591c27245f58dea1bac3548d4f1a964fe426f83e9071a526a0dec1bd0b6b1aa404a80991b9e0abc2da838b0be7011467545db8d5207d45ee45418d5236c20dec6950d261aa43dc9161056a06f466693f8815702a404c80ab0d2a1bcc2ed85408bdb1a5437996d28b771a5434986990d2e10cc83a45b5a5a22bdc0fe45ad99ca33a4675967b1131168e89780ef14a116560f78b428aff079468a45598d261a648ad41bd8d5206f22a7c6a927f115065d5862c8a770cf443a44b58a4a5d8a028c52300a1110e210864b23d50c5607383148883069412393c887df4f1c83887c087db1f4c12387c0877357a4a9b888684fb3e9c7d1426380de01d4adf82c920aa493479d811f1361097e84088b90b120fba10ec4f30b123cea0aec3330b2d056e6d791791b4900161b480d303ea056c4ab90a509b21854b2186a91bf60014991826304be4234a55815c82b75cac55d40d381a6009464486e3007e326c360827d16fa056c00284d91252436c2f480bb043a4d7c19c421d8c7a0a94371821c850b192cba2415b84fa2df431e82a503fa41ec069802519121b8c01f8c9b0c1a056c28d828501760acc59a8f9d0db23cba142c15b007e326c4d6975482b7183413e81fd20f6034c012803f1936056c0ab90db01f24d7c78a86d91e2d056e3068b7d0c7a0a940fe907b06d2056c1598b350db23e7213ec03f193626b42bf80bb01a62a743878bc51ad60f8c587421d8a363cba0adcc890dc65a7c797851918c1034e54e80a1007e326c391821d01a602ec15495410f8a1f1c39e88230b2a0a146308bc502b637cc5be40d3807e034c64d421d814200fc64d821d0886055a10ecc99153a06941b482a90bee4f1c13e87c918c2056c5be907b03fa0acc31e8d430dd1056e01f8c9b0e1e5b0c5e28d6b161d034e86d87b5061e0012065c1f52a7a5c9a01fc0d3007e056c00096ed019602840ab8b0f193217e435782a92255032eb76803f01960874a378ae2843b1b3442e879d2dda00fc06986e52cde2cbc357821c87331e7418440cb80021b1406541aba15a34d44e040d381a6001430586cd10ba20b43fd81ab07320efc262868b1b890e66000815b02ae028436688651046218c39e885d0c1600fc31c84990a764b342ac835d03462b7a0d5c6cd10ca208c0698005035600040ad803f0142055ca1e8b0e83571b3442e880b0f521e7401f86530b12034c002920501e206ac56b86470e1e0044bcb8ae3043e108488b919503d20cdc50187210732147c8e68346835700fc0008aef02b62ca436688630e7a182ca8d40d3807e0ee450181fd0d9a217401f83b9140607a438780d30dce11c2069c6cd10ba5de406981aa87731b3442e83f50e020e6409386e300961faa11dc05b00ba47120fcc2cf2fd907b630f8529259903de8ca861e807f0004362803f01971c3c6da403f807e000436688670f92218c39e885d0c16032c0ab81ed03f203dc5e241f98f3a445c57d90d683db1b3442e860b0b461b943f590710c7a2df2065c00102b600fc32280cb03d2147490280e7096a0ccc03d96cb1e8d069e30592fa81971b3442e879d0c16073c06586cd10ba1e7488b860b2a2e0b4c199807b047500fe366885d0f3a00fc0f483ed244d034e3058440807f15040ad803f0dca1b3442e87eb2942518a01fc0010c3e00fc1998647262a069c2d6829f0b6a034c4f38bb8834f1b3442f860b034e2bfc95a41a797722edcbc5938681a71b3443387c910ca208c431873d0c1616d45cd892517725e2c33a81a70e760dcc06981ed03f219fc1dc867b08ea0a1c0bb80e90a9d16d636688630e7a) (q (ReplayFast.packedGroup 6 0x2d3c0cd8af5010e0794ade8c1303ee524a103c2070c72066c0f3819f039a2bd404381e5020a1af449481f5051217a41b992bf0f81081e0cd812703ce067c0e681e515ea021c2a592d70bd20ca44848b8a83cf07340f28ad30336049c57a80872b7a2c940828aed0c9a317459141cd83362bd404381e52b7a049c08281cd16462bb459286390d6619340f38ae1067a3f620f3c1e5039a021c0cd8af5024e56f45928b230bd61ca43708111160a25d458541cd820a021c0cd8af50e52049c2a582070652073460883b90c762f440888c6c839b066c10380eb024e1b840e6819f113a079c5e841cd8336049c37081cc840f18e4043819b15ea049c37086bd125217a4b9341e58336049c3708105164e30540cf80eb113a2f5465f81e50c72079e0cf8875154a24120f2ccbf164e066c09386e1171a0c34646419b83ca18640cd810503ce3054646819f0361079e0f28619020a5bdc01f823f0dc254249009665288e0af442e886703d21f240f38603214e5c940ab8bc121722de20f3c1e703c907e6a508c8883cf182ca088c8883af4a749028b0a833704140cd8aed073a2c8a0cdc0f901d636ac0438729020a4a740cd81d703ca067c05d8fdf295e4e844018b9f0f4a0b640f784cb169e04445f941e59616023c59141d7820a112460441b1848e32ca0cdc019020a03e494e8d9f0da21b641fa810d0ec21e7416a82bd1b2e34ec3b3948902b5021e043810503362bb45cf85f101e222bc604419b810e066c0eb8ae103622c5c154899c8363021c0cd81d7036208fa0ebc1d703ca049c24c82a91b1907960d18bd11fe2328a0ebc46f17ae5eba0cdc087020a303c30f8cb72d3210da043c087047e1b840cd97af1645066e00c8087047e1b84082819b0592075c0f2895d169e56fc19b835b249a4d3c8198c110012007c838909310fe4d9460941e58336021c0eb81e5171256fc00c81e5196e18e40cd808703ae2e244ed823f05920cdc1ad924d269e40cc004801f212632e435990f683cb066c04381d7047e1b840f297af1715079600c83df0656068c11f86e1059256fc926822f0c8e0cdc1ad8371236e21cc81987330012007c8498cbc83af08fc08286e103ae30541158cba83af18f40e6822b01be02820e6c10501be02ea043c701024e0d740cd808719762c8469b864b0c1a07343878b88839b07bc15d85e4810f066c043870106ba04140d881a3039a56fc16241cd8e02049c24c835d020a50ec28f8555104e1f241b9870f051106c62378b22810f1c04093835d020a30546078d370932192c30681b1108e19e40438288836304143ce95bf169e358c245419b83361c3c0cd835d06021c0409386cd10ca208c08281b1169e2e24a1e8ad283631c0409386c10d9a219441188630e7a182c31e81b109c6303a0d8c1270d9a219c3e488630e7a182c8169551227a5454a8d847509360a1c0bb834513ae16920cdc6cd10be217411f86e1033641c4ba58b8a83371b3442e823f0dc2066c43382c90b5618dc082907118222b3c65b419ba0e22c8a0cbd6a91681050e01e86c30a321cb43058645235e538432587770a3e4d9c6b981b109c215da088c0191e4d04160a18111020a1b3442e80011bc608fa0a1c111068e041209cc247103d044608880f924b60bf47958bd70a7e04dc94e8f232f5e41da09bd7af156504464b18af524b60bf40888447153228bcb0b8ab2822303e494e8d9e820b32fc5938c8d016b03c42f3408f83ea0e0a045c591003a08cc16781f92a1a5152033c4571661011e3fb808e80874cf40504027891a09a200cc067016a010c01380190dee1aa4379804703fa09c40458cfd19da33bc0828d050c360fd42d481cd0f021f6c3358d070b8a0442033c01919e2009c09b914f03ae080401d81fd046e02d402186a919fa33b466f8cf7020a19ac0338d051a0e1d1c2e28cf8826f010c023411199f20f8482d8cfa808f022c0238cea816b1aa434e40438d521a740458043004e341467e85c70cd6341a045c01919e1010e00c8cf1004e19c467e40418bd60102013ccff00861aa46bc8043001e17a401380190d2a1a4c34c86f70dd61aa43798697080e103405a81390286120c14c8137011609d413680c103ba02b448b8629045e41d41d88d03032e12942b781e7072a066c099811114065c24268857e82231bd408896f083371bcc00c86f704ea003c0f2819b00ea046401141e7816a0b8467941e58d525c240f28ce08117101c05a808b1a6a1aa40dec03d1b69065e35492168117101c05a81430532120c021800f004e1bd437b86f3037a46c40f3819701822f644a0808b015a15bc0069715023a55b20f3c0430c161aa4ad68042837b009c354803f0be5065e00c81e71a1a342411c8d0a8287101c02185e90d2a1a4c35485dd27f104e62af8407008617a409b891709021bd434b90fb0a8e14fa09bc54f008502d602185e90d2a1a4c09b4043816a1aa430d8d04804f009c02141058032085c678404399e6041402181430bd21a54349813919c1050e00785e900321a5434986eb0d524fe40f2949b0bc6120c170820f05fe540c52a80ac827359ec09bc5e30a9d010e021840719fd041602180b59a0a104c67f404395ea5b24021847f01574c8c84640278076006437b86f303fa4c8c10083d308ba2a4a00cc02700321aa44bd40439a0a33e41fc8cf6804f) (ReplayFast.packedGroup 6 0x943f28e308a2b02cc28c85670a2a136457a86b90e525ba410145158166156cb4344e39b5e321c6d444cb89b217bc9af40b3a86202cc0398b6a8167132c88184d90d721ca4268866509c615e429b83cb15ea06e49d786b9062a02ccb9186d90b9a5822272c7292e4502ce35c80b30b8a1d4c50c44e381a25e02268c4d90abe0304b7384ae81672bd430a96e90165132e394839128621ca486d84cb01822daa265d36d0af91206394848115ea0f6c13584bda57a4f0224dc6f92c4512061fa84810a6e4634438849b0b12194c69b82e12895126e26983f50c29120648e929288eb17bc524446f82ce372cb6d423d981608f4bd78c0a811b445c86b81e9011907460e8800a88bb03bc8684457804a002a00cc0190a59114e00c9106872300641c8444980322c1a21bc01918850ba600c82e8884f0064b9d43f3803246f21f4c0192ba50f8e00c928e87c3006483943d980325a6a1eac01921250efe00c83d48763006447943a98032170a1d2c01913650e7600c83d8871f0064ab0438b80324dca1c4c0190b910e1e00c902885f3006417c42eb80320baa1c1c019215d024e00c809286ff0064ba8437d8032164a1bcc01922290c7600c831c86e300646194361803222ca1a3c0192e990ca600c837e862b0064a44431180325c62186c0190ba50c0e00c85d685ff00645b042f38032461a167c0191e950b1600c93aa857700649de42b7803224da156c0190e090a2600c91a4850f0064ac340d980320362139c01920ad09c600c923a84d300642b642678032423a12ac01926b1077e00c81de84a300641c7423f803249ca119c01904cd08c600c8386844300641d24217803242420ecc01903b1082600c86fe840f006435341e7aede03bc56f41e5966255f4b348bdc83af13b4a78855283670b7411041a79e7a472209bc64707be56fc1178a0f0f3e50b2093c7110015033628a800a810f0064aea40158aae2bd2005c0870016005499385e924b604dca1a8bd1057e03340ce81b7196e1cc43a58c6d01762e2a066c0870016005417e872b21de496c1988393072e0a7c093851d0b0a03348f04127802a002c09b812724b650d499385e908a62bd205dc51d0b09005600a8c11024e005457a800b14de07d41c180ba824f069c1fa8b7b024d069e00a800b1822328c5598c892742496c5e841978c020e64154933e82b3098cb7f414b8c020c0a00ac015026f04dc0ac814a82ff0e7457a4137826e08fc2378ab2820b0cf46284015820a002c043801522062e2a082c0150016021c5c581052d861c8c15b8c6d02fe328ca1a83dd01a5041600c8087002a2e2c19989df00161af41b4823f2d4e041431b96e30a3a01ec2cb8bd108da459c11795bf1b9222543ab9135051a0ae48e087e11eee4ddc46b88171c9e49dc3eb4105855200545c5905f12ce041200ac1970c7a08fc370808703de25b45e8832d059200520cbc701054e049c11b836903de18341598c57001500560f782a32441002e0438015034e57740cb800b0d9a219c3e4885d0f3a182c60882a906da0cdcadf943517a20cf488b823f03d20f8c0f396e304e5069e00a8db4832f07d44f3800a802b069c0058015000208fc01e95a3032d069e01e801900160054366885d105a000411f86e1010e3cb4b54868b0c8e575430f814b1402069c5db4015802a00f45e840158016000411f8015171607bc7c040158016000411f860b0016021c89090e52bd6217407381e90f5230bcb7192cc801732fc0fa800b18de32fc0d983bd002906ce0058c6f197e18fc09386e1165a1e94169868d10fa0f0c64640158bfe4222005ccbf07321804423863903ca1b84043800b002a19245808f7703d2124433981f9045216640739058802b0794370847d1719002e1d9800b13222f52005c84703ca1c044f28087065a075c376800b040e005402f807700f611645c681b31876471450d93e114b906ce1d9821f2a690056103820903ae1bb4043832d03ca1c0428e89e51dfe005499a81b3046202b408d81ad299d06ce0f281d70dda021c28e820704124cd477f80152dfe2e34217863913ca07e4aa88675182a0a7c0d6893f1df63b3c05686a30792184432b862e802b5bfc5c6842f03ae1bb40f2870113ca021c00a823303f25a1200ac32d002a1cbc82192372165005619690b10366047c9b8801484130ecc31c81e50922150c33996210c96467c18b4207810e18e40f28b01171a081c11982170c96193410483170caa094424882a50cf506b619681ad284909460eb86ed13ca021c89190bd20aa2ec210bc1d70dda279404386732aa2124460a9123217a37f403b842f08562a04311420783ae1bb40f289e5010e30ec0fc86732aa2124460a9123217a37f403b842b1df507e6325864d0979002e0eb86ed010e0cb4423863903ca14740fc800b00124ddc8da80772e2600ec2488b5f023611ac3398bab0c96193411884bc83f3075c3768087065a211c4f281f9171a453461d8a1b064a047c9fd864b2d0907e60eb86ed0c722794043807b045e459c61d829f143619d4926864b2771079e18a831083cb323409383f50b3e32fa0ebc0191166021a0e6c49315e9021e0438ab3010e11bc11f81378dc204da0cdc3bf15e90416b7d8bd0810f04140fc8086820b021c0eb80870336049c07593ec810f04141038c1103ce041410380eb039a))) (q (ReplayFast.packedGroup 6 0x9c26c80ff1b9602aa057c02709b21ae46d6929306a649bc0028025015602bc85289730566082cb0440af85b6372c1ce40ab804e13640148af50d7236b4949802b0371018e69a9641058900ae35c966129f2429416d82508053009c00280250d72157c6d69293015600aca19907900520364103912f05b60bb4b044029804e136401594330abe4a4c241802520f204b4b9a86b91b5a001416280f9026a02ac2b3861d0b22189413481ff02c611ac25780af2022361c6fd8e2f0052389a015c02b004e157c93786b91b5a15bc0e280c30d72009c2af9293090600ac03180051b5a02ac2b784d915ea009400586e30e521344a2e8167026607249dd8de50db25554300897e8393291452183dd1481030e35c80270abe00ac9378dad0ade030c0e2c1c500ae542a0e2c167109a016453f40c38d72009c2af9293090600ac0028dad0156159c2b784d9004a1344257817102ce16dc1968be923ee0ac2031d2f316ba0304b28402b800a1ae4013855f1b5a4a4c055856f09b22bd401590a505c6030c0e2897f00c60b845b641c5804e157c949864b0922009400586e3038a4b3c9938ae8838b009c2af8729038a517457941c5804e157c949864b0922136457a87a10e7a1834aba40c3800a009c2af87290186009c0028e0f0d72157c6d6802b214a0b8c2b784d915ea0094005812d038a17fc4bf41c5888e4e7c521412d804e157c394945c818729245c180d3274251745a1402b804e157c94984d9000a1b6401540ab86a646fa015c3791c5e243c6cf402790e2134c05591490d7204b469b802710b2041c04982df0012007c2de828900560f4a013c00521b604b4159943b015645240138203038a072428c855d265a134c06480c2838b080c0968d3709a6436c01286b916220714105c5c707b10716438812d1a6e3a040e24203825a34dc43884d32292009c28d81c91d0206d4061d3c11a6e56042e380c2839304b469b88710156009c86d8005004a1ca42be91bf03925cbc64a8f9e83934f046f7927705d1071601393c0825b001486d887105c2009c089c2b3278102ae43884d30d721ca4055812d02265ba2096c0ab000a436c1598871004e1ca41ed88e305ba4f02055c00521b60acc8a480270e52003c0558af507b612ac25180c32781044eb2185c504b60c52061d4b504164d72055c87109a60fd49e082e105ba14d430a409f804a1ae4230967717d23e34096402783fa0016013809f000a21c426980250e5202ac69b929305c2157499180c311b2191c1df861504b255b431840ab800a134c05586530c2902ae013809f25a202ac32d8ffa815702ac00280270906436c35c87291b5a15dc37c86fd25aa044c25595c68227001426996870c29031e6eb84e91ca902ae0028027013e15942b592d1144d009e0558005013e134c99180c3004e4a4a061c729108102ae002800f013e00ec10080250d72109a007ce31082e2bd2002c09f015615bc2b38729046602cc07c802509b2157c35c929309062bd4089800f0db2030c25780c70ca20014a2e9219135e543c71f40c3818602aa089c3cb0187192421e950a81670cccb23400f8156136457a8237001e4d7c2ff80f90d72157c6d690a505c615bc26c8af512fe132c6258e5c801f03e46d7800f0d7202ac2af8dad09b2542c85282e101f2003c936844b16d902ae04f84d901664ebcb2180aa8167027c26c8af50e5202cc1198519040502ce04f80250d72109c26c8af503720f2c01d8dcb0a321924afb409f846e1ca4059809f012a030c06380bf0226136412b8519056e19241f581c503925a9407c84d915ea183430a8dcb02b6041c4bf84ca84af044c26c80b3013e02fc06380c30132025435c8257275e46348408315211a46a400f943304da146c727426d804a04b413686d9069509b632984e484af044c26c8af50166027c0638202822702cc04f80bf018e030c04c80950122127c35c87290b7239fc85b811307b609b46ec841722ea4dac12b426d803e215c12bd677020e37bc4d78a3308f628d2089d03f0e5239fc08993af231a14b2089caf5216e1ca473f802500161b8c71890a12ce259dc08389af1bde28a451583dd1459027e059849f013e436c15c409f8166027c37c86fd0ab64c54949811301522e9a089c6f90dfa4c5424f86b916ba44d4056409f82261ae4394809f015214dc027844b04ae15e41bb83331a75044e26c8af5093e044c003801b211a09b41e684af037109b61be82b88227127c35c80ad022644d212bd26f25261ae46d687290412136412b80ad16d258cc6b64257a5261ae46d68729015246e41c641c984ae094c17940b38d7202cc13581c904da1dfca1880b309361ae413581c904da30ac6d686170a7e28546b6950b095d09b60128539097d072624084ab0392134c438826d0c2a1ca425e838e8a6b1ae469b85bd0b8e024cb5744bd85b6363a240c647039202cc240826d04d614b425e426d839202cc32484a9090207120e4c0b304da02cc135802500161ae429a8561036a36b494981c90c5240446ea45358166009435c80c90abe36b42a086d90a691506b438a8527de582229ad0a50a2b0b8450c4005800a055a136c4a92a4e5bac47240b381661be437e85190a3609b428a853501f24af4012800b0dc616c4bd7935e8a7f02b44c195848a6b56f4b2183cb175a14b6ade8af509a6) (q (ReplayFast.packedGroup 6 0x76e432882310b640dc42e880b2dda002c83b84eb0842075e8f5864b27ae332c030c4ef18f5006632385890d86081c25b86cd10ca208c42e880b2dda00fc0e483330a3a01ec00c81db001641dc030907903ad076e32380190caa24ec2c481270862426c09f81a12f6e0f3a0e4d6ed007e182cba386e10699025e2c4823b012e029c1149068838b1b3442e879d2dda0284b6882d901de2ae20dcd16721c656fa0d6c23f07a9011e023849c8343192423491f908c5051e117803d009905062528519085e401a09fd1c306e1049e1169704824b19ac7e7410b8762002a076d50d1422002a061c509001502be15089bc81570eec57a409fa83e2f22047d2f316a1019e0f4831303ea009604f8025007a307a012c369004a36d2028c19f01d63f82012c051004a335c0478b310186002c033947480a301440128cd72df6030c055800a811f023c1b48db4811f0144b7d802519ae32bc35a80c31fba432c44387c906da0a7c0288a0704c6459a028c02501860da466b8bdd2a660afc6578fdd0d6a4ecc865829f10fe221c3ce87a92a6e445c5588b3103d2087c11c8d2f17250096657809f004a002c04481ad0bc2326a012c051004a33240448b3101d603b460f819f0dc607949f2812505920d740879389172500960448051166203ac0768c1f033e0094085800b21d21b8c0578bdc80a3023c04482bf00a2002c9778c9a811f023c5ee4125824e4f9ca7140ed824a03b4598812d8e4e040628e8331070d03b601e8bdd0e0203b409f800b0e4e0502076c10101d90496080803d025904060928a0702010496393870117ba0494664813f0342051c005412597ba0afc372812500a2112459894751242326a092cbdd0e4e002c09281479662050664d86c1107904965ee86e50e4e0adc63c86c1024a192cae094228187030c66b40af90ea534419b8141028e043c9f3938b1725014602880af013d05d60ec8200815f53cc66b405180a2030c60f405183420144057412d82ea2f72028c12d013e145c1be8cd7034233240288ac2825b0224a3a8c9b01de2b1c09640af999202bc04441278486500c3b78773216a1f1c16c824106e5042e5618c9b024e042c0d6d46d107e51d2093cb310c6e2b0c005812717ba51b4a3a832b21e214641798c1f00ce335a093cc9b166203ac9cf409f97ba027c86b81270f4506861b48c1f010e307c5c9803d1be62f720bad7b32eb2492a0add3ad001504ce08f822f07ca54a43188a9b0b1236ea076cb9328da03b4598808f19262f72076cb931936152c09a80f101da55f401e8bdd085a049e400953081db326c078946d01da20a43fe953081db2e4c3728bdd007a307ca989369227902be64d854b015e2cc40d080ed28da049c07c81bf1a2e5632093c03d0259042e5ee93a1195d02be64d946d015e2f7407fc6e501de4b2a057c0ff0a9602bc09340ff99365ecc07f8cd701de042c047812da83e2f72085cc9b172603bcbd98c7912962cc207fc0ff0dc216cc63c40ff8a4a32ba057c08f19ae148c64d946d015e31e4322886a815f125422e405186c21474503805100f6002c0d68123044e4a7c70080ad070210a44674051993630b40288b3080cf0da4273813500ce2f741958649045e022c0fc96fb210a02bca7f40c381860da46da96fb0dc244743e495e5107e31e2061c36917ba388c06183691c464472061c6e50f7e1f2481b95e9062e1624061843128ea1ba2061ccaf0d6a1c1c32588e90dd102be35a8cae80cf1c0418080668157510c657409f958603bc64d408f811e53cc005408f8e1e2e4c01e8c1f195e0cb4371808f0dde1c9431e8cc90dd221bc29087c910022044297913d021e06740b580e72a61023e371803d183e0b1c657836118f21b8c19697ab2176023c17c809f0a3e53bc297409f9b5a1a7c38f408f995e5acc6644071952609d49bb8dc92545013619594bf114500ae324851904cd00a62e085cb040d009e3ae90db0c35006e26c8af5000a006c1dd83b5078231ac54b860d01de2664a3f824727420b0c16087610f061f045de925b0a6604340858bf90f6e05d4154836d068a0a0c10d401b89b22bd4002801b152e2abc30684932a9218ec3ff87ef0e7a113402f802701ce3854b2883af14f1009e62c8ac48037009c077868f09921ffc3ef801a804f4bac26c8af5000a1ca4632860d09261d2c2008b810fba1e7416a83911c29006e26c8af5000a18340478401092631ea002c02709b22bd4014804d0372006c013802b09b200148cd8021001a01c485281fb14324fa41708d3680e3009c01584d92336003401091a10036001436c85cd07fd006e026802b0052009c26c8af5037201c400d919a80e3127c01585390a6e02b405f804d004e158401484d915ea00140dc919b003e50cc04f8167018602ba026c027009a13641e5404d804e013404b802909b2427c5b5404d804e00a426c909f0056156c2b085370a72009405680ab00e203fc026824d1dfe0e84b9a846e81ff19145ff40ab8156030e01386d9000a07f407c8dfb14ae367a055c02701f200ac01484d915ea00140fe80af0fe602ac0ad40af83fa03e427180aba6be295c3038e0880574a4c35c8dad0052009c26c8af5005606e435c8dad01560b8401386d9015e1364394926f005200140ed83cb0a3215e48338a18815749bc94980250d72429410580af0d46) (ReplayFast.packedGroup 6 0x1cb417e86511c1e02061528e2e80d3039c39681b70a360cc4b28845b05fa1cb428d81b700d215e40739651010e0e0c22f966b066221dc0b5808f234e39d4044897f01020092047c4e12181020604081091bd2166c6f040819b6e166c6df406981ce06dc28d833102d61cb4b288081017e540c1cb81f100d202640c992f3007a0b9416d8779074a10d4090408181ce06dc28d833102d6594404381930e5a023c1ff803d086200240808080811f023c04381b70e5a0cc41ca82b501ce146c0b5819322c20e0c22e828f0516594494b8e75086a0fac238869b0c6911c6073833102d6064c1ca9161086a0fac94b82fb0d4618d2237c1ef044d1176360911888b70e5c10480bf04ca3132226ce7b1cda377a225c1f500490c961968123064909d613a81eb0a4207b2224c0cd084e10ba1fac3f509390fde1fb8af487f70fec57a43fd87fa2bd21fcc3f915e9111624c8af4887b183457a443589ce1522219c4e7098504be273812e8863139c87a413189ce04c2005c50b001510be286800a885b143c00544298a22002a213c43100151096219800a823b047400544178a0e002a20ac5010015100621a800a87ff14c400543f38a7a002a1f5c50500150f8627a800a87bf140c00541298252002a091c12300150f7628b800a87b3144c005415d8a3a057210ec93b04390f3e3078582876b0b241da43cd9c42034a0acc3df02b10f1e1ef8a0e84c7015c13143c18e46238a1dec93b09ad0eee0028c26828b01640a240d381a63272168c32d05a10bfe17f83e0876f554cb1a43b5ac5a254a1d8c0f91a410ebe16683f2875b163c1e343a19c2e314a1cec63900490e6e32986bf19a50e369248aa528d50e062ff8af4820b04140e240cb978a2f1c59f8df1106a1e94065437f877a2bd21bec0f9037e481c9af8f0c86f34bbcbab82bf17410dde6c4897f141604246db82151b710dc620a899715e90dae30f96d124950d4e324837e85a30b449f0433f8f521e7488b8f3523290c460fc8311030a0c040f2863f0ed10486090800a85030cfc1a08337097604d479f810f275247ec23c870306d619dc2b180b90fce16741cd828080030004b5c409f8002027a012c001004904f6000813c869b00042784089800202221a5c00114b50c6e000897c862f000452f431380020c5a05bc001016d0c46000957886030004ada42f980025a5a179c0012b390b3e0009418858f0004ab442c5800251d2161c00128d90b0600093a4830300040c042ab80025dea150c0012d690a7600097b08507000470c427b800252c213ac001298d09b600089b684d3000450f42678002321212dc001179d09660008ca884af00045d242438002306a120c00118c508fe0008c68845b0004639422980022b62113c00116fd086e0008b90841700045ab420380022e620fdc001184907e60008c7e83e700045f141ed800232d20f5c00119a107960008ca083b700045dd41d780022d120e4c001179107160008ae4830b000459b414380022e120a0c001163d04fe0008b12824f20a443690b522260232076c1f7249503a618d9438807f536c00540038592081a000c03f000600fc0e4832d000200f421280e90c8e2b1c117815904c652fc6e4916725c636ec3ab91c914ba4ddca9040e9807a316a033d2f72bf901862228d7680970a941548b54808f146418840118c8e162411496310cae0a72000c001007e0b24001c60b2dda41941a640018006000436292651b690006000803f0c8a000c2c486c3040e1b3442d903710c61cf430596ed0d8a019c0a0804b0c96004402393d68097162493f97a72a9e130c07080e500c206aa023c00100ce152c01f96ed07ea000c36688630e7a182c0089039030a10e436688630e7a182cb768fd70096241c5c186750ce614ac155827b008d019e01f96ed00061b3442d903710c61cf4305858900ce4f4c325801127ae3f5c8278b8e80cf00fc00185890d86081c25b86cd10ba202cb7686c50016553c83b84eb09da1084087949d00c351cc6da400180021b1426d85890caa000c0e2803f03fa1b0c18a8645040e12dc366885b206e2174405860b1b6a186c01e94e10b1a3ec4a0480ed192d000600186cd10c61cf4361860b2dda1b146da861b000200f4a7081430c960046ab18b948007000c008802b0c161b14030861b08b5018601f96ed12761624361860b00c25a9c1a64061824e04fa008c5890d86004400cc2071e7654a407483ac80235bb400186470b121b0c10384b70d9a217401f81d720ca004400594cd043e182cb76803f20ca487cbc586cd10be182cb7686c5200257aca0e806717e9004632386cd10ba1ea430585890a26099c90f80190022192cbc58bc32b1d00662898267043e5e2c15f8ab12b1d000e32385890d86081c25b86cd10ba006401f81db00c203a400181ec81d30caca94822f059d000e2c486c3040e12dc366885d0ff61e7442d860b0b525bb40eb86ad0a4a32044e28bcd18ce131c26281f30e7203a4af583b70005075e01f96ed20ca1fec3ce85a91412327463d8bdf1962131c26282bf03e61ac40749117076e2154001c1eb0b0e000a030c0190d9a16243618207096e191c01f81db0982075c28384fb249a21740f696ed249a419432388651046216c81b885d0aa6067403093d70c9605ec732847106665c520ebc8651046216c81b96ed03ad))))) (q (q (q (ReplayFast.packedGroup 6 0x89c22b86e30e4a014c136815717660a14967406988ae1b8c392808900d203bc18d8157121a39a496740d789c20a8407c8daa816f022405b80530e4a0adc16185e101ad02de0ce8089054202dc06ed38f10061d9408640b7833a0e7405b40d7833a06dc15b8157044e44f43e0879d004a04540fb9117039102de22b86e30e4a014c05b941f0392044419c8226816f115c371872500a601a41508157056e1ba4a468226813b0c24012408b836a393a029c05301031b94bd7802480a7014c0de805303b6075c0f78025059e42241e181c880a71c3c0ed82c500a65a343fe81c90976020430f8725072207c458480248103072402981db0c8e009437183c303d620ecbcc831280a7191c387802508ae0b140ed861f059e014c10b83dd03e2179a029c1f504ae4afc02940738802008a027d1d1009e1152035c3cb21024cac1cf81a0809b05f42938cce8083392c1fd8e44806f5ebc1a140318e1e000603782c9249a0004b7f803101ae00dc02040318002459c117832b297e5bfc0f495bf05924934a2c8647004a01bc01882e50eae1f841a480030b124fe46e48131084e0c4416286e125f100c60009167045e0caca5f803122620d32018c0012dfe07a48b382c9249a0cac11794592b7e191c012806f01ba0bbc9da80410076225410e82c50032162430993f91ac24be2000c2c9249a08bc19594bf28b256fc323809d004a01bc018804d001201e403593b5058a415409b8e25084a1a8431880c3090659dc00081c100250136037803105924934117832b297e191c04e804101ca03740d68afd25c50106164924d045e0caca5f94590c8e02744d883e525c60d240d6403185924934adf822f0c8e027403782e50082035c09d8031074a105c1f2404185924934117832b297e191c04e806f009a002400f8129008201fc04c80b68083191c04e804d003e0b2492680e500120f5409495bf021e0cdc117832b297e5164037807320aa04dc215863109061234020851904f609d4276880d10221ff4442966d03ca07b404090e08083191c04e83d5077e46041e8872f05c6009402085710c26576a020c57508220224020897e809b08bc037832b009a022c61d94ca809b0b2411795bf05ca191c00c89b100660132116c7f707e90876066842708c5086e73584e91ce1000607b80a100020b1ca2f41f1838a03c40e441cf84f6498207bc39d03e2146c1ee86e301ee086c10e81cf087e090a0e7c3dd0a361b8c07b81f1043608749d48115039e08b421f861e845b1b8c182844b2649073e37186e90f921bf437c81cf06da07cc1518c510405087607b811507ba07240ab81e5067a073a10dc51b07ba1b8c37487c910a61cf437786c1043608740ab80a11a9a447210ec51b07ba1b8c0f8821b10da42ec07b86f9239a1084bcb821d04860bcc978421d8dc610fa10dc51b07ba1b8c43690bb01ee07c410d84950141086e8e6843b29d107c61ee86e30dd21e9408a851d03b6373401241cf90861824371886d206e210c34081f081ef087428d83dd0a3a03dc1168521047d03de31d86ef0a3e1b0438e83370a360f7437186f9022a1bf407b81cf0a42090c628861e839f0f7437186f9022a1bf412d8c51047903de37186e90f4a21b488982310a42090c07b81cf043608e482f4231847a4a2c0a1421d8a3609d41ee41f18df20dec221870a827b0b2415387c90f3204f20f5c3c316c901562c48054827b56c4813413389124f1208dc13d0479045603781bc816f4f143f0406f8e1e0cb403780870a3651e4bf58123023e56fc07483190c8e04cc05b835904c6459c89891b513624b8c36181ad071610ca05bc64728f20454b7f406f80de0f74091832d045e34e421b832300ba1094279872e80df5fac037810f016e009413a825924b2447c8868312816f009405b811b00de1b84a6b411b821e01bc91e84210c8e00f409940b7821e01bc11882c90a4609049488811110a02dc3618589003101be08d83dd00de1cbc21b406f80de51ca08dc6e300de009411881f90c7e07ac1968647045e493419182bd066e087499281fb03d2519c82f406f846207ac08d8123045e162432383bd1e7618cc03793c526465bfa0f5c025046207e431f83130b0207ac13481f10c0a097c423882d0602371212fc22f05a2191c33996450c960a7c54d873e846308bc323807b0a3a0d84998872f06520e820f8c49503d5079e09183dd085d04ee1959457212a035c9da4131a76a04c404a8d85127e36d2097c313004a01a4624404780d218dc023863d0452075c8068142824318f40eb41098f1a2a2a040c0f1030901a6034808112c60a82047c72d0d8214dc1aa8c4101590206034808f0242383c15090db0ad2042427b8231070a0202084c6fb00d20a8421e808f0242436c52b81fd13720422090c0690542436c2b4970e82134d7c15083cb04fa066c3c6837f1605023e03482a124b601a415080051c2a10f4370872d05fa023c1c9832f1c1e11f49af408f80d20a8404790db021200ac15781210ace0d4415082fd0df2224c1e5825f14c10486034970f054104261a7835100d2023c1ba833705421af417e829f087a001470a872d2d3a383c15a91d300c602fc08484f70af2147c87e864b2db219142c483cb0c6a42045304109866e0a840028e1501ce0f64097813b021237cc0f34109a88628b2047c0690542) (ReplayFast.packedGroup 6 0x4e00080b900260cc44b181210e560e4c1cb828d0f72458415a80bf277e059c1ee943323a24f146ea40b98002004c198872b0172116c9df40b980020c3c07b800112c60f7422a90db06621cac99384130822102c11b8393026a46740b280f50002258c22a90db08220da408a8e491c7e153405c817908e60284a52877d078608b207bc00112c60f7422a86f921b60cc43958397264e102c009932907260a340b384cf25c6040c724804d1baa462c49a406580ca3922009c00124b6004a031c1fd1bf603dc724401380020c3c000872b06620e4c1cb828d1cea06449948afd00260ad400086bd0c8e45cc08d82870861004e000872b06620e4c1cb828d21b64c9c20993291cea2bf435e810f12c60cdc15780bf21da018c97186f902e2039c72f80130c3d04861e2800082370004395810a822b17a42098114817702ec00041158002391436c8e72822710f4739410d941636ba082c43d1b5d03de64b85232da103ce1fc8e6081bf037c1fe83fb1ca5037e72e83f71ccd031e22680df018e086c6ee40c787fa031a06fce7107fa396a020c0411c8102be00080af0e56496c30f939f283e037631b810a815f305c057861f283e0cf429485511ac902be60b86e113d60b240578d65171e214c374886d218e0a9c486873d0f9240dc85d868306e60cdc14080d782463cfa057c2c9182e1b8405786e919c61f2492940af982e14a403d8159037207a4a43409f8dc203c40578c170772027c30f887f110e0b243ce87eb0f920b649298d64815f000492d861f281e4e7c31b85291aca0334a1f409fa6ca0cdc37095e90c3e56fc6b296d10e890276b1f9344811f56fc30f408981de06c2037c06f000217a48528601011208f42208c8081131804040815703c63082040c2a9034a27e49e385250f82091c069406f8c0202846538c1727421784a3f82470492187c6b282bd0f82494a032c0652c0a2afa032c52700c901a60ab815107ad01962918aa680bf0b7401e4053839a4bc2023c445091500f600090db022500c6112800e8057029c86e40258d6a1fe487040018102000401281f1005600c2000c03d0001009600080690102011c012806f01120722023c02500de00c61ce809f0302503a012c115013a02bc1014001800200c402f828302ae082c11e802503ee1682018c05f00020a0c1ce941f0062095a000cdb5008e017c1ce80010c8e06040298185053a0412029c39d008e00040c080df011d011e029864500be035c02386e30d12109cbcb831300ca4084012406580a61b940e281e906be07bc114404780be035c02984390e02023c1ce86e90f92011c11482a7121a44f40f786e90f4a445c03240478e1e017c1ce86e90f4a112c02340d7811e0e74078940f01e20c9a047c08f01ae07a406e805306be11ba06ec0d7011e000423740d78552023c02f813f073a035c0f280010dc2089c3748ce320be08ac80187c90f3203ac1a0818306e5035e1ce870f044e035c3748ce30f921e64802837281af1b8c344845705a602843ce81a329e9023e02f813f03921b9404781e505521b941ce905f08ee0cdc050836f039e115a047c15700be04fc1ce8f1c80bf023c029809d073a07940fc805f04060454057cdf303e5017e155800103e6507c073924b01fe07ec19980f712260cec0c086e90f9202bc1b9819d02e205ac02f810f244a072c0008181046e03dc09a843704461cbc012878b0a964cdc3bd8497035102761ce86e10dd21e9404e408981de0222058c33d0dc21ba429d87a50f62349a047c025022a023c0c097ae811f045409a80d704ae1d6c05880252f5e009408a808f039102c60e48701073a075c05886e30d12109cbcb83132e7a0092058c2a708721fac48687c1227a07bc032c17710a605a46719049049e03cc13f80b100ca0d143d9874281af0e746da86e5024d02de2138468811f1b8c213825b2f2e478c18983b304c101460728432808f445c0f882d88057014402380b7011e115c392802b0d82096c06b8266816f011c22b86e30e4a00ac02980b70222046a05bc0510542011c22b802b01121b0405b825b08ae1c9406bc83d028102de0e48157169204fa028c0470056014c02884570e4a014c15b86e3023501463928100808f00ac044804700a2045407780252842096a034c12d00a5014605b80690112011c077802b00a6035c3718689019a0b541a3879d0c8a050c3e08051058244f411e40d78112011c077839d281d02de03480f90112011c0778727037e0c5c68b958d0e1e0b0a034c0250112011c015825b01de5082028c72704a9011e133802b8112009401586390bc100ae01584df01121b040508639008e0a8407c82f9027e507c6958f0d28f60724a9f81be808f18e4029811503921b94a0f924b127a039c0f481f7222630bc113402b88ae1b8c0298725011200ac15b8361004a0b0c2f08829044e4c2c0e4402b8e4a014c28c80b700d212942bc851f08ae1b8c15080510056011c1a5808f873604ba028c2a1016e01a422b86e30112023c06b813f02ae089c02887730f25035e22b86e30586231a047c72500a6146425285790a3e115c13d834706a60a74acf81c904ae067c06e406989c2035c0298725016e39fc25484910a3215dc29c8089056e01a4086833125e6023a086c0530e4a0adc1b084570dc604349d08121118d04363928053056e)) (q (ReplayFast.packedGroup 6 0xc40d181c90225068e0188da903465c7c007822701f250cc28d96290ae5068e113971f001e068c37c85732866466a0d1c2270eb20894116800f0b9a386c70182131c6e072c07c8185866609fa098c6a5062902ae0ab8039833602ac1054031807236a470d8e450eb203e4a198e030262084c1158e3703960adc9b58e4506aa073c0e4803080df0fac64a40399b52068c722818504fa0a2cb3d8e0305ba083407c943300de00e40aac1cf2b9a0c0c8cc841880733914170827d047a00e40aa83dd0a3a377422a821b06aa4f1201cce4505ba073c01c841f023706e421b406fa30a5b4464a811b059d004e009806e80d3004c034440580265532000c4750001100600988a286f3004c1bc437d80260df2002c00500010ffe24f800087f3132c00043f780265772025c0130095006e00d800087eb27ec00043eb802630620d3c013034d0936126800087cb16bc00043db802628fa1ecc4610001097612e800085270a4c00043d78026530a0a9c15300010f5600984b887a3004c87943ab80260eaa1e7c013169903a600980e8879b004c96943c580261d9a1e1c0132c910f0600996ca877f0f3c00043bd8026114400043bb878200021dcc0130b9d0e961ed80008743004c33140a5802602921cfc01309a90e760098486873717bc0004399802622521cbc0130eb90e56009840487273cc4000438b9e5e00021c2c9a700010e0e5d4800086ff004c8a2437b802658ea1bac0132ad50dbe00996fc86db004cb854369802645da1b3c01316690d7e009971086ab004c3ab4353ad8600021a8c0130cc10d3e009972a869b004cb97434ba7a200021a4c01322690d160098db28687004cb904341a96a000219dc01325b50cd636e80008663004c211432f80265cca194c01308d90c8e00988ee8637004cae74319802657ba18bc0132b1d0c4e00992b88623004c574430f8026481a184c0131a750c161dd80008293004c0a44301802657d217ed7e500010be6009914085e7004ca0642ef80262c42172c01307990b460099680859f004c59542c7802623ea162c0131b750b0e009948a85835a1c00042b9a206000215ac013238d0ace0098a6c855f24a400042ab8026547a150c0132c290a760099436851f004cafc4285ac020002141d30f00010a06009913884ff57fc000427dab7a000213dd581000109d6a97800084df004ca96426d8026548a134c0132a31099e949800084c752f4000426188ce000212fd43b0001096e009911084b3004c8984257a14a000212ac4d30001093e9a880008487004c8e44241802640ea11fc01321bd08f669b80008473004c19a423189b20002116c6db000108ae36a800084531c8c00042278e520002112c6bb0001088e0098bf8843b004c578421780262e6a0abc01302ad08560098bf68417004c5fa420580262bba101c013159507ee009836683f3004c60b41f380260ae20ddc013037506fe00981be83e3004c53441ed802629ca0f5c013144907960098a7083c7004c53c41db802629d20ebc0131839073e30780008397004c15941c98db200020e2c01316a507060098a3c837b004c61041b98dae00020dbc013174106c60098b388353004c5d141a3800259ec7018e37043239cc30781812cf64af4135826f02c603e20c2c28b232e084201cc01325a600e48cc81ac83071624103418180260aa459541798026446a0bbc3dd02d70ccc15b8171041201d48ff416980265552022c0130089056600085e912520e020a8c0eb161d050e0758a2a8283004c8bf413f85923cfc08792c9024504ee009823c826f004c8ea41319c360854739412f8c8a0872096c6bd000104a60008013059a007435e821105ee582cb00412786660f74ab94121800208dc26e8a130995046e0d28dec822b07f421e8fa08217004c0fe8c9709aa0acc6a14103802607f464b84d505663e7a080c731152d03de0508ccb01eb066c1c096ce8123063400080131a762c440028729037610d404884272b9503ae009800102ae03e407a80a1037e01a407b80eb1a2e3c2478686d91e1e0aa44198d8d0f8219b43f540f78026055c41987c107322a7207ac001000a03d45518b7b1539014e21e863b00a503d60098157033e03ac3b193c681bb00040828d9f0db236aa043c01302ae0e649e4401380020bf404380128173179c0694013802602e2068c19b18b1021e043801326be2dec70a40bb83ea4d7a05cc0f91b3d021e79480008027004c043833101a214749869658810f000492d8086804b070c3268024810f0004009819d0176021c05c80f50dc21cc41e28b7b18c102e604380bb0dc2004c0ce8731024202e400083310e56278454640bb8002021c009819d0176111c3728731078a2a5a05dc001010e004c0ce872b01762f2c123881f128a04045de40bb810e004c0ce80dd00021b9499385e90176000415f86e50e5603bc97790d7021642d4b3940dd80020afc39580d301fe4bbc06e4087802606dc050861f057e021c55f947f1955021e3728013036e021cbd78ab8810f0004050872b01de021c86b810b216a18dc70f40f580021b8439580ef219e0374a0740bb88fa1cc45c080bb18c902e600083c528c5021e0e1939f0141004e000801321b602e404384dc81730004009812107960cc43958397203a45841c9820521b6298426e908d286647a2028c0510245) (q (ReplayFast.packedGroup 6 0x298494d8567095e4eec05983f8815f002c032801901ce01dc71e833b015d028e1a480e7081607f49dd8dfb035e295a045c12d27e9015e0328e47001608c419a86150032039c11380572922022c03b81111bf60d8452b40779c8e08c41e58a611c7e4a6c9dd810880af0194723800b04620cd430a801901ce04b41a2820700ee083c176808b00ae0f340e580a304b229849dd81210795022e7238231066a185410792d103fa46440ea823714c24a6c53f93bb0212049202bce3d0116016c02b943103320c8a045c01901ce002c05680af0a3622b404593bb081502be00c809f9c2a5dc419e831080ef4f74178829b03f50196723800b04620cd430a812d0b9a16fc2e283e90006018c13093232c120d2417c815480c704b41f4800301520f440aa40178032005c005401f803a04b4143962b075d005e7238231059a0cd430a8dc91b96005c1f49609050a0e24146824314c1005e72382311b96372419a86150012007c00b80e7025a083c2e085cd05fe29846fd80e1253638fc9dd81270211006600580191b3e0ae407c4019803207f406a405181de0422020c36110f607dc07789a280570adc1e5402581d62c5200cc1cb02d238ba005c00b07625ebc094400b80160faa009c1cb0815002e0158019004a04b40e783f50dda1bbc37882c72c6a01040058e7505e20bd4107891107ce29ec699818b02b6072c0f98e4f01ce004c2239463283d004e01281cf0025002e01281cf07ea1bc4377801900a2002c0c483308017391c00c8025039e0fd402881410056010409682c70dde1bb4b4982f5001624441f38a7b1a663be48f540518de21bbc0969573015e0b3417a4041839e391c096840712220bd41688e7501f900ae01280410906019401581cf07ea069c37686ef00a20dd425880c12dae102c009c0131c950146723804100ca00ac01284830032129c5f581cf07ea1bbc3768407034e1034028826d092204b432b80632ae60674168809f056a5bcc22483ad0dc629ec03b971308d63d1c210938d0226541c0cc89c70c722e0a031c0250082019401581cf07ea1bb425389cb0cae1bbc0d3826d090600640968145031e30d408e904505ea0eb453d91b51e8e018a015c02500320144241812d1c8e12cc25697c525361624060851d070e19141d7932102da580c218802a80cb0094378833307ea072c0fe85c72c1101060128e4500821bc419983f5039e111420240418032010414282f100ca009472391cb09ba03f60e780af07e901060328025003204b42e3820d0bb217441fa804108320ebc37795572c0655cc8e58acd05025a4c6ea842880cb009400c80fd030e064c0c7811d02320bc42e385d900821064b0193bb00c903f60128019025a03f42de85c702ab024c17840fd803200940aa820d01f9055609682f12732024a07ec3f50dde009400c8051025a083c2ec85d1008210641d781072c0610c4b4980fd159a030c876848f0a8903f600c96930dde04b401d8035014a0f0415d82b11bf638f4b078c9701d30cf41674051825a58d200cc02507d6073c1fa86ef0de2006407e833102fa0b24a48820d01d20c0c2ec8155083209bc1d1805081d300941f581cf003203a40c5c36d02b739140e98ff881d300941f581cf07ea1bb40ad80e92d55056e01283eb039e0fd437886ef01fa0cc40be95732082056a0bec3f503f6090410797b5291d03f601283eb039e0fd416386f10dde062c0c895732e2a0b3482081ac803300941f581cf07ea1bc4377801907a20a841bd823f096205f40c880fd02da3804b298063085d05f60e783f51c8e07ec120820f2505006672383eb004a073c1fa82c706b20d6c529825b0baa162401282c9039e0fd437886ef025a000c82095730032018c091415b8b12098a09cc13b06860acc58c412981f206fc21a412783ea325419d935e824b3d0478f8ed123da3e1a04fc12d05ee0bd414b83008057109c2354025825a0094015809f024a372487f912f05924eec4f88446824b009406ac1f51bf5027e09683c30056086c0df8afd04224af400e802105960bd4103837b08660c92026c01d04220da41b5402b813e049402684550056454c8ab815b0251013672383eb1cea027c09280af07ea104c09c8e49009a00fc0838127069210140258f84815f1bbc37880d5015d049609c809f1c8e05041a882d123960624722803f065e0134092413988f60092057c6ef2fc5027e01283b12f5d00be0df8a9f07b500960be802502762aa46538c811962069407786e110e6503c19b83a10c7a56fc5c14025813e391c0be851f02820a2c0128ac5199606f409c80d2804b0094aad864d10fe3e4c3fd80af005e2a72057d38f0619027e0be8e49087614940508ab90386027c0578b2888772b1421ccccb037a110406940258142009455c417d82fa331c0eb8cd5158257ec64c40c7818e10ba21ac30f255110aeab7888e884b207c211d5410cde336a1edc3db1e1110160e581fd2da210147ce40718666192403d8070882f370c0fe413982724362105c20b061d102e0fe8c95069a3e721f5c4dd1c8d04960928ff686d73724b04430d834a055a145c02b24e9086e17b82f105920c02071c0e501c6081a105c991088d044e6b2836a81ef111407b40b7819a02da014c2dd005100c6018811309ba39ba079c0f31cad068e16e830c81e703cc73941139c8a) (ReplayFast.packedGroup 6 0x1dc1828229025a018c030834907b228640b3965b05ba016c11086a108660f4c00e905d08b25272031c00b07660b841b1806314321bf428e836922ea5ee203bc005037e03e403b4081801608a409682e3032a0182034c00b002e001401983b3039201a41b6808100b6362404181792d9e0c3a041c06907fe0da4002836d0396005c11482b706660f748ba960302e10206002836d03960ecc114919902ee01de03b935f0c025b3a03bc0a31b2d01a600581c9002e00cc00284dd081a04b450c82e105ba016c13d823d04be08848cc829907be0f8420a83f300d20c6c0568077037e0324a938cc280ef0ccc1344069801600cc00b81c91432001402d91990d4201a418282691a6a1bec319406380160014114835d05c20b8c50c81cb06da05ac6c48377041500ce0fe8017000a08a426e840d00660e8c03186491b9210cc0668233016d018e00b80330746457a01dc00506da0ffc1b48166806700ec0968174802f00cc0fe800b0392018c01981cb002e10640418a1880d306fc07c807680671c3c0028033011607a40498069027202042d04093806603e400281bf0126365a045c00b00c600cc00b81c90115028e00281791a5a0c3a049d77113e24d7a045c0f9000a06fc20c80831b120434040c30f13e25dc2019c00b002e018c0e48229083200cc0418a19086e002c002836d06920ccc11482b7025a0f7403082db010208a40969433071e3762041c00b05c21d4c11e408180160014096835506920ffc1b4806123a2059c16d97b904ce03941d483ba8067002c00b8063039210641148033086d01b63c48446806708a415b812d0df20f7477c93232f2e376200bc00b00c607240028229077a101c019801701f201b415b8333256202043ac8a188103002c07c8305025a0b8402d825f00c2036c3bc83e12ae501b60059197006607240ff8a19122e0d0200bc00b0066018c1de80050452005c170805b04f6097c350806d060a1de40b380c1128212c482e845f1a6a18ca036c00b00c600cc00b82e104be147c203805b05ba0ef40e480050af601dc9c4806d010205e418781f51aa25eba040c3bd000a365c021977126be1b949e54077806e383c1ca8d9680db002c170823d0532245c95b403387fe090a00bc00b077a07240028a191b4207a400b8033006e01a409c83950fb21c3c223924b0c720c3a019c00b039228641de812d060a01b413d803302ce0f6403083dd016607f2019c005025a030401984b106a6114a036c00b025a07640f4833705c65bd42238789021e3cdc0b3401796da001409686a10d4a0e4c1f280932dea2704223833706c6445c3c4879d021e1f04032831902ce294c06084b109fa005a032d11d0621018e00284dc80c30014114806280b7002c17082e90479015ebd78150808b03ac07c8057008a0fb4005834906aa072c1bf805b28c6384ca0f84470bce0cac1cc83b5152236a405f806080af002c00280eb01f20dfc68e805700ca01b40ce805b28c61fac3a28e13108e07d40848ac504fa27fc560405b800a089c28c83470506111c579805b0f3a5cc4562406d844e09141b984470f820444a3187ea80cb015c07c80eb033e3c1c1778065033e521c1b94065833e34740f483730f921f04374876d2906126c7838005044e18dc138837306021f0478d87fb21c218e41d0405781f203ac0fe8f13192a067c1b987c10ff6438413c4037846e00dc02b82a301f2072c68e833880b705640684057806e055c11b804d82760b3c2d04037854a08dc0e5803726be295c30082fd06cd00de11b81fc805f002c0e582dd03fa4f0200fc00b01f20b2411c82dd05be0b2c6f781bf05de08d400f86450709007e07c8def01063a9c70785b08033002c00781c901be03ca009c4850152026432288b88017002c114800504ae00640e7829306ba0d8c01b801f088e004c03b82bf00f2013415b80fb0252274c017401f80b600dc00582570032073c03280572776007c8ec4065806e002c12b8019039e0a4c1b18365009a041a02dc0370016095c00c81cf05260d8c1b28005051e230a01bce470016095c00c84131c8a104401b805b00ba4e6c96883cd07ee311c0cc88f6806f00dc040806d00ee019400582570032073c149836306ba0014372861f055206946ac82591a79020603b806500160014b5e85290c720202036c07700ca002c12b8019039e0a4c1ae8337000a20a443a90b5034a070c036407780ca002c12b8019039e0a4c1ae8337088e518c32740658016095c00c81cf0276055c03281ed03e25d940ed40658032055c09d800b04ae073c149835d00ca4e8410b40658032055c09d800b04ae073c149835d274203bc0db84cd035100de00582570032073c723829306c60d741b2800508261044096846504ea02b403286e323a2099c3228625217a007c049812b037e03e401b40658016095c00c8e47082610440974063809e097a02bc00b04ae257c57e4019801600141f540178906099a005c0170032039c00583351c8e08c430a80650116257c02b835500c6171c726807709423114722408b9cea472c0838349011607f46fd81811c5d022e07397cb1c5e0aa418840578032039c00583350bd2391c1188057014e025404580a3046e02bc14e83012f964eec9af977107f207d43c686390ea102be11b80650032039c0058e4704620bc4057919103aa)))) (q (q (ReplayFast.packedGroup 6 0x6fc03883cb06e2068c70e401f8552055a00ec01d001608941168227037e0b1c14783c30dda095400f81b30b1a107420d8375018a113c11083c922e204dc56d888b1a6a1f8200fc01f044a08b4113828f037e0b1c1e1841f06ea03148b88137186a089401086a513823cfc4d494e08043002c0fe81cb0346286200fc403039638743a98fda803b04b41168227051e0dbc7378e7907f60ff4731918d1cb100260108009006e00367078daa801300340058009003a00840fe81cb0456005c09686a5003e040c0148e5105f6584c2e3836103563a9c3f680e92c1d00a6005802103fa072c014401f801600840fe81cb003e00a617093c0803f002c00e81cf06de12840d780c5001200840fe81cb0456005c0968e5105f6083c14888ad186a22f47538322801b002c01081fd039600a49e04009801608ac010801d001214740af83868013002c05e839d03fa072c115812d037e01f400f83ab03761464004800d05f60634b60802917b2586a00ec021006600740da81fd039617a401d82b50812097436483ce8077073c1e580190b9a4f02019c1fd0396073c096830922fa007c1e583150031008600581cf045600f4019830922fa04b41e5801900420bbc00b803a807b005c15b81bf05de044401dc3011ca236ac00b809e8067002c019822b072100ce0e7836d06de01c400ec1cf06de0a3c09683cb00320074010c2c9062900761b7819d002e0dec7378e5101ee13e419e808902ad005e00e802111b2002c00b802104aa04b41df85c504a20b6c11e402f992a0bf2010c03d000a016c0178447004200cc11481cb06da0d241ff803b02d60d4c08783dd08623724030821f28c6489201ec03d03fa00bc02d8447007a07a488b802106a600bc02f403d803a005c9e0402f804200bc002836d007a0d4c02d801d002e08a40968043038603bc0ab93c11a025e540f48067150d010e01980171b5500f6019801d007a03bc0fe85b0807b005c1a78e38805f0084019801d002e37bc73a803b2782002c171825f1b92454a010c00b005e0b8c00b8005037e00cc6f7802f00b6111c15f8337007a07a4169879b0f3a444c3e08021141a010c066805e808700bc19b805b088e0afc01e81e905a61e6c889879d0f82008450687a3100201b40878143008603c4a38842c8087050c02d8447057e00f40f482d30f3642ec0028229025a1084021883d239a28b42908a308087016c22382bf007a07a4169842700bd00f6005802f05b60eec1b18337003a005c01e93c104860da400783b3009e018403480650842018c213814300b6111c0028229025a3a3441e8043062228b48159285223901a6324806280cb00bc1b18369048611a4031c02f053e016c223833700c6017c579406382860c4407897d11451018637c86fd0801013e02d8447043e094c1618845067e1f04032402f803a005c11e802f052a013c8a783692781013e02d825f047a00bc313806322a6005c00281bf006618a40968295003a0e0c4e082bb2486013c2168def088e1b9437e80cd04aa17a403081bf1f0626bc14f8a312bbe28a2030c2bd03d2017c169404f84be08f4017862700c6454c00281bf0066005c6f7823d005e189c031801d07060af4002805b002e08a40968143088e20f451a89d306f900be00b806100c600741c1804f1bd62c34017404f803a01840318383057a097c8a989c1002e016c9218005037e00cc0278069084e37bc02f8af301760b4a02fc05b088e1b94a319082809f017c00e806100c60e0c15e825f22a6005c28f8005037e00cc114812d009e0d2403991c5084201dc03c826b03d20b4c6f7879b028642ec8e64077806e52dc70793e309d501ce12f8005025a08a40278349012a1b8c02f800d003a01840318383057a005c12a8615047a04cc9588e070c6629641358637006e383c863405f80160074030806307060b2c12f91531382016c9218017000a08a4096820100e6013c04d80950692008c61d807f04d6017a039c06900ba01ca034c6330df210b2031c00b003a04b416682eb05f5018611e8005037e016c019801d025a1a8435182fb23ca02041c18dc9006e196c30e8625085a1bf420081cb1c1e0e547838f0304263c0202dc01d025a0b241ae8393047a0bec3139382806703e41828061002e00cc11483a501f2001407382550bd204b4089805b00c627d4a0f84470196179cbab81b680c70f741c3816300c5016e03080e70dc6016ca0f8ce303de583a02dc061000a044c1148701025a18e402d949e80c71914213840f016d018607c8353045210dca19801700661d640b2849b025a0e949b5833317da090c6ec800e80b70de40694033802e0954b8f9433045200cc00783bf049d00ce00b825501f2465c0028229109e12b432282b704e608d4b528614804344740f5401d8016005c12a82e1047a34c48cb800b025a005c12a82e1047a34c40ef825f00660c143bc81e103ba008400e8005086610541f983e10c661bec134403380160b84173812d002e095411e8d3103be097c2bd8005037e05cc43c81e103ba071c010801d086600dc20a86330c8e072c1ca8e0f1dfa3c147838ef71e16033c1838277022d005e00581c9002e00cc0348061000a137420683b300ee018ca19919926d6016ca1481cb143101860058005025a0db41a58a1905c20182031c00b0392005c1d9803300d2) (q (ReplayFast.packedGroup 6 0xb2406b921d027d006e00281570046006c0138247269a207c43f94450a4a04ea011c0050046006c370804902ad008e31c81f8800b00fc002803d00361b8401d86e100465ebc653402384924e840f480230c3d0126ac585e1220100fe024812d055e072c154803e80930ae407c812d055e0372002c03d014204b41578005003d00fe21e825c800b191c01f803d01420614002403f807a028409682af007e191c126804381f2041201fc12d055e007e00f803f03ea0e041b3403f803e41ec21e8366807b006c01e801b0dc2091c3e08034807b069444e93c90f3a0b640f486e1034a4f243f5863d096a2efc0118b7680775b446b28ce2806b563412384248037006c05c4033825a0abc015c17f01a5006e0158017005e089c09682af045a0aa400d843d1c7604140e582b701f100be0178441195500be123881f0f82178421196e08057005c0ab813b21c21ffc418809d0379009e193940e800705ec32380092b7e3ecc1ac832b045e008c001974120a609646f740238c8e051a008c32b076d003eb8f8dae8017054c005400d8456002a004c1c90015000e171800a8003002c00080030392073c004800787963962000c00b000607240e7800100120f2c00785cd000e38e40e59067079a0d5446b80108013002c0048003039203e401b800d0016000c0e480090046146411580010ae61924048400582a207d40024023801206fa00ec0eb15a100260058003039e00746e5822b056e25cc0e4971f0046472c004402383960d34017401d8016000c0e481cf0002003c2e29081233d00060058003039e00042f481c9004e0f2c12e80070016072472c4007855202aa000c007003a0002003c023000618dc00385c50b9a08940e7830a8047002c00192a1092207242f4819d004607f47cf8851059d008e003801f0016000c0e781c902d2066c83785c504ce0e7c062847f20261734015932b00460f3a015d08106ae030a011c52720150076005800304560ada003c0c50006073c32a940b000e000607c800b000607240e780c50caa404c115940b20de0bcc160819d05de00dc61a80090892050c00083c7088e599c009ca3316f628e2003c00b0c8a162411d8003045608940d78361056e3152001c00b044a067400e81b9000615bc1de825b056a0f140c3800706c214742c484370c8a53841eb8449055a4a6c0fe8407081a06cc2c6846b0226081ca048421096e00ca003c01d000615bc1ba4003800606fc01183dd0dc6001c28e89f5033a005c015811300264c4429184bb258a5d841ea402b8016000c003802307864ab40df81fd029e0b2428a8f3e8047000c00381bf044a008c37d832d0056021400580030786001c9568023002e06fc196815f005606cc1478fb70606044c25b86fb0b1a08d48d88421005205340fe819d00320ecc89b8033089227d4962801280673834291852105622e1a015c00b00060f0c00392ad03fa286400181bf0046001c19686fb1a6a1764b554023801600740dc820900160894011802b05ba0944110801988320062015c58b003a000c11285e307ce1372011c00b0006001c0fe83c3255a286400582dd05c2001c00183c3037e0894011831f0642035c2c4831d023e10ca011c00b041a18dc00181bf05560f0c00392ad033a00ac01181fd002e00a408993110a3e00fc291839f192e37e2015c00b000e00ac16e8637000606fc112819d005200b40c1802903fa12dc96283b313025d84167958b085500b60ab801f29cd00a600b80328027005c0898157002600a2015c01d0006001c0ce802b2c06137400580e70c6e005c20c81a3096e00b4019c6e1021500b63f590d50f82055c00f8372805708942c480d8800f000c0df8007059200ac0a7924c8057002c00e8003023606fa010c3dd086d001e005801d000606fc0dc82b70006005c0ce800702ae45b400983ef18c1004e00b916d0e620282003c00b003a000c0df81b906da0ccc0ce800700261b84398861f0a5200b401981e902c2126a009c0170026111c55f86e50201004e07782d70871001e00b800718ea2a5c2208222800f001ca31852901de10dc86783dc800f1b84a0780ef151e01245464003801600740dc8225055e15842b480072102000c03580c7030e004c1c891dc8027002c00e8225055e15842b480072102000c03580c7230206e40ce82c904e20cac12883150c6e026418483550292047c091843303463f9c19b86e316da004c25d80512589004e371887502ad000e00e8225055e001c84085690ac21624009803d018e038c01082c90006094418a843303ce0c22010c589044a038c39b8589035e06d40108d731a6a18d2009c3cb23e2427c009400780160894157801d037206cc00c82890796001c01a81af036a00ac01d403580160894157801d00325c7c0d983e300860a2401a83cb044215a417780371c1e06849c6825904d5010e6d48daf07f6369201ec05900ba031a01dcd7306c25382019c0ff01620792014c01f18ca2ed44ce8c5e800b001401280eb02ae25b456f4021844a16242ef401d803a089411682270de21bbc376836d25ba06fc1e1802100520c4c03d80710eb205bc0c38a5280530084112822d044e06fc00e86f106ea107420f83e72456457c9b5807501490086112822d044e0dbc00e836d037e01c41e58371051e04c40058225045a089c1b7801d06da) (ReplayFast.packedGroup 5 0x2bac19b833d00222b8a00ecaeb066e0744172401b88f6005451985a90016005c562864d0dc2003452395d9056e518a00ac2a9002e04d407c80eb01e211ec2d48045037e0c3c78382c51e2219340178ac48017002c01b800b003a11ec56b80f1038a05a40e580f9149201140df88148017005c005847b172a005c005839f039600140f781fd05f9002e00a800b0c9a1b8423d801b066e0cf40b4802301de007a011c0050bd211ecaaf8a48803f00142f481cb03fa1b8417e81ef2c1e008c01d824d0c6e576200dc64d0d6636f438382a310fe2204524879d105e03bc16a82d90d1a08649fb40158016193423d81c5059e07b407780050bd21792005c1570c9a11ec2d4801516fa2f141518be1001500660068360802b5dcc0ab400d801a0012009c6150009003e0048005802e001400781e316f607b2007c01b002a003c00c80130eb20ca200dc019001e005c002949f1872111c196801b003e2b1401497ae803f0a9c37086e929ce01bc09e401b94922dec5274019802a003c00b8005044e0064016801b158a0d8400f844701da293a016c22702ae07b41b08447057e007c0e0973d03b609f40cd83810081007e113851d046e0ccc324839b27be0aba00dc227002a003c002801f02ba006a00fc005001e0054113801f06c25a64223401f800a2924153812d055e072c64a81148037044422340198572527a00ac00528c6005c00a81e303da1b84bd04015800a04b4a31800f002e0aa400c8015158a13fc0cb4019800a04b400782af087a0f2c0848fd506aa0d240e5839706660064804827f07e242341d391a9039a0d7c13280012866201475440158dc20aa482f885310da259cbd783370e7a42ec2238a91153a005409f82af1571004e324807b06661474509833b02de0f041e1828f1b922a4c5af8c34801f00140a1800f01e2004c07c8017006e179c5248ac503da0ee445d86e1008a06fc1878f0f1e0e539c21e8a47069219b404b8a530061004e00294630286005c0968037001e03c4709941f0212111c2f382af158a07b455c8a490dc20e32007c005002e004a002c00501de04b400d82af003e04b400d8227045a0abc00786e1000a03bc0738033005a015a019c12d055e1b840ab97af00a63182016ca13067615bc20b401b800a03bc0ab81c3034a003c37080e70036015c15497af278e539c3e0863b0f3a1ea46308a1300f602341b691671789006e00280ef02ae070c0d2800f0dc200b431e863916f9003e00280ef02ae003c0e181a5010e034a007c00501de00cc0ab400b865a002a002c01b044e04b41578005007a10f4007804302ae397415b8038807b001402681568047))) (q (ReplayFast.packedGroup 4 0x2d0c983913a8013004400380050bd200ac3708b7b00120284029804718c200545be400996f61b84008851b001218f400d8b7c80130014004851b000e0aa42f4838a801b0034010401d801a0e9200dc00d086d005600682b6802300449af80f901b9004600b80f516f60092003c00d000a001c0088157001607d400a819b039e006c28e8437039607f402582fc803700140038157002a066c0e7800b016a087200ac00d000e07d400285e90c7200440ab800b1322169c41a87a5002a073c0d4836127fa087200ac007002218e400285e903ea169c41a87a50026000400a81f505b2039c5098310802b00340038639000a17a40fa85a7106a1e944c8801102ae072c0fe82d901e225a40d883610405004600380050bd2055c008819b2d9d004600285e902ae002c0e7824b0429001e0f6800b03ae001400481cf002202ac00340118016075c0e78009001a055c07780dd01f21d6415b82cf1c09002e006801102ae11ec005801503da03bc15b8317004d0056002800908f6004407c8157040a03c46d54011801611ec00b801b0022005400e80d30882332a00ec6b30c9a007c05081a513e6007200fc64d0dc2091c3e0887f254e0cdc19e8035011d0056008801b002e005423d8b2902a22cccafd8b1a802304b400a800b08f60ae400b8b330b52) (q (ReplayFast.packedGroup 2 0x56fc0e5400980020074005814b17b60cf466a40018022005c00086e10dc600340854001802a5ebc0098009000200440038053003203bc6fa80050bd2527c5248c9500a900660738a131be90056bd780170012004400382a900a60ce400c801b002a31ea00dc01505720034638844521a100665ca8b710032) (ReplayFast.packedGroup 1 0x3c0038001002e00247288005003a0aa471c81cb06920b1417c800b0296000c5604009802e002419b82a91c72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36509 : (runProg 6 (evenMask 217) (s36509,get4 s36509 0) p36509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [36] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h26 h28 h30 h44 h46 h56 h64 h68 h76 h84 h90 h91 h106 h107 h114 h117 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36509 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3713,Z7801,(R u1 Z16 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4676 u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1844 u4 4) u44 44),(R (R Z5611 u106 106) u114 114),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R u56 (R u20 Z2679 20) 56),(R (R Z6800 u4 4) u68 68),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨Z296,Z3883,Z296,Z296⟩,⟨(R u7 Z1145 7),(R Z4841 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2012 71),(R (R (R Z5755 u106 106) u107 107) u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2940 57),Z6895,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z514 u27 27),Z4226,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1447,Z5000,Z1447,Z1447⟩,⟨Z2332,(R (R (R Z6015 u4 4) u44 44) u68 68),Z2332,Z2332⟩,⟨Z3211,Z7068,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z722 7),(R Z4489 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1642,(R Z5276 u106 106),Z1642,Z1642⟩,⟨(R u57 Z2509 57),(R (R Z6718 u4 4) u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3506,Z7409,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,Z7847,(R u65 Z33 65)⟩,⟨Z1044,(R Z4734 u76 76),Z1044,Z1044⟩,⟨Z1871,(R Z5642 u114 114),Z1871,Z1871⟩,⟨(R u117 Z2749 117),(R (R Z6816 u4 4) u68 68),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z327 71),(R Z3999 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u56 Z1191 56),(R (R Z4866 u76 76) u106 106),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2058,(R Z5788 u106 106),Z2058,Z2058⟩,⟨(R u121 Z2961 121),Z6940,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z632,Z4372,Z632,Z632⟩,⟨(R Z1496 u125 125),Z5029,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2402,(R Z6131 u28 28),Z2402,Z2402⟩,⟨(R Z3263 u125 125),(R Z7130 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z771,(R Z4559 u106 106),Z771,Z771⟩,⟨(R u65 Z1692 65),(R Z5515 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2582 u58 58),(R (R Z6739 u4 4) u68 68),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3568,Z7520,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1089,(R Z4773 u76 76),Z1089,Z1089⟩,⟨Z1931,(R Z5672 u107 107),Z1931,Z1931⟩,⟨(R u62 Z2790 62),(R (R (R Z6841 u4 4) u28 28) u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4043 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z4889 u76 76) u114 114),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u121 Z2128 121),(R Z5827 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z6978 u44 44),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4414,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1563,Z5227,Z1563,Z1563⟩,⟨(R Z2449 u107 107),Z6358,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3341,(R Z7249 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z808,(R Z4594 u107 107),Z808,Z808⟩,⟨Z1727,(R Z5543 u106 106),Z1727,Z1727⟩,⟨Z2643,(R (R Z6757 u4 4) u68 68),Z2643,Z2643⟩,⟨Z3615,(R Z7647 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z267,Z3861,Z267,Z267⟩,⟨Z1114,(R Z4821 u76 76),Z1114,Z1114⟩,⟨Z1969,(R (R Z5711 u106 106) u114 114),Z1969,Z1969⟩,⟨(R Z2876 u120 120),(R (R Z6864 u4 4) u68 68),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4099 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1372 91),Z4971,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R Z5958 u4 4) u68 68),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7013,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z693,Z4443,Z693,Z693⟩,⟨Z1595,Z5250,Z1595,Z1595⟩,⟨Z2487,(R Z6563 u28 28),Z2487,Z2487⟩,⟨Z3433,Z7347,Z3433,Z3433⟩⟩,⟨⟨(R u65 Z853 65),Z4631,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,Z5579,Z1788,Z1788⟩,⟨Z2662,(R (R Z6779 u4 4) u68 68),Z2662,Z2662⟩,⟨Z3663,Z7732,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,Z7810,(R u65 Z21 65)⟩,⟨(R Z943 u27 27),(R Z4689 u114 114),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1850,(R Z5617 u107 107),Z1850,Z1850⟩,⟨(R u56 Z2683 56),(R (R Z6804 u4 4) u68 68),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 Z307 7),(R Z3895 u76 76),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u71 Z1158 71),(R Z4848 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),(R (R Z5762 u106 106) u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2944 57),Z6914,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z547,(R Z4230 u114 114),Z547,Z547⟩,⟨Z1464,Z5011,Z1464,Z1464⟩,⟨(R Z2342 u125 125),Z6046,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R Z3234 u64 64),(R Z7072 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4519 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1649,Z5285,Z1649,Z1649⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6724 u4 4) u68 68),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3519,(R Z7446 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3774,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 Z1053 117),(R Z4740 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1899,(R Z5654 u107 107),Z1899,Z1899⟩,⟨(R u117 Z2761 117),(R (R Z6822 u4 4) u68 68),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4011 u76 76) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R (R Z4870 u76 76) u107 107) u114 114),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2071,(R Z5800 u107 107),Z2071,Z2071⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6957,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z644,(R Z4382 u106 106),Z644,Z644⟩,⟨(R u126 Z1530 126),(R Z5036 u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2415,(R Z6154 u44 44),Z2415,Z2415⟩,⟨(R u126 Z3302 126),Z7153,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z780,(R (R Z4566 u106 106) u114 114),Z780,Z780⟩,⟨(R u65 Z1700 65),(R Z5522 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R (R Z6743 u4 4) u68 68),Z2613,Z2613⟩,⟨Z3591,Z7550,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3828,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1098 u30 30),(R (R Z4778 u76 76) u114 114),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1948 u46 46),Z5680,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u126 Z2818 126),(R (R (R Z6845 u4 4) u28 28) u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z386 u68 68),Z4066,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4903 u76 76),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5841 u114 114),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6982 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z679,Z4419,Z679,Z679⟩,⟨Z1581,Z5236,Z1581,Z1581⟩,⟨(R Z2453 u107 107),Z6371,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3378,Z7295,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4599 u107 107) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1751,(R Z5549 u106 106),Z1751,Z1751⟩,⟨Z2647,(R (R Z6761 u4 4) u68 68),Z2647,Z2647⟩,⟨Z3619,(R Z7683 u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z284,Z3866,Z284,Z284⟩,⟨Z1121,(R Z4827 u76 76),Z1121,Z1121⟩,⟨Z1974,(R Z5723 u107 107),Z1974,Z1974⟩,⟨(R u56 Z2885 56),(R (R Z6868 u4 4) u68 68),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u26 Z450 26),Z4118,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u91 Z1376 91),(R Z4981 u106 106),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2310,(R (R Z5970 u4 4) u68 68),Z2310,Z2310⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z7021,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z700,Z4450,Z700,Z700⟩,⟨Z1606,Z5256,Z1606,Z1606⟩,⟨Z2493,(R Z6639 u44 44),Z2493,Z2493⟩,⟨Z3447,(R Z7360 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z864,Z4647,Z864,Z864⟩,⟨Z1797,(R Z5589 u107 107),Z1797,Z1797⟩,⟨Z2666,(R (R Z6785 u4 4) u68 68),Z2666,Z2666⟩,⟨Z3671,(R Z7754 u28 28),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,Z7817,(R u65 Z25 65)⟩,⟨(R Z966 u84 84),Z4702,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1858,(R Z5626 u114 114),Z1858,Z1858⟩,⟨(R (R Z2713 u114 114) u120 120),(R (R (R Z6808 u4 4) u28 28) u68 68),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z3975 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R (R Z4853 u76 76) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,(R (R Z5768 u106 106) u114 114),Z2030,Z2030⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6922 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z609,Z4236,Z609,Z609⟩,⟨(R Z1472 u30 30),(R Z5016 u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2347 u125 125),Z6102,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3254,Z7081,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z745 71),(R Z4532 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1654,Z5296,Z1654,Z1654⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6729 u4 4) u68 68),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3528,(R Z7451 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3780,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1064 117),(R Z4744 u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1905 117),Z5661,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z6830 u4 4) u68 68),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4019 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1229 u84 84),(R Z4876 u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2080 u120 120),(R (R Z5806 u107 107) u114 114),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3021 57),Z6969,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z650,(R Z4387 u107 107),Z650,Z650⟩,⟨(R u126 Z1542 126),(R Z5045 u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2429,Z6163,Z2429,Z2429⟩,⟨Z3317,(R Z7167 u44 44),Z3317,Z3317⟩⟩,⟨⟨Z794,(R Z4571 u106 106),Z794,Z794⟩,⟨Z1706,Z5527,Z1706,Z1706⟩,⟨Z2629,(R (R Z6747 u4 4) u68 68),Z2629,Z2629⟩,⟨Z3596,(R Z7562 u44 44),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3832,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R Z4813 u76 76),Z1103,Z1103⟩,⟨Z1952,(R Z5687 u114 114),Z1952,Z1952⟩,⟨(R Z2851 u53 53),(R (R (R Z6852 u4 4) u44 44) u68 68),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u1 Z401 1),Z4079,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1280 121),(R Z4927 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,Z5852,Z2207,Z2207⟩,⟨Z3107,(R Z6993 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z683,(R Z4429 u106 106),Z683,Z683⟩,⟨(R u91 Z1585 91),Z5240,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2476 u44 44) u46 46),Z6395,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3385,Z7320,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z827 1),(R Z4615 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5560 u114 114),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2652,(R (R Z6766 u4 4) u68 68),Z2652,Z2652⟩,⟨Z3635,(R Z7695 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z288,Z3875,Z288,Z288⟩,⟨Z1126,(R Z4831 u76 76),Z1126,Z1126⟩,⟨(R u7 Z1984 7),(R Z5732 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u56 Z2897 56),(R (R Z6875 u4 4) u68 68),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u26 Z459 26),Z4203,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u91 Z1388 91),Z4986,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2320 u46 46),(R (R Z5986 u4 4) u68 68),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3203 126),Z7026,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z704,Z4463,Z704,Z704⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5262 u114 114),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2499,(R Z6695 u44 44),Z2499,Z2499⟩,⟨Z3455,Z7383,Z3455,Z3455⟩⟩,⟨⟨(R u20 Z877 20),Z4654,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1816 u107 107),(R Z5598 u106 106),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u20 Z2670 20),(R (R Z6790 u4 4) u68 68),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3677,(R (R Z7763 u28 28) u44 44),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3756,(R Z7829 u44 44),(R u65 Z29 65)⟩,⟨(R u20 Z983 20),Z4708,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1867 u68 68),Z5633,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6812 u4 4) u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z3994 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R (R Z4860 u76 76) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2047 56),(R (R Z5774 u106 106) u114 114),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2953 121),Z6929,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z626,Z4251,Z626,Z626⟩,⟨Z1485,(R Z5022 u107 107),Z1485,Z1485⟩,⟨(R u126 Z2388 126),Z6114,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R Z3258 u125 125),(R Z7108 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u71 Z751 71),Z4549,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1663 1),Z5312,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2572,(R (R Z6734 u4 4) u68 68),Z2572,Z2572⟩,⟨Z3534,(R Z7508 u44 44),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3786,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,(R Z4750 u76 76),Z1077,Z1077⟩,⟨Z1924,(R (R Z5666 u106 106) u114 114),Z1924,Z1924⟩,⟨(R u62 (R u56 Z2783 56) 62),(R (R (R Z6835 u4 4) u44 44) u68 68),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4027 u76 76) u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z4883 u76 76) u114 114),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2086 57),Z5818,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3045 121),Z6973,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z654,(R Z4399 u114 114),Z654,Z654⟩,⟨Z1555,Z5222,Z1555,Z1555⟩,⟨Z2437,(R Z6278 u44 44),Z2437,Z2437⟩,⟨Z3327,(R Z7192 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z804,(R Z4586 u106 106),Z804,Z804⟩,⟨Z1720,(R Z5536 u114 114),Z1720,Z1720⟩,⟨Z2634,(R (R Z6751 u4 4) u68 68),Z2634,Z2634⟩,⟨Z3610,(R Z7633 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3854,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1107,(R (R Z4817 u76 76) u107 107),Z1107,Z1107⟩,⟨Z1957,(R Z5696 u114 114),Z1957,Z1957⟩,⟨(R u117 Z2865 117),(R (R (R Z6859 u4 4) u44 44) u68 68),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4086 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z4935,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2285,Z5868,Z2285,Z2285⟩,⟨Z3117,Z7002,Z3117,Z3117⟩⟩,⟨⟨Z687,(R Z4435 u107 107),Z687,Z687⟩,⟨(R u91 Z1590 91),Z5246,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6495 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3422,Z7336,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z845 65),Z4623,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1770,(R Z5566 u114 114),Z1770,Z1770⟩,⟨Z2658,(R (R Z6772 u4 4) u68 68),Z2658,Z2658⟩,⟨Z3649,Z7717,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z292,Z3879,Z292,Z292⟩,⟨(R u7 Z1135 7),(R Z4837 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),(R Z5741 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u56 Z2903 56) u64 64),(R (R (R Z6879 u4 4) u44 44) u68 68),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4215 u106 106),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u91 Z1392 91),(R Z4993 u107 107),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2325,(R (R Z6002 u4 4) u68 68),Z2325,Z2325⟩,⟨(R u126 Z3207 126),(R Z7043 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4474 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1637,(R Z5269 u106 106),Z1637,Z1637⟩,⟨Z2504,(R (R Z6714 u4 4) u68 68),Z2504,Z2504⟩,⟨Z3470,Z7390,Z3470,Z3470⟩⟩,⟨⟨(R u26 Z884 26),Z4668,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1821,Z5607,Z1821,Z1821⟩,⟨(R u20 Z2675 20),(R (R Z6795 u4 4) u68 68),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3707,(R Z7768 u28 28),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3715,Z7806,(R u1 Z18 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4686 u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1845,(R Z5612 u106 106),Z1845,Z1845⟩,⟨Z2680,(R (R Z6801 u4 4) u68 68),Z2680,Z2680⟩⟩,⟨⟨Z297,Z3884,Z297,Z297⟩,⟨(R u7 Z1146 7),(R (R Z4843 u76 76) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2013 71),(R (R Z5756 u106 106) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2941 57),Z6905,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z519 u27 27),Z4227,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1458,(R Z5002 u106 106),Z1458,Z1458⟩,⟨Z2334,(R (R Z6018 u4 4) u68 68),Z2334,Z2334⟩,⟨Z3231,Z7069,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z723 7),(R Z4491 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1643,(R (R Z5279 u107 107) u114 114),Z1643,Z1643⟩,⟨(R u57 Z2521 57),(R (R Z6719 u4 4) u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3509,(R Z7424 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R Z7851 u44 44),(R u65 Z34 65)⟩,⟨(R Z1046 u53 53),(R Z4737 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1873,Z5645,Z1873,Z1873⟩,⟨(R u117 Z2755 117),(R (R Z6817 u4 4) u68 68),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4002 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u20 Z1193 20),(R (R Z4867 u76 76) u106 106),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2061,(R (R Z5790 u107 107) u114 114),Z2061,Z2061⟩,⟨(R u121 Z2962 121),(R Z6949 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z635,Z4376,Z635,Z635⟩,⟨(R Z1497 u125 125),(R Z5030 u114 114),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2404,Z6134,Z2404,Z2404⟩,⟨(R u126 Z3291 126),(R Z7134 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z774,(R Z4562 u106 106),Z774,Z774⟩,⟨(R u65 Z1694 65),Z5516,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2584 u58 58),(R (R Z6740 u4 4) u68 68),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3569,(R Z7523 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3824,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1092,(R (R Z4774 u76 76) u106 106),Z1092,Z1092⟩,⟨Z1936,(R (R Z5674 u107 107) u114 114),Z1936,Z1936⟩,⟨(R u62 Z2792 62),(R (R (R Z6842 u4 4) u28 28) u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4046 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z4892 u76 76) u114 114),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5830,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6979,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4415,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1574 u27 27),(R Z5229 u114 114),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2450 u107 107),Z6359,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3372,(R Z7255 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z809 u76 76),(R Z4595 u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1729,(R Z5544 u106 106),Z1729,Z1729⟩,⟨Z2644,(R (R Z6758 u4 4) u68 68),Z2644,Z2644⟩,⟨Z3616,(R Z7649 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z268,Z3862,Z268,Z268⟩,⟨Z1115,(R Z4824 u76 76),Z1115,Z1115⟩,⟨Z1971,(R Z5715 u106 106),Z1971,Z1971⟩,⟨(R u56 Z2879 56),(R (R (R Z6865 u4 4) u44 44) u68 68),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u65 Z430 65),Z4103,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1373 91),(R Z4973 u114 114),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z5959 u4 4) u68 68),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7016,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z695,(R Z4446 u114 114),Z695,Z695⟩,⟨(R u91 Z1597 91),Z5251,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2488,(R Z6587 u44 44),Z2488,Z2488⟩,⟨Z3434,Z7348,Z3434,Z3434⟩⟩,⟨⟨(R u65 Z854 65),Z4643,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,Z5586,Z1791,Z1791⟩,⟨Z2663,(R (R Z6780 u4 4) u68 68),Z2663,Z2663⟩,⟨Z3665,(R Z7735 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R Z7812 u44 44),(R u65 Z22 65)⟩,⟨(R u91 Z954 91),(R Z4690 u114 114),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1852,(R (R Z5619 u107 107) u114 114),Z1852,Z1852⟩,⟨(R u56 (R u20 Z2684 20) 56),(R (R Z6805 u4 4) u68 68),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u7 Z308 7),(R Z3939 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1161 71),(R (R Z4849 u76 76) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),(R Z5763 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2945 57),Z6916,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R (R Z570 u4 4) u28 28) u44 44),(R Z4231 u114 114),(R (R (R Z570 u4 4) u28 28) u44 44),(R (R (R Z570 u4 4) u28 28) u44 44)⟩,⟨(R Z1469 u30 30),(R Z5013 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2344 u125 125),Z6054,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R Z3235 u64 64),Z7073,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z739 71),Z4523,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1650,(R Z5286 u114 114),Z1650,Z1650⟩,⟨(R u121 Z2547 121),(R (R Z6725 u4 4) u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3522,(R Z7447 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3775,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1054,(R (R Z4741 u76 76) u106 106),Z1054,Z1054⟩,⟨(R u117 Z1900 117),Z5655,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2764 117),(R (R Z6823 u4 4) u68 68),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4012 u76 76) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R (R Z4871 u76 76) u107 107),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2074,(R Z5801 u107 107),Z2074,Z2074⟩,⟨Z3018,Z6959,Z3018,Z3018⟩⟩,⟨⟨Z646,(R Z4383 u106 106),Z646,Z646⟩,⟨(R u126 Z1535 126),Z5037,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2418,(R Z6155 u44 44),Z2418,Z2418⟩,⟨(R u126 Z3303 126),(R Z7154 u44 44),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z782,(R (R Z4567 u106 106) u114 114),Z782,Z782⟩,⟨(R u65 Z1701 65),(R Z5523 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,(R (R (R Z6744 u4 4) u44 44) u68 68),Z2619,Z2619⟩,⟨Z3593,Z7555,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3829,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1100 u30 30),(R Z4779 u76 76),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1949 u46 46),(R Z5681 u114 114),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2825,(R (R (R Z6846 u4 4) u28 28) u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z389 1),Z4067,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4924,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5842 u114 114),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6986,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z680,Z4420,Z680,Z680⟩,⟨Z1582,(R Z5237 u106 106),Z1582,Z1582⟩,⟨Z2454,(R Z6386 u44 44),Z2454,Z2454⟩,⟨Z3380,(R Z7297 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z817 1),(R Z4602 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1759 u106 106) u114 114),(R Z5550 u106 106),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨Z2648,(R (R Z6762 u4 4) u68 68),Z2648,Z2648⟩,⟨Z3620,(R Z7691 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z285,Z3868,Z285,Z285⟩,⟨Z1123,(R (R Z4828 u76 76) u106 106),Z1123,Z1123⟩,⟨Z1975,(R Z5724 u107 107),Z1975,Z1975⟩,⟨(R u56 Z2888 56),(R (R Z6869 u4 4) u68 68),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u26 Z452 26),Z4119,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u91 Z1377 91),(R Z4982 u107 107),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2316 u46 46),(R (R Z5974 u4 4) u68 68),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3200 126),(R Z7023 u44 44),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z701,Z4451,Z701,Z701⟩,⟨Z1614,(R Z5258 u106 106),Z1614,Z1614⟩,⟨Z2495,Z6666,Z2495,Z2495⟩,⟨Z3451,Z7365,Z3451,Z3451⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R Z4649 u114 114),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R Z1813 u107 107),Z5590,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u56 Z2667 56),(R (R Z6786 u4 4) u68 68),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3672,(R Z7760 u28 28),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,(R Z7823 u44 44),(R u65 Z26 65)⟩,⟨(R u20 Z971 20),Z4703,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1861,Z5627,Z1861,Z1861⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R Z6809 u4 4) u68 68),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z3976 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),(R Z4854 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u56 Z2042 56),(R Z5769 u106 106),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2949 121),Z6923,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z620,Z4246,Z620,Z620⟩,⟨Z1475,(R Z5019 u106 106),Z1475,Z1475⟩,⟨(R u126 Z2377 126),Z6106,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3255,Z7084,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z746 71),Z4535,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1655,(R Z5301 u114 114),Z1655,Z1655⟩,⟨Z2561,(R (R Z6731 u4 4) u68 68),Z2561,Z2561⟩,⟨Z3530,(R Z7452 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3782,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1067 117),(R (R Z4745 u76 76) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1911 117),(R (R Z5663 u106 106) u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R Z6832 u4 4) u68 68),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4022 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z4877 u76 76) u114 114),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2081 u120 120),(R Z5809 u107 107),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3029 57),Z6970,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z651,Z4391,Z651,Z651⟩,⟨(R u126 Z1546 126),(R Z5046 u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2430,Z6166,Z2430,Z2430⟩,⟨Z3319,(R Z7168 u44 44),Z3319,Z3319⟩⟩,⟨⟨Z798,(R Z4582 u106 106),Z798,Z798⟩,⟨Z1712,Z5530,Z1712,Z1712⟩,⟨Z2630,(R (R Z6748 u4 4) u68 68),Z2630,Z2630⟩,⟨Z3606,Z7586,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3833,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1104,(R Z4814 u76 76),Z1104,Z1104⟩,⟨Z1954,Z5688,Z1954,Z1954⟩,⟨(R u117 Z2862 117),(R (R Z6856 u4 4) u68 68),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4082 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z4929,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2209,(R Z5855 u114 114),Z2209,Z2209⟩,⟨Z3114,(R Z6995 u28 28),Z3114,Z3114⟩⟩,⟨⟨Z684,(R Z4430 u106 106),Z684,Z684⟩,⟨(R u91 Z1586 91),(R Z5241 u114 114),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6398,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3386,Z7326,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z828 1),(R Z4618 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5561,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2655,(R (R Z6767 u4 4) u68 68),Z2655,Z2655⟩,⟨Z3639,(R Z7696 u28 28),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z289,Z3876,Z289,Z289⟩,⟨Z1127,(R (R Z4832 u76 76) u114 114),Z1127,Z1127⟩,⟨(R u7 Z1986 7),Z5736,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u56 Z2899 56) u64 64),(R (R Z6876 u4 4) u68 68),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u26 Z460 26),Z4204,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u91 Z1389 91),Z4989,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2321,(R (R (R Z5990 u4 4) u28 28) u68 68),Z2321,Z2321⟩,⟨(R u126 Z3204 126),(R Z7032 u44 44),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4464,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5266,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2501,(R Z6699 u44 44),Z2501,Z2501⟩,⟨Z3456,(R Z7384 u44 44),Z3456,Z3456⟩⟩,⟨⟨(R u26 (R u20 Z878 20) 26),Z4655,(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨(R Z1817 u107 107),Z5600,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2671 56),(R (R Z6791 u4 4) u68 68),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3679,(R (R Z7764 u28 28) u44 44),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3757,(R Z7843 u44 44),(R u65 Z30 65)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u28 28),Z4730,(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,⟨(R Z1868 u68 68),Z5636,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R Z6813 u4 4) u68 68),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z3995 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R (R Z4861 u76 76) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 Z2049 56),(R (R Z5777 u106 106) u114 114),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u121 Z2955 121),Z6931,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z628,Z4252,Z628,Z628⟩,⟨Z1487,(R (R Z5023 u107 107) u114 114),Z1487,Z1487⟩,⟨(R u126 Z2390 126),Z6122,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R Z3259 u125 125),Z7119,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z754,Z4551,Z754,Z754⟩,⟨(R u1 Z1666 1),Z5510,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2576,(R (R Z6735 u4 4) u68 68),Z2576,Z2576⟩,⟨Z3563,Z7510,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3787,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,(R Z4770 u76 76),Z1079,Z1079⟩,⟨Z1925,(R Z5667 u106 106),Z1925,Z1925⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z6837 u4 4) u68 68),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4028 u76 76) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4884 u76 76),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u57 Z2089 57),Z5821,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),Z6975,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z657,(R Z4400 u114 114),Z657,Z657⟩,⟨Z1556,Z5223,Z1556,Z1556⟩,⟨Z2441,Z6286,Z2441,Z2441⟩,⟨Z3333,Z7193,Z3333,Z3333⟩⟩,⟨⟨(R Z805 u76 76),(R Z4587 u106 106),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1723,Z5540,Z1723,Z1723⟩,⟨Z2635,(R (R Z6753 u4 4) u68 68),Z2635,Z2635⟩,⟨Z3611,(R Z7639 u44 44),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3858,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R Z4818 u76 76),Z1108,Z1108⟩,⟨Z1962,(R Z5697 u114 114),Z1962,Z1962⟩,⟨(R u117 Z2866 117),(R (R Z6860 u4 4) u68 68),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4087 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1368 91),Z4967,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2289 u106 106) u107 107),Z5907,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3118,Z7003,Z3118,Z3118⟩⟩,⟨⟨Z689,Z4439,Z689,Z689⟩,⟨(R u91 Z1591 91),Z5247,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2481,(R Z6543 u28 28),Z2481,Z2481⟩,⟨Z3424,Z7337,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z847 65),Z4624,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1773,(R Z5572 u114 114),Z1773,Z1773⟩,⟨Z2659,(R (R Z6773 u4 4) u68 68),Z2659,Z2659⟩,⟨Z3651,(R Z7723 u44 44),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z293,Z3880,Z293,Z293⟩,⟨(R u7 Z1137 7),(R Z4838 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),(R Z5742 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u56 Z2904 56) u64 64),(R (R Z6881 u4 4) u68 68),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4216 u106 106),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u91 Z1393 91),Z4994,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2326,(R (R Z6006 u4 4) u68 68),Z2326,Z2326⟩,⟨(R u126 Z3208 126),Z7046,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4475 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1638,(R Z5270 u106 106),Z1638,Z1638⟩,⟨Z2505,(R (R Z6715 u4 4) u68 68),Z2505,Z2505⟩,⟨Z3472,Z7391,Z3472,Z3472⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4670,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1824,(R (R Z5608 u106 106) u107 107),Z1824,Z1824⟩,⟨(R u20 Z2676 20),(R (R (R Z6796 u4 4) u28 28) u68 68),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3708,Z7774,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R Z7808 u44 44),(R u65 Z19 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4687 u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1846,(R Z5615 u106 106),Z1846,Z1846⟩,⟨(R u20 Z2681 20),(R (R (R Z6802 u4 4) u44 44) u68 68),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z298,Z3885,Z298,Z298⟩,⟨(R u7 Z1148 7),(R Z4844 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),(R (R Z5759 u106 106) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2942 57),Z6908,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u91 Z531 91),Z4228,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1459,Z5004,Z1459,Z1459⟩,⟨Z2336,(R (R Z6022 u4 4) u68 68),Z2336,Z2336⟩,⟨(R Z3232 u64 64),Z7070,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4508,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1644,(R Z5283 u107 107),Z1644,Z1644⟩,⟨(R u57 Z2522 57),(R (R Z6720 u4 4) u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3512,(R Z7434 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨(R Z1049 u53 53),(R Z4738 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1893,Z5652,Z1893,Z1893⟩,⟨(R u117 Z2757 117),(R (R Z6818 u4 4) u68 68),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4007 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z4868 u76 76) u107 107),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2067,(R Z5794 u107 107),Z2067,Z2067⟩,⟨(R u121 Z2963 121),Z6953,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z638,Z4377,Z638,Z638⟩,⟨(R Z1498 u125 125),Z5031,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2407,Z6146,Z2407,Z2407⟩,⟨(R u126 Z3293 126),(R Z7135 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z777,(R Z4563 u106 106),Z777,Z777⟩,⟨(R u65 Z1695 65),Z5519,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2585 u58 58),(R (R Z6741 u4 4) u68 68),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3570,(R Z7529 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3826,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1095,(R (R Z4775 u76 76) u107 107),Z1095,Z1095⟩,⟨Z1937,(R Z5678 u107 107),Z1937,Z1937⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R (R Z6843 u4 4) u28 28) u68 68),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4055,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1253 57),(R (R Z4893 u76 76) u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5837,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3071,Z6980,Z3071,Z3071⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4416,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1579 u27 27),Z5233,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2451,(R Z6362 u28 28),Z2451,Z2451⟩,⟨Z3373,(R Z7288 u44 44),Z3373,Z3373⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4597 u107 107) u114 114),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1735,(R (R Z5545 u106 106) u114 114),Z1735,Z1735⟩,⟨Z2645,(R (R Z6759 u4 4) u68 68),Z2645,Z2645⟩,⟨Z3617,Z7665,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z269,Z3863,Z269,Z269⟩,⟨Z1118,(R Z4825 u76 76),Z1118,Z1118⟩,⟨Z1972,(R Z5716 u106 106),Z1972,Z1972⟩,⟨(R u56 Z2881 56),(R (R Z6866 u4 4) u68 68),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u65 Z431 65),Z4114,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1374 91),Z4977,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z5962 u4 4) u68 68),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7019,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z696,(R Z4447 u114 114),Z696,Z696⟩,⟨(R u91 Z1598 91),(R Z5252 u114 114),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2489,(R Z6615 u44 44),Z2489,Z2489⟩,⟨Z3439,(R Z7356 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u65 Z856 65),Z4644,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1792,Z5587,Z1792,Z1792⟩,⟨Z2664,(R (R Z6782 u4 4) u68 68),Z2664,Z2664⟩,⟨Z3666,(R Z7742 u28 28),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R Z7813 u44 44),(R u65 Z23 65)⟩,⟨(R u91 Z958 91),(R Z4691 u114 114),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1855,(R Z5623 u107 107),Z1855,Z1855⟩,⟨(R u56 (R u20 Z2685 20) 56),(R (R Z6806 u4 4) u68 68),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u7 Z309 7),Z3955,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),(R (R Z4850 u76 76) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),(R Z5766 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2946 57),Z6918,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R Z4232 u114 114),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨(R Z1470 u30 30),(R Z5014 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2345 u125 125),Z6058,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3245,(R Z7078 u44 44),Z3245,Z3245⟩⟩,⟨⟨(R u71 Z740 71),Z4527,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1651,Z5290,Z1651,Z1651⟩,⟨(R u121 Z2548 121),(R (R Z6726 u4 4) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3524,(R Z7448 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3776,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u117 Z1056 117),(R (R Z4742 u76 76) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1902,(R Z5657 u114 114),Z1902,Z1902⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R (R Z6825 u4 4) u44 44) u68 68),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4014 u76 76) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1210,(R (R Z4874 u76 76) u107 107),Z1210,Z1210⟩,⟨(R Z2077 u120 120),(R (R Z5802 u107 107) u114 114),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3019 57),Z6964,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z647,(R Z4384 u106 106),Z647,Z647⟩,⟨(R u126 Z1536 126),Z5040,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2426,Z6158,Z2426,Z2426⟩,⟨(R u126 Z3306 126),Z7155,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z787,(R (R Z4568 u106 106) u114 114),Z787,Z787⟩,⟨(R u65 Z1703 65),Z5524,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,(R (R Z6745 u4 4) u68 68),Z2620,Z2620⟩,⟨Z3594,(R Z7557 u44 44),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z194,Z3830,Z194,Z194⟩,⟨(R Z1101 u30 30),(R Z4782 u76 76),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1950 u46 46),Z5682,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 Z2830 56),(R (R (R Z6847 u4 4) u28 28) u68 68),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u1 Z392 1),Z4071,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4925,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2202,Z5845,Z2202,Z2202⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6988 u44 44),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z681,Z4422,Z681,Z681⟩,⟨Z1583,(R Z5238 u107 107),Z1583,Z1583⟩,⟨Z2463,Z6390,Z2463,Z2463⟩,⟨Z3382,Z7298,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z823 1),(R Z4603 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1760 u106 106),(R (R Z5553 u107 107) u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2649,(R (R Z6764 u4 4) u68 68),Z2649,Z2649⟩,⟨Z3632,(R Z7692 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z286,Z3873,Z286,Z286⟩,⟨Z1124,(R (R Z4829 u76 76) u107 107),Z1124,Z1124⟩,⟨Z1976,(R Z5726 u114 114),Z1976,Z1976⟩,⟨(R u56 Z2890 56),(R (R Z6872 u4 4) u68 68),(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨Z453,Z4199,Z453,Z453⟩,⟨(R u91 Z1378 91),Z4983,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2318 u46 46),(R (R Z5978 u4 4) u68 68),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3201 126),Z7024,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z702,Z4452,Z702,Z702⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5259 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2497,(R Z6675 u44 44),Z2497,Z2497⟩,⟨Z3452,Z7375,Z3452,Z3452⟩⟩,⟨⟨(R u26 Z873 26),(R Z4650 u114 114),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1814,(R Z5592 u114 114),Z1814,Z1814⟩,⟨Z2668,(R (R Z6788 u4 4) u68 68),Z2668,Z2668⟩,⟨Z3674,(R Z7761 u28 28),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3752,(R Z7827 u44 44),(R u65 Z27 65)⟩,⟨(R u20 Z974 20),Z4704,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1865,Z5630,Z1865,Z1865⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R Z6810 u4 4) u68 68),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z3982 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),(R Z4857 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2044 56),(R Z5772 u106 106),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2951 121),Z6926,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z621,Z4247,Z621,Z621⟩,⟨Z1476,(R Z5020 u106 106),Z1476,Z1476⟩,⟨(R u126 Z2382 126),Z6110,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3256,(R Z7085 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z748 71),Z4547,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1656,(R Z5302 u114 114),Z1656,Z1656⟩,⟨Z2563,(R (R Z6732 u4 4) u68 68),Z2563,Z2563⟩,⟨Z3531,(R Z7484 u44 44),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3783,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1070,(R Z4746 u76 76),Z1070,Z1070⟩,⟨(R u117 Z1914 117),(R Z5664 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z6833 u4 4) u68 68),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4023 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4881 u76 76),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2082 u120 120),(R Z5816 u107 107),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3030 57),Z6971,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z652,Z4394,Z652,Z652⟩,⟨(R Z1547 u90 90),Z5049,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2431,Z6247,Z2431,Z2431⟩,⟨Z3321,Z7173,Z3321,Z3321⟩⟩,⟨⟨Z799,(R Z4583 u106 106),Z799,Z799⟩,⟨Z1714,(R Z5532 u106 106),Z1714,Z1714⟩,⟨Z2632,(R (R Z6749 u4 4) u68 68),Z2632,Z2632⟩,⟨Z3608,(R Z7627 u44 44),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3835,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R Z4815 u76 76),Z1105,Z1105⟩,⟨Z1955,Z5691,Z1955,Z1955⟩,⟨(R u117 Z2863 117),(R (R Z6857 u4 4) u68 68),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4083 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z4930,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2210 u44 44),(R Z5856 u114 114),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3115,(R Z6996 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z685,(R Z4431 u106 106),Z685,Z685⟩,⟨Z1588,Z5242,Z1588,Z1588⟩,⟨(R (R Z2478 u46 46) u64 64),Z6450,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3388,Z7332,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z840 65),(R Z4619 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5564,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2656,(R (R (R Z6769 u4 4) u28 28) u68 68),Z2656,Z2656⟩,⟨Z3644,Z7710,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z290,Z3877,Z290,Z290⟩,⟨Z1128,(R Z4833 u76 76),Z1128,Z1128⟩,⟨(R u7 Z1987 7),Z5737,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u56 Z2900 56) u64 64),(R (R Z6877 u4 4) u68 68),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4211,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1390 91),Z4991,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2322,(R (R Z5994 u4 4) u68 68),Z2322,Z2322⟩,⟨(R u126 Z3205 126),Z7036,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4466,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1634,Z5267,Z1634,Z1634⟩,⟨Z2502,Z6702,Z2502,Z2502⟩,⟨Z3458,Z7386,Z3458,Z3458⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z4666,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1818,(R Z5602 u114 114),Z1818,Z1818⟩,⟨(R u56 Z2672 56),(R (R Z6793 u4 4) u68 68),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3689,(R Z7766 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3758,(R Z7844 u44 44),(R u65 Z31 65)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),Z4731,(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨(R Z1869 u68 68),(R Z5638 u114 114),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u117 Z2746 117),(R (R (R Z6814 u4 4) u44 44) u68 68),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z325 71),(R Z3996 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1177,(R (R (R Z4862 u76 76) u106 106) u114 114),Z1177,Z1177⟩,⟨Z2052,(R (R Z5778 u106 106) u114 114),Z2052,Z2052⟩,⟨(R u121 Z2956 121),Z6934,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z629,Z4370,Z629,Z629⟩,⟨Z1490,(R Z5024 u107 107),Z1490,Z1490⟩,⟨(R u126 Z2394 126),Z6127,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R Z3260 u125 125),(R Z7124 u44 44),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z758,(R (R Z4554 u106 106) u107 107),Z758,Z758⟩,⟨(R u1 Z1672 1),(R Z5511 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2579,(R (R Z6737 u4 4) u68 68),Z2579,Z2579⟩,⟨Z3564,(R Z7512 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3789,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1082,(R Z4771 u76 76),Z1082,Z1082⟩,⟨Z1928,(R Z5670 u106 106),Z1928,Z1928⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R (R Z6839 u4 4) u28 28) u68 68),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4030 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1235,(R Z4887 u76 76),Z1235,Z1235⟩,⟨(R u57 Z2095 57),(R Z5823 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6976,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z663,Z4403,Z663,Z663⟩,⟨Z1557,Z5224,Z1557,Z1557⟩,⟨Z2443,(R Z6311 u28 28),Z2443,Z2443⟩,⟨Z3335,Z7213,Z3335,Z3335⟩⟩,⟨⟨(R Z806 u76 76),(R Z4590 u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1724,Z5541,Z1724,Z1724⟩,⟨Z2640,(R (R (R Z6754 u4 4) u28 28) u68 68),Z2640,Z2640⟩,⟨Z3613,Z7641,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3859,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1112,(R Z4819 u76 76),Z1112,Z1112⟩,⟨Z1963,Z5700,Z1963,Z1963⟩,⟨Z2868,(R (R Z6861 u4 4) u68 68),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z424 65),Z4091,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1369 91),Z4968,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z5931,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3119,Z7006,Z3119,Z3119⟩⟩,⟨⟨Z690,Z4440,Z690,Z690⟩,⟨(R u91 Z1592 91),(R Z5248 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2482,(R (R Z6554 u28 28) u44 44),Z2482,Z2482⟩,⟨Z3425,Z7338,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z849 65),(R Z4627 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1779,(R Z5575 u114 114),Z1779,Z1779⟩,⟨Z2660,(R (R Z6774 u4 4) u68 68),Z2660,Z2660⟩,⟨Z3653,(R Z7728 u44 44),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z294,Z3881,Z294,Z294⟩,⟨(R u7 Z1141 7),(R (R Z4839 u76 76) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),Z5745,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2938 57),Z6889,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4220 u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u91 Z1427 91),(R Z4996 u114 114),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2328,(R (R Z6010 u4 4) u68 68),Z2328,Z2328⟩,⟨(R u126 Z3209 126),Z7053,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4478 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1640,(R (R Z5271 u106 106) u114 114),Z1640,Z1640⟩,⟨Z2506,(R (R Z6716 u4 4) u68 68),Z2506,Z2506⟩,⟨Z3475,(R Z7393 u44 44),Z3475,Z3475⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4671,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1830,(R Z5609 u106 106),Z1830,Z1830⟩,⟨(R u56 Z2677 56),(R (R Z6797 u4 4) u68 68),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3710,(R Z7792 u44 44),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3722,Z7809,(R u65 Z20 65)⟩,⟨Z917,(R Z4688 u114 114),Z917,Z917⟩,⟨Z1849,(R Z5616 u106 106),Z1849,Z1849⟩,⟨(R u20 Z2682 20),(R (R Z6803 u4 4) u68 68),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z302 7),Z3886,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1149 7),(R Z4847 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),(R Z5761 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2943 57),Z6911,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4229 u114 114),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1461,(R Z5006 u114 114),Z1461,Z1461⟩,⟨Z2339,(R (R Z6026 u4 4) u68 68),Z2339,Z2339⟩,⟨(R Z3233 u64 64),Z7071,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4515 u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1646,(R Z5284 u107 107),Z1646,Z1646⟩,⟨(R Z2530 u53 53),(R (R (R Z6721 u4 4) u28 28) u68 68),(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3517,(R Z7445 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1051,(R Z4739 u76 76),Z1051,Z1051⟩,⟨(R Z1894 u53 53),(R Z5653 u106 106),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2758 117),(R (R (R Z6819 u4 4) u28 28) u68 68),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4010 u76 76) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 Z1197 56),(R (R Z4869 u76 76) u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2069,(R (R Z5796 u107 107) u114 114),Z2069,Z2069⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6955 u44 44),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z641,Z4379,Z641,Z641⟩,⟨(R Z1499 u125 125),Z5034,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2413,Z6150,Z2413,Z2413⟩,⟨(R u126 Z3294 126),(R Z7141 u44 44),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z778,(R Z4564 u106 106),Z778,Z778⟩,⟨(R u65 Z1698 65),Z5521,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2586 u58 58),(R (R Z6742 u4 4) u68 68),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3589,Z7544,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3827,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1097 u30 30),(R Z4777 u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1945 u46 46),(R Z5679 u107 107),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R (R (R Z6844 u4 4) u28 28) u44 44) u68 68),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4056,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1254 57),(R Z4896 u76 76),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5838 u114 114),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6981,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4418,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u91 Z1580 91),Z5235,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2452 u107 107),Z6366,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3375,(R Z7289 u44 44),Z3375,Z3375⟩⟩,⟨⟨Z811,(R (R Z4598 u107 107) u114 114),Z811,Z811⟩,⟨Z1739,(R Z5546 u106 106),Z1739,Z1739⟩,⟨Z2646,(R (R (R Z6760 u4 4) u44 44) u68 68),Z2646,Z2646⟩,⟨Z3618,Z7673,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z270,Z3864,Z270,Z270⟩,⟨Z1119,(R Z4826 u76 76),Z1119,Z1119⟩,⟨Z1973,(R (R Z5719 u107 107) u114 114),Z1973,Z1973⟩,⟨(R u56 Z2884 56),(R (R Z6867 u4 4) u68 68),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z440,Z4115,Z440,Z440⟩,⟨(R u91 Z1375 91),Z4979,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2295,(R (R Z5966 u4 4) u68 68),Z2295,Z2295⟩,⟨(R u62 Z3181 62),Z7020,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z699,(R Z4448 u114 114),Z699,Z699⟩,⟨Z1603,Z5253,Z1603,Z1603⟩,⟨Z2491,Z6622,Z2491,Z2491⟩,⟨Z3446,(R Z7357 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z859,Z4646,Z859,Z859⟩,⟨Z1794,(R Z5588 u106 106),Z1794,Z1794⟩,⟨Z2665,(R (R (R Z6783 u4 4) u28 28) u68 68),Z2665,Z2665⟩,⟨Z3670,(R Z7743 u28 28),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,Z7815,(R u65 Z24 65)⟩,⟨(R u91 Z961 91),(R Z4692 u114 114),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1856,Z5625,Z1856,Z1856⟩,⟨Z2700,(R (R Z6807 u4 4) u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z317 7),(R Z3974 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R Z4852 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),(R Z5767 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),Z6920,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z599,Z4235,Z599,Z599⟩,⟨(R Z1471 u30 30),(R (R Z5015 u106 106) u114 114),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2346 u125 125),Z6079,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3246,Z7080,Z3246,Z3246⟩⟩,⟨⟨(R u71 Z742 71),(R Z4531 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1652,(R Z5292 u114 114),Z1652,Z1652⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z6727 u4 4) u44 44) u68 68),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3527,(R Z7450 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3778,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u117 Z1058 117),(R Z4743 u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1903 117),Z5658,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R (R Z6829 u4 4) u28 28) u68 68),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z334,(R Z4018 u76 76),Z334,Z334⟩,⟨Z1222,(R (R Z4875 u76 76) u107 107),Z1222,Z1222⟩,⟨(R Z2079 u120 120),(R (R Z5805 u107 107) u114 114),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3020 57),Z6965,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z649,(R Z4386 u107 107),Z649,Z649⟩,⟨(R u126 Z1541 126),(R Z5042 u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2427,Z6162,Z2427,Z2427⟩,⟨(R Z3315 u120 120),(R Z7159 u44 44),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z788,(R Z4570 u106 106),Z788,Z788⟩,⟨(R u65 Z1704 65),(R Z5526 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,(R (R Z6746 u4 4) u68 68),Z2623,Z2623⟩,⟨Z3595,Z7559,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3831,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1102 u30 30),(R Z4783 u76 76),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1951,Z5685,Z1951,Z1951⟩,⟨(R u56 Z2831 56),(R (R Z6849 u4 4) u68 68),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u1 Z398 1),Z4076,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z4926,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2204,Z5846,Z2204,Z2204⟩,⟨Z3105,Z6990,Z3105,Z3105⟩⟩,⟨⟨Z682,Z4427,Z682,Z682⟩,⟨(R u91 Z1584 91),Z5239,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6394,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3384,Z7314,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z825 1),(R Z4614 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1761 u114 114),(R Z5557 u107 107),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2651,(R (R Z6765 u4 4) u68 68),Z2651,Z2651⟩,⟨Z3633,(R Z7694 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z287,Z3874,Z287,Z287⟩,⟨Z1125,(R Z4830 u76 76),Z1125,Z1125⟩,⟨(R u7 Z1981 7),Z5730,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u56 Z2894 56),(R (R (R Z6874 u4 4) u44 44) u68 68),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u26 Z456 26),Z4200,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u91 Z1386 91),(R Z4985 u114 114),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2319 u46 46),(R (R Z5982 u4 4) u68 68),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 Z3202 126),Z7025,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z703,Z4462,Z703,Z703⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5261,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2498,(R Z6694 u44 44),Z2498,Z2498⟩,⟨Z3454,Z7377,Z3454,Z3454⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z4651 u114 114),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R Z1815 u107 107),Z5596,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2669,(R (R (R Z6789 u4 4) u44 44) u68 68),Z2669,Z2669⟩,⟨Z3675,(R Z7762 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3753,(R Z7828 u44 44),(R u65 Z28 65)⟩,⟨(R u20 Z977 20),Z4707,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1866 u68 68),(R Z5632 u114 114),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R Z2716 u84 84) u114 114),(R (R Z6811 u4 4) u68 68),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u71 Z321 71),(R Z3983 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R Z4858 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2046 56),(R Z5773 u106 106),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u121 Z2952 121),Z6927,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z625,Z4248,Z625,Z625⟩,⟨Z1479,(R Z5021 u107 107),Z1479,Z1479⟩,⟨(R u126 Z2384 126),Z6111,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3257,Z7093,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z749 71),Z4548,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1658,Z5305,Z1658,Z1658⟩,⟨Z2570,(R (R Z6733 u4 4) u68 68),Z2570,Z2570⟩,⟨Z3533,(R Z7502 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3784,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R Z4749 u76 76),Z1076,Z1076⟩,⟨Z1919,(R Z5665 u106 106),Z1919,Z1919⟩,⟨Z2772,(R (R Z6834 u4 4) u68 68),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4026 u76 76) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1232 u120 120),(R Z4882 u76 76),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2083,(R Z5817 u114 114),Z2083,Z2083⟩,⟨(R u57 Z3032 57),(R Z6972 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z653,Z4396,Z653,Z653⟩,⟨Z1553,Z5056,Z1553,Z1553⟩,⟨Z2435,Z6271,Z2435,Z2435⟩,⟨Z3326,Z7179,Z3326,Z3326⟩⟩,⟨⟨Z800,(R Z4584 u106 106),Z800,Z800⟩,⟨Z1717,Z5534,Z1717,Z1717⟩,⟨Z2633,(R (R Z6750 u4 4) u68 68),Z2633,Z2633⟩,⟨Z3609,(R Z7629 u44 44),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3840,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1106,(R (R Z4816 u76 76) u106 106),Z1106,Z1106⟩,⟨Z1956,(R Z5693 u114 114),Z1956,Z1956⟩,⟨(R u117 Z2864 117),(R (R Z6858 u4 4) u68 68),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4084 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z4931 u114 114),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2212 u44 44),(R Z5862 u114 114),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3116,(R Z7000 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z686,(R Z4434 u107 107),Z686,Z686⟩,⟨Z1589,Z5245,Z1589,Z1589⟩,⟨(R (R Z2479 u44 44) u64 64),Z6471,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3390,Z7334,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z843 65),Z4621,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z5565,Z1765,Z1765⟩,⟨Z2657,(R (R Z6771 u4 4) u68 68),Z2657,Z2657⟩,⟨Z3645,Z7716,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z291,Z3878,Z291,Z291⟩,⟨(R u7 Z1132 7),(R Z4836 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),(R Z5738 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u56 Z2902 56) u64 64),(R (R (R Z6878 u4 4) u44 44) u68 68),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4212,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u91 Z1391 91),(R Z4992 u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2323,(R (R Z5998 u4 4) u68 68),Z2323,Z2323⟩,⟨(R u126 Z3206 126),Z7038,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4467,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1635,(R (R Z5268 u106 106) u107 107),Z1635,Z1635⟩,⟨Z2503,(R (R Z6713 u4 4) u68 68),Z2503,Z2503⟩,⟨Z3469,Z7387,Z3469,Z3469⟩⟩,⟨⟨(R u26 Z882 26),Z4667,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1819,Z5603,Z1819,Z1819⟩,⟨(R u56 (R u20 Z2673 20) 56),(R (R Z6794 u4 4) u68 68),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3696,(R Z7767 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3759,(R Z7845 u44 44),(R u65 Z32 65)⟩,⟨Z1023,Z4732,Z1023,Z1023⟩,⟨(R Z1870 u68 68),(R Z5641 u114 114),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u117 Z2748 117),(R (R Z6815 u4 4) u68 68),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z326 71),(R Z3998 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,(R (R Z4863 u76 76) u106 106),Z1182,Z1182⟩,⟨Z2057,(R Z5781 u106 106),Z2057,Z2057⟩,⟨(R u121 Z2957 121),(R Z6936 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z631,Z4371,Z631,Z631⟩,⟨(R Z1495 u125 125),(R Z5027 u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2401,(R Z6130 u28 28),Z2401,Z2401⟩,⟨(R Z3261 u125 125),(R Z7129 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z770,(R (R Z4555 u106 106) u107 107),Z770,Z770⟩,⟨(R u65 Z1689 65),Z5513,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2581 u58 58),(R (R (R Z6738 u4 4) u28 28) u68 68),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3566,(R Z7518 u44 44),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,Z3821,Z88,Z88⟩,⟨Z1088,(R Z4772 u76 76),Z1088,Z1088⟩,⟨Z1930,(R Z5671 u106 106),Z1930,Z1930⟩,⟨(R u62 Z2789 62),(R (R (R Z6840 u4 4) u28 28) u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4042 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z4888 u76 76),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u121 Z2126 121),(R Z5826 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3055 121),Z6977,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z673 u30 30),Z4404,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1562,(R Z5225 u106 106),Z1562,Z1562⟩,⟨(R Z2448 u107 107),Z6354,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3337,Z7247,Z3337,Z3337⟩⟩,⟨⟨(R Z807 u76 76),(R Z4591 u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1726,(R (R Z5542 u106 106) u107 107),Z1726,Z1726⟩,⟨Z2642,(R (R Z6756 u4 4) u68 68),Z2642,Z2642⟩,⟨Z3614,(R Z7646 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z247,Z3860,Z247,Z247⟩,⟨Z1113,(R (R Z4820 u76 76) u114 114),Z1113,Z1113⟩,⟨Z1966,(R (R Z5708 u106 106) u107 107),Z1966,Z1966⟩,⟨Z2869,(R (R Z6863 u4 4) u68 68),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z427 65),Z4095,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1370 91),(R Z4969 u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R Z5954 u4 4) u68 68),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3120,Z7010,Z3120,Z3120⟩⟩,⟨⟨Z692,Z4442,Z692,Z692⟩,⟨Z1594,(R Z5249 u107 107),Z1594,Z1594⟩,⟨Z2485,(R Z6562 u28 28),Z2485,Z2485⟩,⟨Z3427,Z7342,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z851 65),(R Z4628 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,(R Z5576 u114 114),Z1787,Z1787⟩,⟨Z2661,(R (R Z6777 u4 4) u68 68),Z2661,Z2661⟩,⟨Z3656,(R Z7729 u44 44),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z295,Z3882,Z295,Z295⟩,⟨(R u7 Z1143 7),(R (R Z4840 u76 76) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2010 71),Z5752,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2939 57),(R Z6891 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4223,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z4997,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2330,(R (R (R Z6014 u4 4) u44 44) u68 68),Z2330,Z2330⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7058 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4486,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1641,(R Z5275 u106 106),Z1641,Z1641⟩,⟨Z2507,(R (R Z6717 u4 4) u68 68),Z2507,Z2507⟩,⟨Z3505,Z7408,Z3505,Z3505⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z4675 u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R (R Z1843 u4 4) u44 44),(R Z5610 u106 106),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨(R u56 Z2678 56),(R (R Z6799 u4 4) u68 68),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3712,(R Z7799 u44 44),Z3712,Z3712⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36509 ok36509)
