import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s17717 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7969669061156398088212) (lf 90117) (lf 90117)) (lf 11215908654132681342992) (lf 6241869901) (lf 3383707)) (node (node (lf 1433735) (lf 7969885240535582031904) (lf 1433735) (lf 1433735)) (lf 11732696719070832476190) (lf 974931) (lf 981886979388424203)) (node (lf 120407194837147) (lf 5436416069) (lf 3187075) (lf 12885426216)) (node (lf 1466531) (lf 1728595) (lf 3440961) (lf 139651667968076))) (node (node (node (lf 1597579) (lf 7969903248337021779988) (lf 1597579) (lf 1597579)) (lf 169332575739954) (lf 8523604047) (lf 85770967367708)) (node (node (lf 14026940557) (lf 972878686393663536) (lf 14026940557) (lf 14026940557)) (lf 1581121) (lf 8121147479) (lf 1116998269764829248)) (node (lf 86322065875085) (lf 13893198019) (lf 3293455) (lf 12482723892)) (node (lf 162730942472230) (lf 14497259668) (lf 3211601) (lf 136354877866086))) (node (node (node (lf 1188989886728896516) (lf 972878684648833046) (lf 1188989886728896516) (lf 1188989886728896516)) (lf 1107986675349635222) (lf 1585317652275527712) (lf 94561490010123)) (node (node (lf 1220629) (lf 999917876880851032) (lf 1220629) (lf 1220629)) (lf 9445602264933595545776) (lf 17249018073) (lf 139646433148939)) (node (lf 4228112407) (lf 1695823) (lf 3522845) (lf 17046683700)) (node (lf 1351139264859291660) (lf 729175) (lf 3539291) (lf 666609715228344332))) (node (node (node (lf 112711552966797) (lf 999900282681540634) (lf 112711552966797) (lf 112711552966797)) (lf 855787295844221082) (lf 1949866) (lf 119852807651339)) (node (lf 2214780949) (lf 12027664488512367419458) (lf 14093884496544902398014) (lf 10469408796)) (node (lf 4362346525) (lf 14966972619) (lf 3391797) (lf 116561118134336)) (node (lf 7449468967) (lf 1794139) (lf 3408249) (lf 828755799320117260)))) (node (node (node (node (lf 286731) (lf 7969714097152671875092) (lf 286731) (lf 286731)) (lf 97318457409680) (lf 761885) (lf 3539327)) (node (node (lf 1695919) (lf 891813892429758502) (lf 1695919) (lf 1695919)) (lf 140200686117051) (lf 679987) (lf 12483387450)) (node (lf 120409073901723) (lf 14027399367) (lf 3350935) (lf 704552)) (node (lf 1417379) (lf 14698586323) (lf 3227973) (lf 136353669906516))) (node (node (node (lf 7158066364012550996100) (lf 6125039690877872898070) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12416606375) (lf 139652943790238) (lf 10469212171)) (node (node (lf 1204243) (lf 7674737344151785357360) (lf 1204243) (lf 1204243)) (lf 175926222913568) (lf 17114800375) (lf 13422911560)) (node (lf 103914386137229) (lf 44535388921925) (lf 3293463) (lf 13690830900)) (node (lf 10994520702000933650442) (lf 47834326425623) (lf 3391829) (lf 720657312494387220))) (node (node (node (lf 352267) (lf 7674737329858134196246) (lf 352267) (lf 352267)) (lf 16644571321) (lf 61029808136231) (lf 981879282806915083)) (node (node (lf 46732801187861) (lf 972891874627551300) (lf 46732801187861) (lf 46732801187861)) (lf 5033730115) (lf 1153058410315055288) (lf 1144034161180262490)) (node (lf 10805829783) (lf 7449747535) (lf 3260711) (lf 112162668904506)) (node (lf 11611234445) (lf 729173) (lf 3440993) (lf 7969660049559096819724))) (node (node (node (lf 7527046286980775231620) (lf 7305658338692754096160) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 12953559227) (lf 1957999) (lf 1138740)) (node (lf 729111) (lf 113812943986883) (lf 141304358756543) (lf 7822338307344378200092)) (node (lf 106113677910173) (lf 16040845519) (lf 3522869) (lf 112163608428616)) (node (lf 12819243183) (lf 104576584825608357357895706) (lf 3506553) (lf 7969759128750899150860)))) (node (node (node (node (lf 9518817198302440800260) (lf 101165002424340) (lf 9518817198302440800260) (lf 9518817198302440800260)) (lf 1466419) (lf 1826911) (lf 102263641554955)) (node (node (lf 270353) (lf 7969885243834116915238) (lf 270353) (lf 270353)) (lf 140200686117039) (lf 1728691) (lf 900825487650652224)) (node (lf 8043618172539877081226) (lf 1663051) (lf 3211529) (lf 11543150636)) (node (lf 56628003282983) (lf 14698569875) (lf 3293511) (lf 1144040757645852758))) (node (node (node (lf 10000375941) (lf 7969714098252183502870) (lf 10000375941) (lf 10000375941)) (lf 16577405095) (lf 6376103969) (lf 9060122664)) (node (node (lf 12013707411) (lf 999903583229689918) (lf 12013707411) (lf 12013707411)) (lf 141300197744825) (lf 2023655) (lf 116557292945492)) (node (lf 846763051944411276) (lf 42336231399437) (lf 3244315) (lf 119852807929908)) (node (lf 12550791339) (lf 103367511432038939215151174) (lf 3539285) (lf 5534689831825006821388))) (node (node (node (lf 1400971) (lf 8191327228716233981974) (lf 1400971) (lf 1400971)) (lf 11585104751532957909018) (lf 131407143297191) (lf 105562176487476)) (node (node (lf 116558702747794) (lf 8191327255104513048646) (lf 116558702747794) (lf 116558702747794)) (lf 14161633475) (lf 893021) (lf 16644104312)) (node (lf 12819095707) (lf 6375989319) (lf 3195179) (lf 119859250413626)) (node (lf 3288719403) (lf 991321) (lf 3244399) (lf 828744804203675660))) (node (node (node (lf 9961593105864873607178) (lf 7969786161343779700768) (lf 9961593105864873607178) (lf 9961593105864873607178)) (lf 12953559197) (lf 13503584176538181550126) (lf 864793392096739386)) (node (lf 1261056276323024916) (lf 1035937878814244998) (lf 1153061708850118878) (lf 1116978477548617756)) (node (lf 864779649745649808) (lf 114912858317001) (lf 3506491) (lf 1117002666804428872)) (node (lf 16040452267) (lf 122610245001371) (lf 3375485) (lf 909828289194442764)))) (node (node (node (node (lf 1597573) (lf 7969849205141493235732) (lf 1597573) (lf 1597573)) (lf 1466531) (lf 6376087583) (lf 837755296490422283)) (node (node (lf 5436088337) (lf 936849888971980842) (lf 5436088337) (lf 5436088337)) (lf 140200551866543) (lf 958517) (lf 981890280943468608)) (node (lf 10478164980977407000588) (lf 12175256455500754599946) (lf 3162383) (lf 11543429164)) (node (lf 1324114368627269666) (lf 119311307530389) (lf 3342667) (lf 126458467762266))) (node (node (node (lf 1368199) (lf 8191102048734865047574) (lf 1368199) (lf 1368199)) (lf 16577454231) (lf 5973352481) (lf 119852807553035)) (node (node (lf 14161207443) (lf 936857586492899398) (lf 14161207443) (lf 14161207443)) (lf 106115288670369) (lf 1693419988264583256) (lf 1106006)) (node (lf 4228128799) (lf 114912724082829) (lf 3375389) (lf 14630469684)) (node (lf 59926672416811) (lf 66526426882133) (lf 3359067) (lf 6272559594774731063308))) (node (node (node (lf 112710479126669) (lf 828755800259641370) (lf 112710479126669) (lf 112710479126669)) (lf 105015911276699) (lf 2040009) (lf 116553870114827)) (node (lf 5838659603) (lf 1630279) (lf 2089087) (lf 17046683659)) (node (lf 14966841503) (lf 14027448519) (lf 3457325) (lf 9372062984415078187066)) (node (lf 3154468903) (lf 14564360392) (lf 3482023) (lf 7453178237092054122508))) (node (node (node (lf 1433745) (lf 936849888300892192) (lf 1433745) (lf 1433745)) (lf 35738356244511) (lf 17114718383) (lf 954865384644313146)) (node (lf 85231410240267290920763402) (lf 44535120453701) (lf 17249067257) (lf 9372062967922403770396)) (node (lf 3422871587) (lf 941365585509941392) (lf 3309887) (lf 139651399532616)) (node (lf 8781505959783715651750) (lf 122060489179290) (lf 3473789) (lf 8191264172823892541452))))) (node (node (node (node (node (lf 286725) (lf 8191029990041315360788) (lf 286725) (lf 286725)) (lf 106114751783085) (lf 6241869853) (lf 3408255)) (node (node (lf 1695879) (lf 8191246169420499304480) (lf 1695879) (lf 1695879)) (lf 12953575611) (lf 974899) (lf 1035930177937129530)) (node (lf 102814874558611) (lf 5973286981) (lf 3195139) (lf 13422362664)) (node (lf 11476983971) (lf 5839167571) (lf 3506497) (lf 9372062994310682837068))) (node (node (node (lf 1335443) (lf 8191327227616722354196) (lf 1335443) (lf 1335443)) (lf 1387172460461703188) (lf 69825364451415) (lf 85767678558219)) (node (node (lf 11879587985) (lf 999900284157935664) (lf 11879587985) (lf 11879587985)) (lf 35738356162593) (lf 8523800679) (lf 1144019867529101376)) (node (lf 103914386186381) (lf 14698504387) (lf 3326223) (lf 1144016568389681204)) (node (lf 1400875) (lf 52232775720983) (lf 3244369) (lf 139654620758136))) (node (node (node (lf 1138699) (lf 999900282413105174) (lf 1138699) (lf 1138699)) (lf 1107989974287171734) (lf 1892455) (lf 837764092583575563)) (node (node (lf 3557007381) (lf 1071975470918910040) (lf 3557007381) (lf 3557007381)) (lf 9445602264933595545760) (lf 17249018041) (lf 14630838362)) (node (lf 6375596055) (lf 5436465227) (lf 3162407) (lf 7822284280641524072506)) (node (lf 1351139265060642828) (lf 8120901719) (lf 3318163) (lf 7305577262904345001996))) (node (node (node (lf 6346382602072256233604) (lf 7969903251635556663322) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 855787295844155546) (lf 1654954) (lf 126452897726516)) (node (lf 188437) (lf 12027736546106405347394) (lf 141304358953199) (lf 1116978477548339228)) (node (lf 270353) (lf 16040714443) (lf 3424565) (lf 12885606464)) (node (lf 7449600047) (lf 52232909840411) (lf 3424633) (lf 7010528436916257636364)))) (node (node (node (node (lf 548875) (lf 8191075026037589147668) (lf 548875) (lf 548875)) (lf 864788446912544912) (lf 6241820749) (lf 85770966892555)) (node (node (lf 7600842271574581133446) (lf 972878685722574886) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 12953575599) (lf 111830139851395718072385586) (lf 1116994971229945914)) (node (lf 120409073868947) (lf 14564270279) (lf 3449251) (lf 14630469672)) (node (lf 1417349) (lf 14295916739) (lf 3162439) (lf 139652204838996))) (node (node (node (lf 106501) (lf 828750302432985110) (lf 106501) (lf 106501)) (lf 12819308711) (lf 1144036915530023070) (lf 1116978478555529244)) (node (node (lf 1812127763) (lf 8191246178216592326704) (lf 1812127763) (lf 1812127763)) (lf 106115691421881) (lf 2040055) (lf 1144024265575612488)) (node (lf 720662262378037388) (lf 59928820162635) (lf 3326231) (lf 1144026463994478644)) (node (lf 11745468587) (lf 65427317907527) (lf 3424597) (lf 720658411603361814))) (node (node (node (lf 614411) (lf 7969885235038023893014) (lf 614411) (lf 614411)) (lf 1531963) (lf 16040911047) (lf 11543085067)) (node (node (lf 117108525670547) (lf 999917870841004100) (lf 117108525670547) (lf 117108525670547)) (lf 5033746499) (lf 1040507) (lf 1144034160575987723)) (node (lf 12819112095) (lf 5302214727) (lf 3309863) (lf 116560715481146)) (node (lf 12684992653) (lf 8120901717) (lf 3490145) (lf 8191020978444014092300))) (node (node (node (lf 253969) (lf 7969741125347505913888) (lf 253969) (lf 253969)) (lf 12685107373) (lf 69826438291535) (lf 136348502523956)) (node (lf 270357) (lf 127007083520195) (lf 140204310388959) (lf 112160655638556)) (node (lf 106113677893777) (lf 1712209) (lf 3359035) (lf 954873077937373256)) (node (lf 16040468655) (lf 104576584816600607743361050) (lf 3539321) (lf 8191120057635816423436)))) (node (node (node (node (lf 1106053) (lf 891813891221798932) (lf 1106053) (lf 1106053)) (lf 3959857203) (lf 6376087639) (lf 136348502523915)) (node (node (lf 401425) (lf 8191246172719034187814) (lf 401425) (lf 401425)) (lf 12819325103) (lf 16510501042) (lf 954868683179196480)) (node (lf 1286173) (lf 99739700883462732043010058) (lf 3227913) (lf 102266124582956)) (node (lf 1324083581899038754) (lf 981901281160872082) (lf 3342663) (lf 16643981398))) (node (node (node (lf 1155205) (lf 8191075027137100775446) (lf 1155205) (lf 1155205)) (lf 16577405079) (lf 6376071249) (lf 116553870016523)) (node (node (lf 14161191059) (lf 108863999754308) (lf 14161191059) (lf 14161191059)) (lf 106115691323553) (lf 2039929) (lf 1117009264881107028)) (node (lf 846764701413179532) (lf 59928820162629) (lf 3277083) (lf 704564)) (node (lf 12550758563) (lf 103367511432038939215151126) (lf 3359063) (lf 5682263784414951669772))) (node (node (node (lf 1663115) (lf 6272613645666841002010) (lf 1663115) (lf 1663115)) (lf 11585104751532957843482) (lf 1108016365720617126) (lf 105557411659787)) (node (node (lf 116558232961156) (lf 8781650092559614853200) (lf 116558232961156) (lf 116558232961156)) (lf 115462278529219) (lf 1711434936395595868) (lf 16643981323)) (node (lf 14966579355) (lf 7449731143) (lf 3309867) (lf 126456320278586)) (node (lf 3288719399) (lf 8120901705) (lf 3285391) (lf 7453160222693544607756))) (node (node (node (lf 1187979) (lf 101165807730720) (lf 1187979) (lf 1187979)) (lf 12684992669) (lf 17114718439) (lf 864793387331960843)) (node (lf 1269787) (lf 1035941177416278150) (lf 1153061708850118846) (lf 119857237147676)) (node (lf 105563922088080) (lf 114912724066449) (lf 3522875) (lf 119860189937736)) (node (lf 12819226791) (lf 120410684874907) (lf 3391869) (lf 972878683977744396)))) (node (node (node (node (lf 1204359) (lf 7969885233938512265236) (lf 1204359) (lf 1204359)) (lf 1466515) (lf 6376054863) (lf 864776894657298443)) (node (node (lf 5436219409) (lf 999900283755282474) (lf 5436219409) (lf 5436219409)) (lf 140200551866527) (lf 2023543) (lf 981890277923356683)) (node (lf 10478164982626875768844) (lf 13893214411) (lf 3211535) (lf 119858310889516)) (node (lf 11745419427) (lf 14497259730) (lf 3457357) (lf 136354072559706))) (node (node (node (lf 1630343) (lf 8191147084731138834454) (lf 1630343) (lf 1630343)) (lf 855785096216887446) (lf 1585318752055656528) (lf 1105960)) (node (node (lf 12013756563) (lf 972886383511928902) (lf 12013756563) (lf 12013756563)) (lf 141300197695665) (lf 206716307144792) (lf 704523)) (node (lf 2080595991) (lf 13960323274) (lf 3391773) (lf 1144034160575987764)) (node (lf 59926672416781) (lf 5973401685) (lf 3391835) (lf 6493920523659648335884))) (node (node (node (lf 95118293049477) (lf 7010528444612839030810) (lf 95118293049477) (lf 95118293049477)) (lf 105015911211163) (lf 16644882632) (lf 9060401204)) (node (lf 5838725143) (lf 56630687899719) (lf 69826438225983) (lf 1144050653854679160)) (node (lf 1318945) (lf 14966989007) (lf 3522861) (lf 109964048269376)) (node (lf 4228243499) (lf 16644776148) (lf 3359091) (lf 8191048000041778364428))) (node (node (node (lf 1695889) (lf 999900283084193824) (lf 1695889) (lf 1695889)) (lf 69823350956091) (lf 140203773452463) (lf 954865381221548043)) (node (lf 85232590831888008332066826) (lf 4899528773) (lf 17249067201) (lf 11543085096)) (node (lf 6644097059) (lf 114912791199888) (lf 3350935) (lf 116561923440716)) (node (lf 35737416622121) (lf 120410617757850) (lf 3506557) (lf 8781650055176219508748))))) (node (node (node (node (node (lf 548869) (lf 7453178241490100633620) (lf 548869) (lf 548869)) (lf 106114751766673) (lf 761941) (lf 3441023)) (node (node (lf 1433759) (lf 7969930276531855818784) (lf 1433759) (lf 1433759)) (lf 106115691405487) (lf 1007699) (lf 12483354682)) (node (lf 120407060603027) (lf 5973352521) (lf 3252619) (lf 13690830888)) (node (lf 12013854883) (lf 6107603027) (lf 3522881) (lf 14227783764))) (node (node (node (lf 1597587) (lf 6272586621870053474326) (lf 1597587) (lf 1597587)) (lf 169332575739924) (lf 139652943790286) (lf 981870486713761803)) (node (node (lf 14027071633) (lf 891809487940780080) (lf 14027071633) (lf 14027071633)) (lf 175926223028272) (lf 8523800663) (lf 1144019866924613643)) (node (lf 88521223348365) (lf 8043708269824413548682) (lf 3227927) (lf 12885426228)) (node (lf 90067113590792198824411146) (lf 48934106488855) (lf 3342673) (lf 747674512212148236))) (node (node (node (lf 106507) (lf 1071957876451164182) (lf 106507) (lf 106507)) (lf 1107989973884518550) (lf 61029808365639) (lf 918828887084204043)) (node (node (lf 5704491029) (lf 936857579513495620) (lf 5704491029) (lf 5704491029)) (lf 1597507) (lf 141303956054201) (lf 14630469643)) (node (lf 6375858207) (lf 5436465223) (lf 3211559) (lf 105565599039546)) (node (lf 11879686315) (lf 5973385289) (lf 3375457) (lf 7453151215494289850380))) (node (node (node (lf 7526974222789667537028) (lf 8191264180520473935898) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 846779546229620890) (lf 15973564586) (lf 1105972)) (node (lf 270359) (lf 12027736550504854519879) (lf 141304358887647) (lf 102265050841116)) (node (lf 532513) (lf 14966972615) (lf 3473717) (lf 119859653066816)) (node (lf 11879702699) (lf 104576584825608357357961290) (lf 3449251) (lf 7305676342096147333132)))) (node (node (node (node (lf 286739) (lf 8191102047635353419796) (lf 286739) (lf 286739)) (lf 105564995960976) (lf 6241820701) (lf 9060024331)) (node (node (lf 1187857) (lf 999900283486847014) (lf 1187857) (lf 1187857)) (lf 12953575583) (lf 2023635) (lf 1144016568994218042)) (node (lf 6862900449933387776138) (lf 14564335817) (lf 3514795) (lf 16643981352)) (node (lf 11544051844) (lf 14295916691) (lf 3227975) (lf 14630469718))) (node (node (node (lf 565253) (lf 7305631311597431685142) (lf 565253) (lf 565253)) (lf 12819308695) (lf 139652943691934) (lf 1144000076319801372)) (node (node (lf 10134659219) (lf 8191327243009885143088) (lf 10134659219) (lf 10134659219)) (lf 106115691389105) (lf 17114783975) (lf 954875276826345483)) (node (lf 846764701413228692) (lf 44535388921869) (lf 3490073) (lf 116554004594740)) (node (lf 11611234467) (lf 52232641372183) (lf 3473749) (lf 101165808181280))) (node (node (node (lf 1155211) (lf 8191246163922941165590) (lf 1155211) (lf 1155211)) (lf 34638576050203) (lf 16040911015) (lf 102263641554996)) (node (node (lf 117108525670533) (lf 1071978764487606340) (lf 117108525670533) (lf 117108525670533)) (lf 13624729795) (lf 1007707) (lf 15435874315)) (node (lf 14966595743) (lf 6375989323) (lf 3326247) (lf 12482953274)) (node (lf 846773498580123788) (lf 8120901705) (lf 3514795) (lf 8781316788803793485836))) (node (node (node (lf 647199) (lf 8191102054232423186464) (lf 647199) (lf 647199)) (lf 12685107357) (lf 1648378493358686254) (lf 139647037456436)) (node (lf 729109) (lf 927851487757353094) (lf 140204310388927) (lf 8043735265026314502172)) (node (lf 88521290514576) (lf 5436448841) (lf 3391803) (lf 116561655005256)) (node (lf 11745452199) (lf 122610245066955) (lf 3187075) (lf 8781415867995595816972)))) (node (node (node (node (lf 1204357) (lf 972878684514615316) (lf 1204357) (lf 1204357)) (lf 3557187603) (lf 6376087631) (lf 774704900767711243)) (node (node (lf 663569) (lf 8191327237512327004198) (lf 663569) (lf 663569)) (lf 12819325087) (lf 991349) (lf 105562176667712)) (node (lf 10478164982626875818004) (lf 12175202411205714526218) (lf 3293449) (lf 109962706092076)) (node (lf 10847144907794660253730) (lf 102762974726248130400632900) (lf 3195211) (lf 17046683734))) (node (node (node (lf 1220741) (lf 828753600967917590) (lf 1220741) (lf 1220741)) (lf 12819161239) (lf 6376071201) (lf 9060401192)) (node (node (lf 10403111059) (lf 114361557975108) (lf 10403111059) (lf 10403111059)) (lf 106115557171377) (lf 1693419988264583256) (lf 1144030862645379156)) (node (lf 1302559) (lf 44535388872717) (lf 3293467) (lf 136347495612468)) (node (lf 6862972516324592599178) (lf 1777753) (lf 3408215) (lf 5903624713299868942348))) (node (node (node (lf 42334217805837) (lf 7453205266386399789082) (lf 42334217805837) (lf 42334217805837)) (lf 11585104749883086422042) (lf 2040039) (lf 109960223064116)) (node (lf 116558702747780) (lf 46734412161093) (lf 2105533) (lf 16644137080)) (node (lf 12819095703) (lf 7449862223) (lf 3391789) (lf 136351925076026)) (node (lf 4228259887) (lf 136903762026697) (lf 3309935) (lf 6272586616372495335436))) (node (node (node (lf 1187975) (lf 891813892027105312) (lf 1187975) (lf 1187975)) (lf 1564735) (lf 16040911023) (lf 900822189115768890)) (node (lf 50031738724379) (lf 1035941177349128326) (lf 1153061708849987774) (lf 9150566931048665137180)) (node (lf 105563922071696) (lf 114912791199944) (lf 3244351) (lf 126457259802696)) (node (lf 16040452263) (lf 122060489244874) (lf 3416479) (lf 7453376395475658784780)))) (node (node (node (node (lf 1204363) (lf 8191246162823429537812) (lf 1204363) (lf 1204363)) (lf 12550824099) (lf 8523604055) (lf 900805696441352220)) (node (node (lf 10805715085) (lf 891813893100847152) (lf 10805715085) (lf 10805715085)) (lf 17114325151) (lf 8523817079) (lf 12886007872)) (node (lf 88521223397525) (lf 13758980291) (lf 3244303) (lf 126455380754476)) (node (lf 1035923583015338118) (lf 118761551708308) (lf 3490125) (lf 139652607492186))) (node (node (node (lf 335877) (lf 891813891356016662) (lf 335877) (lf 335877)) (lf 1107989974287270054) (lf 1585318752055656480) (lf 1138728)) (node (node (lf 14161240211) (lf 999907981276201030) (lf 14161240211) (lf 14161240211)) (lf 141300197695649) (lf 17249018103) (lf 136348502523990)) (node (lf 4228112411) (lf 13758972044) (lf 3440925) (lf 15435874356)) (node (lf 1351106279510458380) (lf 5973401673) (lf 3440987) (lf 828743704692031500))) (node (node (node (lf 112710479093893) (lf 7453250302382673575962) (lf 112710479093893) (lf 112710479093893)) (lf 102816351084699) (lf 16040681643) (lf 5771788299)) (node (lf 1252047977422446610) (lf 56630687883331) (lf 14093884496544902529118) (lf 10469310492)) (node (lf 4362346525) (lf 16040730831) (lf 3309873) (lf 954868679890862144)) (node (lf 7449468971) (lf 136354006204616) (lf 3252619) (lf 8781343810401557757964))) (node (node (node (lf 1433739) (lf 891800691847757856) (lf 1433739) (lf 1433739)) (lf 11732417495893935505438) (lf 1144045712428351662) (lf 102263641784378)) (node (lf 85232590957989897410068490) (lf 5436416071) (lf 17249018049) (lf 426024)) (node (lf 1368227) (lf 114912791167120) (lf 3375425) (lf 119860458373196)) (node (lf 35737416605737) (lf 761947) (lf 3539325) (lf 5903633724897170210836))))) (node (node (node (node (node (lf 155659) (lf 828750302298767380) (lf 155659) (lf 155659)) (lf 105564995961004) (lf 761933) (lf 3506559)) (node (node (lf 1695903) (lf 8191327234213792120864) (lf 1695903) (lf 1695903)) (lf 106115691405471) (lf 1007667) (lf 12482723851)) (node (lf 120409073885339) (lf 119311039013063) (lf 3318163) (lf 14227767336)) (node (lf 12013887651) (lf 6107619411) (lf 3547567) (lf 119860995244116))) (node (node (node (lf 1597603) (lf 7453178242589612261398) (lf 1597603) (lf 1597603)) (lf 12819308723) (lf 122610177917086) (lf 10470088732)) (node (node (lf 14027202705) (lf 936845484885573680) (lf 14027202705) (lf 14027202705)) (lf 175926223028256) (lf 7986798679) (lf 109960223178824)) (node (lf 103914654638221) (lf 1679437) (lf 3277079) (lf 13422362676)) (node (lf 10994466657705893576714) (lf 52232641470535) (lf 3375445) (lf 792710508485935116))) (node (node (node (lf 221195) (lf 936831191234412566) (lf 221195) (lf 221195)) (lf 16711688377) (lf 56631493189671) (lf 954857684640038923)) (node (node (lf 5704687637) (lf 972886377069330500) (lf 5704687637) (lf 5704687637)) (lf 4765294659) (lf 16711884985) (lf 14630871130)) (node (lf 10805829787) (lf 6376005711) (lf 3227943) (lf 109963645616186)) (node (lf 12684992683) (lf 8120901717) (lf 3408225) (lf 7674512144379207122956))) (node (node (node (lf 7527046280383705464964) (lf 8191327230915257237530) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 855786745484361882) (lf 7315497005) (lf 425995)) (node (lf 5972959255) (lf 12027736550504854511682) (lf 141304358887615) (lf 109961632350236)) (node (lf 4362346513) (lf 16040714439) (lf 3506485) (lf 136352327729216)) (node (lf 11879702695) (lf 104576584825608357357961242) (lf 3473785) (lf 7453250294686092181516)))) (node (node (node (node (lf 548899) (lf 7969786154746709934100) (lf 548899) (lf 548899)) (lf 105564995944592) (lf 6241755165) (lf 9060122635)) (node (node (lf 139277) (lf 7674737338654227218470) (lf 139277) (lf 139277)) (lf 17114341567) (lf 2023603) (lf 1144016568389681163)) (node (lf 8043492070650799079562) (lf 118761216090310) (lf 3178761) (lf 17046683688)) (node (lf 56627600613411) (lf 14698569923) (lf 3260743) (lf 1117012562409111638))) (node (node (node (lf 4630683653) (lf 7674566193072293806102) (lf 4630683653) (lf 4630683653)) (lf 12416508055) (lf 1144036915530023070) (lf 1144000075715018763)) (node (node (lf 10403094675) (lf 909831590682116158) (lf 10403094675) (lf 10403094675)) (lf 106115691389089) (lf 2089207) (lf 981896874993221643)) (node (lf 846764701413228684) (lf 59928551710789) (lf 3195163) (lf 14227767348)) (node (lf 12550774955) (lf 65426780905495) (lf 3490133) (lf 101166881923120))) (node (node (node (lf 1269899) (lf 7969930271034297679894) (lf 1269899) (lf 1269899)) (lf 11585104751532957909034) (lf 15503777959) (lf 102258474123275)) (node (node (lf 85771907383428) (lf 7969930297422576746566) (lf 85771907383428) (lf 85771907383428)) (lf 14161600707) (lf 1007675) (lf 1117019160485757030)) (node (lf 10671579287) (lf 7449731147) (lf 3457321) (lf 1116994970223034426)) (node (lf 1433647) (lf 729161) (lf 3539297) (lf 6272568601973985820684))) (node (node (node (lf 647215) (lf 828755800662294560) (lf 647215) (lf 647215)) (lf 12953559213) (lf 13503584176538181550126) (lf 139646432870411)) (node (lf 729121) (lf 8486430125394151096454) (lf 140203773386943) (lf 116558702215196)) (node (lf 105563922088092) (lf 12396576851988690042896) (lf 3440955) (lf 13422477384)) (node (lf 12819226795) (lf 122610245066907) (lf 3219847) (lf 7453277316283856453644)))) (node (node (node (node (lf 1335429) (lf 999900282278887444) (lf 1335429) (lf 1335429)) (lf 1532083) (lf 8523604059) (lf 85765396856843)) (node (node (lf 3288604689) (lf 909828291207708714) (lf 3288604689) (lf 3288604689)) (lf 17114325179) (lf 958549) (lf 105558888153099)) (node (lf 10478164982626875817996) (lf 12175256455500821782538) (lf 3195149) (lf 116559775957036)) (node (lf 1324114368627277863) (lf 102762974726248130400632852) (lf 3244363) (lf 1144050653250650198))) (node (node (node (lf 1237127) (lf 7969741119849947774998) (lf 1237127) (lf 1237127)) (lf 16577454247) (lf 6376005665) (lf 5771689995)) (node (node (lf 12013723795) (lf 118759604551748) (lf 12013723795) (lf 12013723795)) (lf 106115557105825) (lf 206716307161204) (lf 119855827861590)) (node (lf 2214846487) (lf 100344827939109294114947140) (lf 3326235) (lf 139646433148980)) (node (lf 1417261) (lf 5973401685) (lf 3424599) (lf 6124985642184786214924))) (node (node (node (lf 81000833945388945089052676) (lf 6494019610548032061466) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 105016045559979) (lf 1892553) (lf 112155286732811)) (node (lf 1237015) (lf 11953832472922519257092) (lf 2097340) (lf 17046757502)) (node (lf 14966579351) (lf 14027448523) (lf 3440941) (lf 139650460008506)) (node (lf 7449485359) (lf 136354006204616) (lf 3342703) (lf 7010456379322219577356))) (node (node (node (lf 1302673) (lf 909828290536620064) (lf 1302673) (lf 1302673)) (lf 35738356244527) (lf 17114718415) (lf 918836583665713163)) (node (lf 50031738740763) (lf 1646665) (lf 1148553160883421374) (lf 136349911810076)) (node (lf 2886000675) (lf 941365585509941392) (lf 3277119) (lf 136352864600136)) (node (lf 16040583343) (lf 122060489244826) (lf 3441021) (lf 7969903243938975268876)))) (node (node (node (node (lf 1335435) (lf 7674755343157132083220) (lf 1335435) (lf 1335435)) (lf 12550824083) (lf 6376054815) (lf 918820090991050763)) (node (node (lf 11879456909) (lf 909828291610361904) (lf 11879456909) (lf 11879456909)) (lf 9371810785588751483038) (lf 8121147495) (lf 12885426187)) (node (lf 88521223397517) (lf 14698520779) (lf 3260687) (lf 136350985551916)) (node (lf 3288670247) (lf 14295908500) (lf 3178833) (lf 9372063002007264231514))) (node (node (node (lf 598057) (lf 936849887629803542) (lf 598057) (lf 598057)) (lf 1107989974287270038) (lf 1585318751787155488) (lf 136348502523944)) (node (node (lf 7748434236364146507923) (lf 999913478834339920) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 141300197630113) (lf 16712130777) (lf 139647037456470)) (node (lf 6375596059) (lf 13960323212) (lf 3490077) (lf 16643981364)) (node (lf 1351139265060642858) (lf 8120901719) (lf 3490139) (lf 7010429357724455305228))) (node (node (node (lf 112711552835717) (lf 909828290133966874) (lf 112711552835717) (lf 112711552835717)) (lf 855787295844221098) (lf 1949898) (lf 119855827861556)) (node (lf 86871553228934) (lf 56630687948871) (lf 14093884496544902529086) (lf 94568469331996)) (node (lf 270365) (lf 13893198023) (lf 3375413) (lf 8043735284817523802176)) (node (lf 4228243495) (lf 16644776136) (lf 3375481) (lf 6272613637970259607564))) (node (node (node (lf 1302663) (lf 999887084515262496) (lf 1302663) (lf 1302663)) (lf 11732696719620923834398) (lf 1007735) (lf 102260353220619)) (node (lf 102815008792731) (lf 5973286983) (lf 141304291852480) (lf 12482723880)) (node (lf 1400995) (lf 114912656949392) (lf 3408193) (lf 136353133035596)) (node (lf 11215841098488869093392) (lf 6241869909) (lf 3359103) (lf 828744804740546580))))))
set_option maxRecDepth 524288 in
private def p17717 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x424c7c369131d269e1b282f493330d94179498f89de17ea4adc213049d254e1ac82ec91c7112c17a437786b20dda300c3fb085d072e0e584d685630ac426b40058a32148c2878593000a01022fec3ad01b917ee0fb847c8bf3044c06744e989d2135a2fac2c705c516762ce85f68be70c2c17945dd85ee0f7a121c4c708b5049609285dc847708ec24782428a0f0d2c28341a5809206922f7c04b133117b60ef895a8bcb0d344a945d98996238a2ebc03b134d17561a2898e8b9b00d40c643e9899a0fa21f2c4cd07c903e602380f8834f01240d340fb808e03ea07ec04701f90c5602583148627012c189431780960c5a02bc04500ad088e24c8222844b12641124397892e0e5a110c499044106a602481a88633012c18c44b7892a12da26ec4cb09b9093e267824e87d713341f543e7899a0f9a12ac4cf04a9094e267825284a3133c12844bb892a12ea1cac4970729137e26584de8b6f17942db45878bea17ca2aac5f50aa914ee2fa853a8a3317b428c45858b0e16122b9c5870ae515a62c385688ab7161c2ad45418b0e15022e5c5cd0b9516fe2e685be8b5f17342d7459d8b9a167229fc5cd0a7d166e2ec859a89171804245457b8af6175a2d2c57b0b49170e2e185d4802317bc00844d38bfa134a2fbc5fb09a517ce2f984d28bb717e426945038bee134a245c5db0915004628180109363093409e81db04f9266e1ac899a925f12644974975899a25d2270c4cb09c124460288910838f01440e349af814a23da192c053064901a6026806880cf0134033419d807206720dac0510369239e02888e685df00ec1774065809a0192031c04d00c5037e01b80de91bb013c46e410f809e043a086c04f02190bc601d82f085e700ec17948fd859a23f24d6c4ff09ad26ae23c81f88ab317642ac45dd813a05b217ac03b05e9174e26383de8af3053421645758b8615e22a3c5470bba15d22ccc57b0b3115de02781531349147e03b807b085d146e28d81a880e301c428f85d30aee09fa4d4c51f00e1269e05383590115269605389a386b6022a4d0c1eb0419267e024856a931302a44c4499d8b16143a283c04b0a0e26424cdc0390612113c179499985960c6249ec1d91279265e05389948b2b17bc2ca499580a207940454005800a0b824c9c03903ce022a4adc13d008e256a4c8c3430596263e17e82e28a3b01c428e898d8a260102291c52300e1262e038851f0ba615dc13e4989875a15aa28cc51900e1261e1268280930b24fc0ca49838ba615da2a9c5c30aa5260601b80df02aa08f24bfc03702ae037a4bec13d008e25f22c4c5dd0b11164e2bd859292fb09f407c85790b8614d24bdc033039225e60bf818c92ef259c154494d806a25320d2c24d034925d61fe838708260f9a4b9c15103d20a7a4b5c08512d5257e24a895e92e307f4154496f84f60a924b6c6030adb17d42b6496b80ee08324b4c0a30419259e2f1858092cb12dc4b1c4d30bc217d42f9454f8bb2153a286c50d0b5d25861bf843c92bf127425b45bb8bea16ea2f1c5e50bc5148629080708b5317d42d4495d8932084c11144e1894a1074270492f842608822ffc6010bfe24ba4adc0ab0ad525661ae808a929b05f40c64551834e146e038851b0aa1252e0bb8449033124b62ee85468a271774289456b80e2253406e454b8c0215aa2a1c499044224b425b45178bde145a282c0710a3a14142a381968a1317bc2a845078b2601c428485228a03150c2a585010a0e143c2c8894a92af1474038494b929601022c6c5dd0b1925560bb819492a70b2c1d682e692a3014c4a7c357011514962ee8524929b14942ee851c840301c429082010abb141c2ae494b800a0b8a299c5d30a652526038851d0a0a151c0c949439286150a4a3c5ed0a8514be2f7852e8b1717b42c5451b8bde146a4a2c51b00e11526159829e8a4f149c2e98548928717b428749418a0e152a49fc54b00e2141c2904111809e044249ec1770325044605a8110927700e40f9817d0339238647084b492730064013818c8be317c42694937809e0442471c49d11c5247e48f856a830b0614249450d8a1a17a249ac40902be10f2499c059067d24c607a8114925f1274491492d8bc215862fa85608a17178c2858581054924ae25584fd048e1322494c165054d249e21d89258b5217d42e34923899613822b1c563054e142c2c049218bfe247e300855e923b088c480c4d31202158a2d5c5e50b5516e62dc86010a71246e25484f28a5b143429649198b7e17342b849178c0216e22d9c6010b65245629e89138bca158a488c1ef0369243e18f833a921b12d421d837f8bc617942e4437586ea01ec1bf41c782fe071c0da4429859a10a2485c26b04c9242603b807b084d241e27d826f09ad0bb601d82ec920b163c481c5d30a4d24062f285f691ff060424948fd80760d7c17648fb8952109247cc82310060e9440e4175829a109a0b7c17500ee05ba47bc35b06f923d6051820a91e7028c478c2b9041923be0f5847c8853014c1af8324884b10a4043842491db09cc26b48eb84e2135a474c3e509a616e430085f091cf060c0da48e589a615642ec85f891c712dc26f88e18bbe237e30085fe8973125425083c30971237605e810e91b70efc1e3878491b312541e684ba91af0e2c1c6802891ab0ff42668413070e0f9225ac4950969) (ReplayFast.packedGroup 6 0x1774180856307460bdc01d85d3117117762b183a3007622cc26385dc8ac70bf417d856305ee213c0418075006e0df442342b585760ad2424c569044918d625084b48747158c4258691007600dc4ce888912aa0c1442488a90746067c31a48858572270a425c84b007600dc44288bb01d220f2442c2fb05fe22da427c3ad0d71212e52a82f71506212c01b82fd05fe2214072884e90970bdc541803b153e212c4674a5580fe01d4527c2b902e5267617f82fb05fa23224aac03b118f233c18088c6916b07644aa489d820e085c1304879895e21e2448c3ff149d223e52a895c911300ec01c8891060a223a348c2f7150505ee0bd81790915111e22384b50916177a2b1c5630d2120be2ca85448d231a4417f82fb105e0bdc041807506fa2322348c3d90d2220bc17b808300ea00ec1be88ce90e30bec45a482f86020c1417e82f707b200ec1ef88c6900f127426e47ff863e117a348c3cd077a1af233ac061067d195601c80370c77123424882448ac70bdc1ec83de897f01fc03a81730ffd0f66403882f07b2131c25f808100ea00ec01c82fd111218ec106889c897f20bc25f84c707b201fc03a8039006e006c00981730ffe030411d824101a609d410b83d50cea1a4454686550ac62572435c5a90b8e101421e461d801e000c4ce460784da2a3a1ecc607105e11641ec4607806e20bc2638039047609d454084fd076a201c041807f07aa10b443586a70d56138430385cb126a23ac30e486b85fa2a5241bc2fd060222ca417c92b10d620bc31d807f00ea05cc0408837033e1164546820d10e121ae4178807125601fc03a8173109700ec01b82fd10960394440483f87060e52417c459153d201e03f883f00ea05cc403886b006e03a40778a9d105d21ae4358a9d110921ae01b80e5153a213a41bc039006e20dc072886a953b020c03a8a9c953f0f041e786a6953b11641be4a8581ca221a41fc247100e20fc460803b117a00dc42183a50d7120fe041807f107e13e4216483f810601fc26484a90859201e041807f107e10b454247ff806e201c07280eb0ffd201e40380e310552a6e0cc852701b92a5e1238172950b131c54b8a849533039443d4a9780fe20fc041842d098e0c3445f4a95807622f2549c2a5152316143044a2384e6288a547c10702592a360b28690907f131c41f4a8b810201d41064a89818e14042d8895c90f300e401b8297042e091241fc879061a20fa543c03b006e20f4072887490f3020c03a837d107f2a0403f807502e600dc41f80e510f1227601d819f11392a1645f8a83810601d41be4a81807200dc147823a8a03031c51041958a02065253fc26b04c129f60a780de94f70e6c06945978b12165a53cc36705dd29de2278a3e94eb021c03d817294e712bc27943ef87de24da538c26d09ad29be1f180fc94db04ec05580dc94d707640cc4a6982820372533c16512cf259c25d4a2581be09122dcc2691449007e01c819d003e022a08bc5b9022d299624f84b4949b0f541cd44818902120c526407d895e0a3c03e4a63863e0cf2530c1ab08c1297e1fe841707c9297613980610399240624c89009287250c0204a5b881a03145104a5980a6013c1fc4a2d945a10f252bc40b13c129562b485eb09692406480892e94a717842b0892e94a30f24527c385072d29361cb8a4b844616c62b485b080fb13ec27a4073839a01f4039820c949315a452449f993f2140a524c5eb096d060e0f681830339291e0f38a3e948b15841124a43830e124a520c5bb0b8e10f20e8c04903a2148251fc17d033928f6051814b011528ee0518a39829a022a51bc36705e528d60bf81b48bff17fc2ef432d865a0ca43e04a338f9203a43d84a31814a02743e34a2f806a034a516c5cb0bed28ae02881ef011528a605d89368a2300442884a1d8962124a107c35f1439081e1078079040d289e4898580944b0a0c10b825e944701840994a2187060edc1cb410d89fa135a06ac0af0219034606a801501a1287e1c4839a943b0b3417745db8932176a50dc0a100cd286620b8a1787fa10f250ac3890739284e1c4839e942309ec1294a0f820e04c2505c49d063e0fd4505845e941b10741df843c941711a420884dc941315bc489895c940f06bc4854a0588220fda501c31f07e928062e3843a93ff041c1fb49fd882e0fa24fdc5bd13f316ac1cb49f7893a12d24fac1ef053d27ce0b2844093e327c411149df8812277a4f8c483096927be1e38397018204cc19f815b06d611024f6c26b09ad27661ff89d892cf259c1534119819204624f5c275054d27a60d7846093cf134c23f84b493cb06bc12f49e3842609524f0c9630969277e023804502c2045a4eec9750b7a276e2f184b493b30e141f549d78b2216344a08957001206524eac04d013a022a4d1c01503192676171899d008124160a680a5134517961d685e5120a03724c5c1d50546262a4e9c57504f927461f788dc939f02bc0a3811d02191fde07687f6939b0c3412149cb87c2109a4e4c35b08590b3e16784928a3701240ed824d0a35250e4a18194857f07a415689c2856f0afc15b84d6938f0d6417749c5870a0f924e1c0a70419270601b8155011526fe01180ce856b0ad426b49b7853e09b44db49bd83d608224ddc4fb09e526e6126813d01f126de10b8264936b0ab40f4820c850f0a1c04549b3858e)) (q (ReplayFast.packedGroup 6 0x1dc14f4a9f84322a7a1bdc37b08c12a7e10d8028953307d40ce491f880e247a4b6ca991085247e1b68440919309ec491896d04a522fe36484130d7d093e13d824e816712ac45140b1816202cc24948b1818e0eda451c21b04792236497827b123d218613d85d9883a19f21e2ca5312bd0dee139837b08aa26b21bdc46306c611f40c5818908c60d8c0298469010201e404281eb03ea07dc1bd8323005204141c8842d07ed0dee52e837b08c6098c192842b004a0b4449b846314ba10a413982630bb2116426b84c109860e6c1e28b2f116222f445f888d10c2226c4518345013605dc28d43c58ef21e2c3c0836d078917662ec8a9f0f461e6c3aa87a1082e24bc25188c896df00dc03f829f04752db61c883f68f2312dc4af8790953f1e5425b85e10ac224bc3a88a578e9a295c3ab45d98bb21cfa52bc4231575176639087410e4a09ec2ec49b7892a0ee452b48c98abe15a446f85eb09ba12dc3d1426384e606bc230828716da041c54f826303ee13bc0ac89b6878b0b541e288c896db06bc230846306c62dbc19282d116d92dbe14381af08c6014c230827300c2062c52e831d03d606241068075014600a4081812e95772aec4034b6d835e09cc10b8b17143a17ec12f4287835e16e2142c285050d0eee3c483bb0f251e5624e84a10f292dae211873296d3041c1fd4b6781be092411d4b658aaa070214dc26d053603fc1304a6f892a29ba5a9c10704c125d65a9897496c703cc56fc9dd0e6517fe24e85fe8c0b138456f860496c3101439749dd877e27725afc10715d92d7604d836e96b7068c0df4b5982ca038c41843e787ce157a5a5c4f915622d2c2134b5780ba04ca5aac4130f292d4e079812c94830ff41e08a4111a92d4620287168f0f10143c34b4f92522d365138222969713e448d836915612d2617482d2968f0d842134b45820e2c824eec4a113b92aa624a8aa896870c4419d43e7922e0f9a493c9271095294613a8ada9497031c5258a50968308441104b3f8456097a59ec73b07f51e1e1fe87869677101c3bd4b39818e294257bc3cb15ed2cde199843a8b5b104427a459b878a0b541b68395066e166c2d649e193ce15a411084870906278259ac1fd05492cce10e825e966302944994b2f883a105c3c64b2d81be08ea595c36106c62bc2594c3df07351cee1b0842c8e631cc439d84130e6d1cc620e84170e612c861368b2104c2052c0964963892a258a593c26104c6014410e4b25809e0144131421d843a087c0144b23820e09b458c491d89322472590c12d026202740b949e78bd6279a58fc0a106f92c7627d828909e9248649082229403104c50088d495572aac1f34a93876a0e8226fca9309bd28961418217144929e62118a78963710741df884691ff23fc0c64ae1870e2b8258cc217052e098258bc217052e097a435c57f05510ede1db886a962b107449a4af189f22bc2133c23504cd2b1656284ba9627057c08a4ab388122aca588c8d50f2d1bd61fe84090de92c3e02e833e961b0db421d4791893e12843c84b0b810e043a584c96109692c1e1118b0581820e7a581c2170526097a580c389006a0e7a57fc21715fb12ac2494ae595ca12d257cc56915f12bee46a873695f3120c1104af7818e120257ac41d09b927ae0ad89ea95e70fcc2494af1895213c2034c03300d12bbe1688492909321242694aed84d2085c14182609597032424046e9880a102420386e880cb00cc032448189022b2a575c297095e13d2435c41d10d62882574c217052a097a573c90b04be05440874ae58bc216ec46a4ae386ae0df2570c42307c92b7e24e89da95bb09bc0864adb89f22ac256cc6d715af107435c4ad5892a12643354ad3819e0e7a537c4a114dd28062dd8a0092ef25dc25a4ad1891208824adc29712b527be2f085e90b52172c4f7495b895e13da48fc91f12b52b3e256845295772aec3024acd87721cca05ac14f016a043a565c4b50bc22ab62b085a915592b26052837c956f132c55b4ac782c2046a55acab5072d2b1652285e09587289c1544ac1810a05ca55fc9e3157b247c49745ff8bfe12d255dc5e312bd2ae637b80c90f112ade2c385e112bd2ad62d882249567058408a4ab1895213d2557c1610ecd05c60a38170955b0e5c555c48904452aa6265849d13c1258e4b184ba94df0efc4f04a6787a2299a28dc13d0a3517960a185e4930f076c4c34507812a141a280c4050a0129461ff8a5086ef04fc53740a7814e0dda51ec1e9147927f61fe89fc834b076c0d24aa7869617ba4a5c1dd1295176624a85d886270d0c18948b782a622da552c1eb11e529f605a8a7c944310145104a6b89f629aa1f7c15307dd071e0f781c693a3054c4e8491b89f2246a473c1ed11cd2a8e22481949543041c1fc4a9f87ee12441324a9d808e01244f14a8f86d207c4045450d8a1a12e2541c10712a92a0610b823c94f3129426e4a73851213ca535c28f14e5187604981958c3a065252ac17714d50fbe05e83ee92ab0e241fb40d582a60352498c4031261211e24e884686270b24194831291c3112c53c48cf817a0fcc49b48b786c20fc421548b3863a117a444c1e70339213e03f8075023a05b2425c3ff070a0e52423c8e109b9142e15a824884af142c25d41c784ae071a348c19f0c7d177613a823a824f049c26b4563809205dc00843a38d22) (ReplayFast.packedGroup 6 0xdc07d8b6e82db02ac0b686bd07b20944353801b00260f54069425182da1af41ec865b0156094406385ff0d6109460b686bd07b21adc32d86bf0156020c03f842d068e0f64263807f007200dc00d84bf047609043088a2504ea12442ec83f701e62824128416d82da19ac336841d07b105b62fc80ab010601fc2168347007200dc0b68ba10ade16ac1c080e31072210c15c863f033e20ea1c0c5ab0db6129401d8039006e20744068381055e132412245ab806e16ac40580e5100516ae07180eb106515be03f8075006e05cc35081651016038c419416d810601fc21683d90d6e05b426384be82db0f6420e8039006e091c120849102da15bc2d58501073e1ad22fcc0ab0036004c06985f9174217fe1ea86a68bf30f6436844c9807600e410b868b12ba157c46f84dd08d2112422986ce870319ac36d8039006e08ec120827504222484270416d807200dc11d824104ea124410b83f70d1a03cc42740fb842e0902055c347006e02ac07d816d07020f0440a43818d7a132427e84be82db00dc1e8881481f702ac041807f085a00ec01b86d70bfe03ec2fc86d70bfe27dc2f085a9093a02ac041807f085a01d401b865b0c421adc50a86b1080a2e1c063816d111e0e5c08983810c15188601b88aa8bff0f442fcc5f907821ae22fcc6d70156020c03f842d006e17e435e8b8700fe01d454b45f9807600dc07dc41d10a2038c47c40ab8dae006c00980d3068e188435b83d90156196c35e849d018200e401b80fb04ea091410b867d07a2223a07dc3d10bfd02ae31086b7010601fc21680ab010601fc21683d900ea00e401b80fb0782225442880e5110e05cc15c8691115903ee01d8037108623041d288bc8157006c00985f90c4e006c00980cf077e00dc42880e5094a0efc01c8895006e2144060807f00ea221c0b9811d0542219c09d80ab0c5603ec29a85ff0aea223c0ef827c8c570efc25283fd1611189e25283d9006e19ac32f83bf07fa21440728b088c43020c03f842d15ae1ae41ec838907ee00dc31086270c560f0408e8a8510a1189e00d80130bf118861df838907ee00dc428801b0026033c08e8a848c2301fc01c801b042628942ec434789560d1c1e8834707821af21d9ca9111510d1e25783b3068e1884041807f085a0f64308807502e60594124887a8c4312ac1a384af1741184635083d909521a8c20e8694868f0ecc1a3869507660d1c308841d095e1a8a1a3c611068e12bc35b43478cca1844208848d07ee03cc1a381610822126c25a85e10ada1584313841d0c41189e246862d109e182a1a3c6110822199424d84b50bd6161415383470812189c316c48d0c6209ec30546278c22199420e849b096a17842b084110c4312bc364862c8c1718844ff867c868f126c25a85e90b96110424684110bc214ec1fb80f3068e189c0618ab2868f1234208849b096a17ac2c282a7055207540a283470136178429d856d0c1626a44c18561091a10444ff81d5028a218449782808c17277c30546c9891a27fc361c92f0d191aae04d82a88c23184403f83b3096600e400d85ff0d0b09d45b34631895e1afa308c3b300ea01fc0b98083006e12bc351842d0cda059441980e3158916ce13682608767126c35586310c2212bc34288bf0d861afc36483fd070e12e44ee85e10bbe17a407985610b66172c1d9843d01c22bb44ae868c8d8722fc34286110c621aac35c85ff108e078c150849b0d8612e42f485cb126a177c2d985e10ac20ff41c389dd087a0ecc06c80e112ba25f254ac31108bd22fe1e886aa8d0b1aac1e8808300fe12bc216848d117e1aac24d801b002612d42f085610d0a27fc56946858d0a18c42468b0512b922fe041807f095e10b430886ab096600dc00d801301a60f6c455c85101c6208a308c4af15b1182e3058a9d13fe1842427c21304a118c625786308cc70e0c1d846318cb6020c03f803b007200dc216866d083a198c4268893152a039444186310572067c45546638cb619b420e86ab077e123433189f70bd2172c32d866d083a00e401b808300fe10b441c80e301ca2034436843d109e0ff41fb865e8cc722fc2588662917f112442346b7917e107420b86b68d4f0e8c35346ab89561b42353c6a7083a1aaa5d0c6db083a1af2288c51100812e7e2f085a9107d279613589e4930f04f44c34ac380c20cf2053c309014d2ac627c8ab0931704e44c541bb83762122435cac312b906ee0dd8a4510d52e762008502956312a427881f7156111ee256847b09e52e6e064895c92b302944ac49319262245648a895c973307ac51d4b4d969a22a2420c161081210f240ac81501c62102473c46111ce114a247c04d00a60cf205fc48d091e02fa5cbc40714dd2e564fa814b02a204ba560c07915812e4e0a38936964f00a40818b26972308cc2494a0187fa2802391c4cf0e4516761c5839e8b37013c028826486db09ec59a433786da10142cd8337090a1672215c42b116e2e3e0ac8260971b10142204b6d820a2db25c5c1e503d611825c4c151126d268e01189a2970f2e14400c80901ca20025c2c0e301d620c25c1c2d1064926064c082408f1f105c20e878e914322840cf888a970307cc0ce48a984f60a9a453c8a705f622a25bfc10316412df62588a9f09252dee23381c296f305944b84b7783fa06f25bac24116e702e42494b7180f2))) (q (q (ReplayFast.packedGroup 6 0x11c29085c302ae1f2c26d83a7088611242f987c28af71a8c0428149028e05340a587b10f661f2c3df86990f7a1edc2bd8093012a1eec44287c68af7078c26d8047026a021c29185ed0af60eb423787c3088617ca351c3550d421f2c0ab8a328d430d4c1a4834f0f861f1c3e2830711f91a6607287b50f7a01dc04286a101261a62350c14b0f7e078c0a687cb09b60d540a387b3008e04d44d48523130615ec23784430306261c3dc469d861a0df234cc8f10f75002e00587b905ce110c0c14695838a0822349c6550f7d08d617e8095068a29f43d98047148e110c22682e30f9a163411a87bf03c604f44ab42c986860b2418a46918112021426c84db085a1f2a006c141000e255c2b5892d001a0662003c00700122a6a346c1990a4e29b205bc0b716e51a2e051868581ca1ed2300c15909de117430046838caa1eda33ec04903b6255a33cc34506860d243e187c50f9a112c1d5467183a607643dd89970f7119b611787b68cd725fc3d846658f62197e53e87b28cb70ab43de463192d2175615c87bc8ba3025402041d185f21f0204dc6510f6e026c2e8858d0b860d4c2ea8443030628fc3dc81f303a21efc0a087b1045e1ef22eac6310ba9195611587bc8ca3026c0f0819f05fa114a326c2fb0f8100060008009128518fe27785788c630b1c3e0462d88920b1c1a982e68c5710dc437462781d203b407787fc8c2709ac30943318c4e207c19887c68c4f0cd419487c48c430ca413c85a10b2a0c5213cc32904f118761b382f48c27242c0a8825e8c230e144fd83e48c1f119c0e0460b894226da1cbc38307720e5a302c249047d17fe1c98afe8b3709a42cd45fd80420bd22fdc213169917e6028804f042e242a2eec3d50741087e01281af043e27a4231890b06c6042c19245d980a2014c23145b186c617ea28bc3f102e905e60bc822080af145c02b409f813e04ca2d6c47308c108f611e824102aa2dd406f40d587f603541fa45ab88e629aa2b7c369173115262398af08a230c7c550450182a62e3a264c417100d12fe25084131219122e16483150b2e0b5a240caf304c9114e1a98aa2888f04e404c852285e70d641794445833a08c40c244318162033a20fc271025d106e52181b487b3290c48843af8092011c3ea40e181c21ef21d5c35f059a0bd21d4c00b001e26121d3c35508e10e8e18f83fa870303242068480868f104c50b427986860dba128c3bf0c0905ee19183f482db104452882a681f70ee45cf89f681b3074c30e40d3828e013c052894e8157052c2a440838242043a040c1430bf9004e00986b880ff25742d88a2080eb09d42d6401380fe020c055842708220f6404080fb00ea05cc00983db071221e406986510d42036433840d380fe00e400d816501a619ac25c85eb0b0a1a1415340d380fe00e400d80d30d16084c1cf80c10d0a2d3a069c4b90bd616143428928802700dc00d801307822e1c50f80d281f702ac208807f0106109c04080fb07b2199443c8347007200dc1478245092205ec34584b90bc216a4280816d0cf105ee13c817b143e1aca0bdca53097105b601c803710f20a3c3458245097208442f08561160d03ee03f80830156109c20883d907b60e2404084fb0036004c1cf88eb019d02ae040807d010202ac07d841307460d1c03f807502e605b40bd843102ca2a3434c88790ce22a2434983d504a109e62028a8884a30364350417b815601d403f8173010203ec12883ad02f62a1a128c0ab00ea01fc0b9808101f600dc415817b898e09220b6c3c108360e8c01d8039006e194443c81650c9a133c0bd82510f5620ac416816d07560e9c15382a904ea09dc0cf809315b609140ca866b0422111a128c16502f6183c20d841f074600ec1d68a8702da0a9c1548277033e024c43e8957005a26320bdc03b007200dc41483ad10d105b62c085e30972131c33540fb878201fc03a817b01f601f4328817302ca05b20bdc07d0782104c03f8075006e006c0098173170e033c069816d02ca19c4541869882db00ec01b817a81f70f0403f8075007600dc07d807d02e62e140b686a102ca05ee41883ad110105b6250888e81f72b6c13a80fb12561a7207dc21300fe01d401b82a1169e05cc5ac40d989420ed4259888f07b6030450940ab87b22b541d1808100fe01d401d8039006e02ac07d861300fa21e435081730ade1a2c0b280c1099e21ac419886d110621fc4ae819f01260ea406c83af005a0b1c2af817b0a2103ee05583c10c6a17842b0807f00ea01f40b985ab01820892055c3c107b22b5403f8075007600e401b866b0c1e18d4250807d10f2177c2f485eb0ca205cc32685cb0b0a05942678977054e20cc21f886d110607540498279075203641a2887f128a05ec01689b28103199407d8347015605b435c8081076a18d42ef88df0bc2158425084b300fe00ec01c801b07b6092451286c3083a1384423827508d2195422982510d0503ee1a380ab02da1ae404083b50c6a17842b084b3010601fc21680390036092451286c3076a18d42ef88df0bc215842508495007600e401b84cb083a13844238275048a084407d8449109a038c11140fb807600e401b8893107211141d4848a81030ed404084a1096601fc01c8037003603ec1ed8a2504821a342488251960a223a07dc6350bbe237c01c80370bba1382040c0810072) (ReplayFast.packedGroup 6 0x1bc054814d000e15aa173c0410f8608143d880a903ca1ee4293808084fb00343df87bd055a25a211cc1a50f7608143d8814300821f0c1d6806f015207ac11c821b0ad509e6224819f01f9069604982050f62050c02087c3075a01bc0cf80fd08921f340d2821b8092012c3dc845d0f89069610287b100de050c02089890f8503f64eb83a905cd02fe00e821b0f7603f400d8135012609e4045820500821f0c3d880bf068a02aa05fc047017e1edc10287b10276086c3dd8093034a110c037819f0a09086e10d87cd040a1ec400d801d026a07ac11c83e304f3086c3e682050f6204ec02380410f8601bc1a0836306d20d7429187c50f961f1c2c982cb075a074417041a58f7603f402087c3040a1ec400d801d026a09e43dd81a50f7e024c10d87cd040a1ec409d804700821f0c03780a90ad60eb4126c98f0f95069607e809304361f3405f87b7040a1ec409d804700821f0c0378135034a25142f682f10b2a0eb43dc87cb065a11743e282cb13960c620d2c0410f8608143d8801b003a04d413c40fd8126086c3e680bf0f6e08143d8813b00821f0c03780a9026a02240fb81f10f7e1ee412681a505e203f41a883e10f9611e4217421b84361eec049827c8437086c04480410f8602fc3db82050f6204ec054813503ca07a43dc87bf02ee09341d3894b0f96151429789cb01f909f602087c306a608143d8813b00de011c29185930a42250405f87b7089208061008504843701043e18353017e1edc22482050f6204ec023806f029a148429185051282164c100c199001e00fc171414d80821f0c10287b10152006c00e8135011a025404587c706b60d5c3e585e50f8902fe01180bf029a024c44487ba829b053410081ed03e6079c3dc87bf05e21eea100c0bf01c1053602087c3040a1ec400d801d026a0d4c1a287cd0f8e07d44ac8684817f195410280f3017e053404a80930f8e1eec0f389c3043608fc15c80910f69053622187bf089a01043e187cd06a6081407980bf0f6204ec023806f0152009400a801b003a008c09a85210a4615ac2ba8593075a0e943e587c905da08043dd89a50f8e086c5be823f11ae131c4c883dd029a1f12100c2050f62110c3df844d0f9a01043e18353027601bc02385210aea0bb42e1802305e21ee413e824b036a06dc23880410f860d4c10287b10276011c037827b040109f610287b1008e04ec054806f0a4215d44a2852f131609f407c87b50542044c0b742f1840a1ec4023813b015201bc2908575128a14bc4dc824d1362044c4c582a102de1ed2176c1ed0f721a444c3427986820d14055808a808308143d8806f004a01041a0836506be0d643e587c50f8e050c02580950a46169417682f105ee09e43e042ed80820d943e582050f620d040a183590f8e0254054806f06be1f14025856b0a42170c1b387cd088610742374041804a14c417640038082000c0c94531840a0c2c51945278a4e29521f1c68b0115069629a85750aa614c44968177034a064c0fe89b086ef067c49e43558f8a110c1d542bf857e1ef2196c34106ce0da41b187c30f961f141f185ee862713ac24942398036007409a808d012a022c1ae87c6840b0d543de40ab94621a12037c0ab0f9a01bc226806f039e0386011819c8157078c3df865500df1edc0ec87b903be1efc070825b015607843e6813500de1f2c2778601072210ba037c7b703b21ee40f087cd08ba1f140ef87bf01c2096c3d9824b003618c43e3806f01520f8c1bb85370b320cb418b40e18f6e074c3dd8135003a073c05581df0f7e006c51e87b5011607643dc81e10f9a008c488820513ea086c27680b90af502ae3db81d30f76077c3df81cf026a197c18980ab053e086c3da82ad16ea08e407087b0862707843e683630f8a0da43e5801b0c621f1c0ec87b903be1efc054824b04b61ecc1f183770a6e166418987c08cbf078423b87cc8c6307843e6813506ba19c2276c4ed0925158e0a2822d0f7d146e0a1813f0cc9111e01382f505e20d943e58433861610cc3e444378612254a1d3c1e1075a112434642358692078c4ab41db8f7e04f60a087b1027a197a0abc13501bd053602981db0f9a055c3da87c30f820bdc11a8443029908d6163834505c603942c987bd0f6208d453e87b7045a1ecc0f087bf008e111a0abc1350146055a0edc7c30f8207ac0ed86310f69076e0ed80e50f6200dc4bf8015004a02e45be41db805a0b1c1a2809508ba263c3dc87bf009204e40ed894501ca1ec4523897f0f6e02a42b14355843602e45c841dd833e1eea0d3c22f1465055e52787bc829b11240a6415583ba069a0a5c4430296053652387b68297110c1a28095026a11243e6836903d6263c3df814b132a022c3dc804f02ee146c3d9414b806e1ec43de8aa50d0905264a08a54826b05243e181350f9a112c3de81550616090a0a4c6a30f8e052c3d8815702921f2c21b87b482971a1435187c7068a0e9c3db8147029a052c3d987cb0f7e02541d685ec869b0d443e18355069a1f343e282cd11c101de043807706f91a8e04380770d3a055234cc45d0f7119b634287b08be7113c0ce43a7874e04d43e643a7810a0e9a2bdc0e50f610e9e0be844d033904d609a81558f9228cc07781490f6904d609a857b0f6904d607287b10f7a19b404386a301ca1ec4048813502aa1efc0f1814f0f66)) (q (ReplayFast.packedGroup 6 0x16444a0801d14aa1eda00ec1a3020a052c09a801d08c904163e187c7068a02540a5813500a6264c3db8105030a1ee410689a103d21f343df81db02e1061609a8a8b132904160a5813500a6264c3db87c3001e04143e68699068a02543de82ad0f7e076c33e892d14a904161a280950f7a0ae415687b50f7e04e408287b902e319f4496894a829b196c3df414b81120834053c2b50f7901c60a687be801f05c43db8443001e26843e684490f8601c410780a7001e26843e681710f6e11243e1844300e203be10787c50f820dac1a7802d06020cc42454071801e0c2418587c90f8e04d421c81730f69003e0b887b7088601c44de82090f9a022422487c30f82003c177820f058a1f1407780a78f8e0cf405340ef869e02541808620801f0c2c3e480ef001d01c60b887b7088604d410181850f8e01c40a587c3007610cc3e583650bfa022a0a5c1710f6e080c0c287c7036e0d140a5818f038a1ee20c7c7cb012a01240ec81770cb61efc0a2855080e305c43db8203030a1f1c221845b00e21f0c224814b0f9a071432d8adb11de05d61b1846280e3110c0b887b7030a1f1c09a820f02ea0d9403883670f9901c63e587c50686012c04a82a103c2196c3df84db028a01c20bac03b02ea022a0c2c443026a001c3e684490f860d642eb830902eb008417741718886291a0abc1850339053615987b482931eec082c1e50d2903f610481b702a903864bf87ca81bb0d1417c85f481b3110c23640bf8f861edc0e98095068219443e6836306d21f143e5804b03a2146c001c5210a32250428780028153111c2f9406f86ca01bc17a4081812a07cc0f681f50f7e1ee43e68141009208d2037c06f0f920c1404a82c5059a1f043e283430c4101be185899880831ef4117857a807b067c0e980930886000428c834908961f3200dc7c903ae024c17f81a70f6e067c22940118f7204e433e400780221eec3de801b007a1edc0cf81d301260104221844b0f86001c035c64d0329001e00280070f961a1433540418f7a006c3da89cd01de1f2201ec22f0cd900760fa844d003d006e00e801b0f910076052835d0d39006e0028135076a037c519401183d61ef415a89c2801f17543da400d800a055a005c9370f65001e1a887c306120d32002c0410f8602fc3d980bb017a00141a9835106961f343e587c5092613ac45b4005840a1ec400d801d026a001c3e5800d00221f341b4808b0156001401e87b4800b01043e180810f6e074400e801b00221f3400387cb0ade1eec03580d9088608143d8806f001e0034005821b000a05044c787be80d700443e680810f6e001c3e5801b003a00f43da856f03b900f6102857a802308143d88685001a001c3e580110f76003c10287b101021edc005806f00821f0c224827c802301043e180810f6e112400387cb001a002c00782050f6201bc00d801d033e03f409b87b5120a19443e3400d801e02043db80410f8608143d8806f007a00443e68449001a1efc0f481ef0f761ee40cf88b50a9a164c31687c0807b003c04087b700821f0c10287b1015201ac04987bb03d6079406e87cd0f7214a422481488023003c10287b100de02a40fb81f10f7e1ee40a0899e801f02043db80070f9601043e18135001e024c00587bb011207ac0f284270f9a1ee42248a55105e0382007c0410f8608143d880810f6e001c3e580bf0f66006c00e800f026e05043da87bf046e1f3400889050f8e19443dd8a3b056629d2008c079011215e40ba8291020a05c2007c0410f8602043db806f001e1f3410d8957128a144c496814d05b60b7400180810f6e02a40c7803d002105360378957125a163404087b7008208043e1400f829a02043db80070f9602fc3d980410f8601bc00d8449032e255c282858d125a067c0cc87bb001e15dc17181d10f8d065e02087c301021edc2248469000e1f2c05f87b30036007409a804b0d9a1f141b083f101162b3c28f414d81021edc00387cb017e1ecc02087c3026a02240a6804900961ee43e281f107e21f342178449159e1b320a6c14d0f7602043db806f12ae24b40cb87cd03e20ddc3dc419780821f0c0378449033e065a0a6c0810f6e01043e1806f03d607943e687b90892012406dc93f14a9020600387cb010207b43dc804900de079c3dd8093040a1ec40f987bf0282148c2cc80e10a4215d4044813501b61ed41518141085e136413f40e1817e1ecc02087c307c20fc455387c481b702040f687b9009201bc0f387bb012608143d881f30f7e050429185990112001c3e580bf0f6601043e181a502ea1f141f08aa6810302040a680410f8608143d880a905fa038422182e50b1e240c53486928103053400387cb017e1ecc02087c3040a1ec4037802301b603943da81a50f8a0204283423786d218fa0d2c3610a2d053600387cb040a1ec400d801d0f8e2414342400b8036007409a808d012a022c1ad87c6800f001c3db800b017e1ecc05e80bb046e124a005c0070f6e008c00580930f76079c0a6808188860672005c7bf001601043e180a9040a1ec40a183ad017e1ecc05d806f0ad6086c3e6823f095e136c360400b80821f0c05482050f62020429585930a4a001c3db8143075a01bc0d2856b0cfa002a0d2c0bf0f6602f404987bb03ce1114221814c800f06943dd80410f8608e43e6844905ce08143d88143075a) (q (ReplayFast.packedGroup 6 0x16042b085e313e10616202878a82ef05742fd40e590a6039441240d9922a03620bac74b0dca03243904171955e1bda0abc0f314090556250876e829f1e3c3cf414d894a2bd20a5c3ff0c2104662068118823b0ca41644071823a01c20a4c045075d04460a78110828b125c19b414386c210aa0a0c26d164d04fe24c89e0827b12544f34097812e262a01bc3f1006d04ee50f80d0826f26744638303060a231209ac8371171041621d83e501fb0dac5a140f188222a0a046c4fb011903be4b0863481c3085c5a240b981be02b405c839c81bb125455b40db881a0314286839681b303242068114817f015420788e5038502ae231845f03e211f2054c3d307860f2c3b540a7847e09040f981568147125c4fc408d811a13d2050c49512c9026e144808d1639025613d84e08127101c586409186d210b2006c00f14c600cc0e4800c811b13ec16182c10ade13ca041c3570649020613581af043e098c5734071815e051c087406f84b60fba036c4bb01e214b42f4406b804a0064067406380c6031406386e080c71bbc061872e80a70f441dd404180a60d8451c403d8826290201dc6f701861cfa01ccb2f0f3900de0a98b46805b09c409940219532118200fc4ab003b29f411f401b842e09b44ff8b690a021cea008c1af08c5003e18f8462801b018c050890e8017028403140098f1e1372003c0af010500160ba847c800300343d886850002028c3dd800503aa1efc0e98682800b001433c800a800b001c3db86550009001e007800d0f62000407287b51462002428780068013001400687b10f7a03943da82af001e000404689470012146409d8143127a1ecc3e587b9038e096c2748b70801300240c9400f801a1ec4000819f002100163df80050f6e1f0400687b10002003c008c68b0f75003e00880470f66012c3e280490f7200343d880010156006c2c5800100f2060c53b800e80370c04000807b0b3e060c3de84b10452124c5ae83f3064e2e0a008c00d0f620504000808d00f2255c2c6800b0f8229dc51f800f8f86110c06e400b801a1ec40558000800b00343d887bf0282000404680e50f6a28c405187bb033e1f04016800b060214742878009128e064a001c3bf078e1d72000c0030f86000400283650a361f2a002c0030f86003c00887b7033e000400687b102821efc09a803b14561ee40e98093000a143c28a89470aba22d40ff8443036e24e417a4005800a1f1c00780110f6e067c003c00b0f81000600287c7000e000c3e1800f00221edc0e9819f01261f0401683010a3a00040258354801700b418085d0800b007400187c3006e006c3e280030f860d6409a803b003a008400f8a2b0f7200443db8177000e003c0e9819f000a22d42a285090b2a06a41258379064e0c5c1f080f70015008600d87c50096008400187c3003a00de22182f28043001c00780110f6e074c0cf80930a09007e3df814502721f2c4d787b4803b000c00f401b80061f0c1668436800f003451986a10f9a000c3e187c1000e1f1c183844b146d001e016806d00061f0c00780110f6e067c1a183010ba21f14287803d0755000e0028135000601b400d400380061f1c007809300221edc0e9819f000e01aa00dc0df0035001e22480068037000c3e3801b000f001c3e6401b801e00443db87b100061f1c0e9819f0126114c1a9827905ee0eb447b87ca80070b6400780110f6e074c0cf8093026a194405f82fd068a1f340ca844300361ee402881f1011600dc3d8801d0c1a000a00ec14100421efa00dc0110f6e003c0cf81d3068a024c17e8195088619443e682d9017e001400d87bf03ee007401087b11382013c3d9813f01c100860a1824c803b00443db817700920d1400781d3033e024c4a4401b80221edc0bb8049068a003c0e9819f012604f44a44011801e00440e781f50f9a006c3e3834900421f0c04d80d9003a1ef412181a68043007400d87c7002207d43e6844f01dd007600d87c7004200743e14021889e10cc03787ca803b1f043de801103ea1f340f982f700361f1c1a48089026a0b1c020822f04621ed43d880810b1a0b841d687cb0af226ec0b9401b802207d43e6800f003a1ef4184830d00361f0a00fc3090f85007600e899b0f85007600881f50f9a003c3de85d30035004601c800f012604d400887c712a21f14025801d0f860d2c16580070f7a1f3451f822b045e075c22187bf0f6205044ab858d0c9a0b8a00ec0110f8e00e409a8359011600842278309138d004600780110f860d1451f8443089a1f340eb809b08d9004622780a8801f1eec008800f0f6e113c523400f803a1f1c3dd8011007604d400f800f06920d0c3e687c503d6014c045400f80e205243dc81d9009200743e380950f76003c06d40718f7a1eec4da81da803f05243dc817703b21ef400e87c7012a1eec008808906820d941b387cb0f9a007c2b181430f61007e02485210aa603f200ec7bb026a00441ac801d0f6e029c01d89950f7205dc00387cd001e081c0db8a550a8a14240aa401d83ce113c00f4011814e1f0c3e082fb0f8600743e082c7000e1f341a9800f05c6163415f8071041a1efc3da81e501220042038c13502e500760a587c3001e04d43e381050f8a00743dc8051132a264c3db8185006e1ec4038850703be0532038c137028201c200ec7c3001e1f1c08287c51322) (ReplayFast.packedGroup 6 0x23b217ec30305f9140606b823e884f0c7c1cb43ed87da109a046c271011913c61c484f089ef11a43ff44f1960223fa275c17d0041007610b801d04c113a61358b1889cb182427044cb943e0ed40ab44bf880a1e2224bc47311cd122e20287608703260449d8a3f047e037e04280de86c30d841ba4023804608641c0401f842e0a0c00f8aec80d701ac2ce432186422d2223dc0b3165911de0678a12858709c414682c288eb101c3bf42e9892208f2066ca13019a032c1744471863a2b0a00dc389003511be10b89e48697298c1ae834b121d002e019800a88db23f419e4453895e11b21a9c217052e2792081c38906a502de10b82830b722bb407f8103165a060c25880b684171c8439984cf14dd027e202845280b7082c47a809e802b016c00a446d852e2a02232c28315010da61b4845e8123112c048445387fa1d7a048c26d0121112e13684d7020e0e9a0bdcb6d02f511261b9893286bb0c6c175c45f06360d72166c2eb0599111e0668b56888b0c3433a43cb916611840d9802885e3118422f81b10795024618f87ff0a220bc40484439883a1cca0a0c4390281110e186839a887306cc13f443789920fe452f4433863e0042217c3fd08121bca120c2730481045e201811683af0a3c0eb42bf895e0afa0bdca5902f507d604481f480372c8c00d442d802207cc192442b879a024a20dc26d162d079e48481e6848b085c122826087f311a454a43f788ce1df205bc0b7047d005600a80cd04690cb6196878a87e3228c4bf823a8337066c002408d851e12bc04643e789f623aa1f1c46701b908a61ee873904521ca2177c2ef0e5d0f7638884670e510c4e18f87ff001e06b401481ff07f6280c05d831286bb0d7419d43d383062cfa1e7c3c116290ebe1d78712840b1c34102876685330a640d889aa87970c6c04543c388f211dc04543bb8ef6119c38b43af88ce1d22148c4fb052211ea1d4c1a30622118a1a0c45706810e9e18f83f9074b13943ff439d8df6119c382437f86fe1c7a17ec2fd114d0ba61748028872f118c22f847914690e06257823f12fe13d21bfc4670efd0d161a2826085d307fc174436986d202aa18cc31906750df63a4840b0e950de6202874a86ef10143a143659716082a0cac195146a118a1b0cae3067901ee1b0887280f301e403d847c85d30c8c16942cd859a0ba4055436185f621d21afc3c70ef50d5604380aa836b06d40024353967a0fda0a7c78f029e104c3cb434f863a118a1a6c05516f50bf618082fd11490d2e02c837c8693108c0f0434594fa08ea0eec8fd146e117a074c345069203a441e87d103ba21121a4c7f3117607744614345911603a441a4005800a11821a0c8fd0896117a19bc1f1036904d609a883710e100e65978b55007101ce0668a1280a30f3448f837f11b10136028804d00e50cc60c4818b00250c1e1c18306865b102c3c0432987021baa0abc84102ae2aca18cc3ab061d0c5e0fe8718861703cc5594203877e080a104c047041104161fe8104837712640dd4307880a27ba00fc247003d051616a8144860b133c480427f964a09fa181c8fd06750bfe1df870885f3101420486ee85eb00d41d042f3819e004a178c10905e20fe4248850085e304241fd40f181e21c2a177c84b0e710bb630e89a709e10b9e230846308ee0c92172c17504490b8e2f082e18c6a1cca0ebc4af03ae01f2099c033006a04ca16dc40516750ac6202870685570aac15840218306008216cc161123d065e0a8819680cb01940e642c581820b1411742c382d20b0a06ac38901a90b2e1c48492852b101c395429385260a5404542c9893a0ff420b890c858f2b341e1872c858b27ac30340ef87fa03ba0c9c387032502fe23380be8327100c0c942c1925e289c4b742bf842e09b458c8297048b29f412242b9851a022a15ac5cb126904be030812e81df0efc0774117822e0faa159c4ad08e613da11ac23502610abe1368217052e0a6c5a98b4a855b085c14b8b1914fa1812101c3fd097d004e009820283cf004c0f34201802608020ffc01303fd026e009809a811b004c046404180260102144c01312a10a160098b7c84ff004c59940d38026034a0a0c013028109f6009828484f3004c54f421d8026087212ec01313a9022e009808a8053004c014424d8026235a121c15d055103be20980ee8483004c0308a230cea2b0c0698130847300c41cf417b802607fc0bd8028846f09b450741d38782074a0e7c0c70792073c1114235972604ca0f0c4cd11d102de05b80de83bb07840ee41d184ea0742117c26d113908ae1f08324845313345ce421b842e281a107c49304ba106a04dc26905122c9404d420d88be118c0f8841a8413011402587d8840b07f438f420391ae0e7a100c49303ff0e441c78028812f012c04b41f5832a02aa0f9c01106c627a20bbc03b0eaa1d9c39f81770f4507be26584cf0eb107b6257849283d3101c20486ea83cf014454741e585ee0dba0eec08f08a5076e14481d984d2097a0ebc97f0489075602480450fc9074e1e883cf0ee1074625184171245073e2b08074838f24644fe41a989ea172c2088840834f11cc22f41a5893e12da03ac5c70afe05944948075087906761b18324832f07dc14f40d981ea032406c419588ea117a0c9c0f507ce257208ac403022a14f429c8913122e2aaa0c7c2a70afe))))) (q (q (q (ReplayFast.packedGroup 6 0x33c06d40e996462c645b1873881b70b1c171872f01b61ce41c282c70b7612ec2f485cb020a104c39940db81b60b1c39784d50cd212ec18f83a70e66040418380590786117a06dc72f0dc2036c39940cf8e6613ec392816501de1ce41c483a5140502ee0b08967097609d40d485e8806300c40578121019d027e51a85ac80af2e7c25c400f89f629ca001c003001e1e1a015c93913460e4a007c2b1030a003c16d831f021a03a43ff846308d2068c24581fd06da09ec2bf84df0ada120c127400f85b60be404883788007000c5b082f9097e13e4538837905620b6c08680e909a224bc2b285590f0e003c0d181bf03fa122a001c2b116c20b6c193810d01d20be4089802b013e02441bb892f0ad217ac00184ba805713440fe80bb096e069424182210aca153c2ac81a1037e070c52a802b00ad02ee2f085eb0ac202ea086c10d05b504b615e812c82630c7c0fa410d85f21e1c1f3818509ee04342028b1b0f09043617c8271021a12fa097c107043503a65a882f901620b6a05dc2250b0a03ac4b840b184e604bc0b5827309ae02ec0d580b101d20dec271846081d302ec0d580b102d62b0c06580ad04e6135c030845d038a112c33a8515097a0bdc22b8445061213ac02988a101d102ee0b9827300c204c40a385d90316135c131816b017613fc1898235145202f40f640bb84e6018409885d90a4602f405d8afc82e705ac5618061004a0064168867516620d840b98445010a29ec120416b84e605ac097ca23025e02bc0d5c5d908e2148a0b5c2b702d605a452e81ab15860a2433a40c584c6031208acb9b0abe245c2a589d90752278a032cb8b00c9043e12482e88217104c1fe85f7145a16fc0ad8974821315842dd8aaa816f005c4df40b587c21092054c16b0115007613485b90366085c00e8507050e02a405a818d006a2c0405b40d386d20fd205bcb5f04d2085c141834504d2135c00f82bd0466014c1ed8063100102d608485b90366007413484d7042e141c0d8828715da007c4bd818d006a02dc19e833f016a116c18680d305d904262dc81b3003a09a426b84fb042e141c1438aed134602dc087852506a902de1418269042e025c15e8344815309a410b8507050614bc23240978266063200ec01d09620a0c134845f089a091200ec26909ae007410b84b109262bb405e8097021e021c5c185ab01e6007c05480b70f461cfc01d86f70f36057c20b8114816f10bc01c83d10f2a0cfc1b5890c81532bb410b84b1092602f42dc81b30b362bbc0198028812f2bb410b84b1092602f42dc81b30b362bbc0148269016e0af4099401d842e2bb400e83f3143900762588aed021604240548a25042e2d7c4e882cb050609a400f824b01a2007426b82bb057a117c1ed805308a2018c411882110122064407881b06a2025a054c2171439026e04d87770e4e02a43a3892f0ad217ac0aa84b68153099c3bc80a90dce026c3bb8b230ee609b458c80f313ba1dba133c2670ed21c9c04d877712be17842b0892f0e8e02a4373840704c60f8c38a42678e4e026c3bb895f0bc21584497874701521b9c04d877701221dcc5688436815302a4393418381860f4456240a189a62be405040a98152026c3bb8183076a0e843b780c10942144a0c1c09b0eee030c56240a981361ddc3b6840d01522b2a062c18b04d610cc0d789e900220d3c13f821d0b62281c30988dd0509026e393809b0ef20b0c3a3801f0eb6031413a89290afa237c270876e818b0b0c3a380c50956085c11f8a8108aa060c13342c385861db406384ca818b115406241d182ca22c2062c727018a091c3ad809b0ef21c0c38a81fd05821d1c10b877509560594293857f0afa158446f82250182030c373826d168a0f4c3b981d104890316123875b0956026c3bc876f02ca0ecc3a3826b0a5609d44948a9109c1026e39380c50e8e026c185875a813712a4123809a861703143a3830b01860abc373430b818a1d1c3818165044a159c2b0853f0afe146c18184e906161b9a0e7c405018e0f245568074818b12a427c86a90e4e084c062808d08f61d6c3b68405039d0316373847b0eda031439384cb80fe1dba23dc7270587132c38a82c30dce10240af80c3126225743b98567071214fc589811b01e601541d187688587132c38a82130d520b0c3bc8703044215842bf808d16f21d6a046c24701190b0e10985310eb6091c3b784fd0586136422a82210abe237c2708275033611ea265c4cb06061de447684fd0eb614c60b283b30edd132e373815f018624c44ae87730ace14fc2e583890dce2b74265875a87670ecc04a452f84d214aa296c0c302be24c2295c21707a60912237c27508dd14a638d81fd0e15149e28d87028a4b24e44d18b0b0649148e0c581890051112e2558248884f0efc57242eb88960c7c561842683eb118c0fa8a348157115c17580aa8a3f126442444378bc2177c2dd88df086d066e0c1819b00410d2e1a5800c84b3096451442ed8c4e2e1a167c2cf05d914761e08708862f0c5c3b1451b92e21c5228bcaef0649145653a8ac8811f204c17d881080af023c02b854484cf085c53e82668a27292411242e9891a0ba21ccc399061d14460b08b8c859b115c1d582cd0c3a117a287c4af09fd14361ea892a8a132e0454c891a8a0f060c5c0825e849b062c126450594322494448430389f2) (ReplayFast.packedGroup 6 0x42e14582b8804f009c0d680f0821308840bd40f188c2067423140d58072205a062c4af04d62c6414b8b1715d6054c0f384f280cb1184002807900c9025609484d680db0d4c062401b81c2025403686dd0036030437e801f048e24ac37f83b512ba159c29f85cb01a2057c0a3852d0a1a03cc385809b01aa255447e8411106e10fa070c06d02ad025609d806d8dfa01b437f801b018225742af88df028a1c3407084fd09f21c0438780950e11038603686fd0036030437f80e10e0e01fc38440e18e12147403681450e1a12ac37e801b01821bfc4ae85670b9623b4475870109e205940d5406d94e20074036870d055e1c3c37e870101c21c1c0e8870881c30074036870d055e1c3c380851d0036059437e80c101c209d44948b4f0afa160c24188df0b96248c50c80f081c3085c136801b01821bf411782610e1603cc1fe8417143204242e3406d8dfa1c0400d80c1096613fc12483d102ca063c13a8217095e1404036401b811a03840b5801b14260e7c1c5842c80371c24070816702d60e74136808d0dfa1264085801b0e15042e2668a93021505ae0708167011a29c40b5870d09820e820b5c0e102ce024438580ef0e11059e0ab80e1003e04ee38086dd02761bf20a2c6ff05fe051437e40e18dfe1bf4070870d05fe051652984ba81c3023437e86ff04261774255809b0e120ef4110855f0ace158446f85cb01c21c0404a870f09f2059403a834708121c2c36e830309e10386123845501ee0e7a046c6fd011a1c34383800315ed023604680030e0e051437e408d811a1c3c38386fd0e02038436e81610192059a070c6fd0e0202343878707018e0f240b285050bf61c2c07086fe811b1c1c37e84a909f202340e78700811b1c1c0b586dd0c7a02320b5c16b0df904162da85b70b76172408241ab868e1c2a074c5d901d1024e2cd809283530e2c190401584e600520cfc3ff138903d624f80f4830b123c198417b80421cfa0bbc15104b105ce0bb86f68277030c09d416b881a051600f81450dfd059e1db870882771b7420482a102de05740ab84ab02ce1bfc10b82250ace158429f857f15662b1c49480f304ea29fc37d81bb099a1eb43d4870b098e04ea0b3c6dd081205740ab85fb12ba1c3c2b084f90a3a01d20abc6dd0e1a060c37e414781861024589414595121c2209ec21701d20202050c4950141027e1088492801f11cc256800f013d048600c818b05ce28d41cb811b81120c9202dc4d500b50456257826b055904360dd811a81fb0074124845281f7298c1c48a1300620e8a07bc48d09220e341c040f58946129c3cb40cf88ce140a066c0f50229024e13e81d880af13fc4764051894e0b7c33140218cce1254028872f00421ce4266838507fe024c39080570e4a0b1c17085e10bd217ac2d485bb0b0e172c2c282ef019a033c06b80f7082a0f941a1843a81ef03dc28c859f02ca2e34199830106dd035e0b386ab1719033e02882c700ae024c392872104ee095c0fd86fc819b008406640578126015c06780510e5e008439c83ff070a0e5c188807d08220f942de85e3159a12ea04fc291013d033e48380568127008439c809313d211a4067874116d62aea067c3530127014406b826d00ae0b1c17085e309ae008424a80cf0451015e3a080210e72014439782c7012627da010c051058e02ac01087410e5e1ca42058aa90e66127420580fb083a0ccc4864021815601443948669058e015c07483dd0e22008423181a7034605fc39e849f01fa07fc5b486e100aa07044ed855681fb1c4405583dd0e5200d4019823714ca1b842f0805516c9008633480ab00ae03a438883dd00a20b1c397872908160c4407e8017006a00cc11b86fd0dc201544b1813d028a156c04d834d08ae067c01087a481fb0c8c33480ab00ae03a438883dd00a21cbc394840b0966087439980fd0366076c37e8725040e07f453782490f5d03f6334805701560634074c0110312062c10f83230051015e39084cf00a20b1c39780ab0e52102c39984a100ae12d42f485cb01d2241c0c4818b0e4a182c199851108761b84208817a81d31c84267872907ba2e5a02bc051058e1cbc05587290816015a055c0db063e02ac1a540db85d6003206bc73300a21cbc1dc86350bc216a452d86e081270e1421b405181261b8433480d703120934028809b08ae1cf40d285e10bd214ec2e580db0e72284c07483d10182055c39240db81b6014404d84570e7a06942f0849f0e52101c24a84cd0e66080c213832b0b0d03a64838733079e1d02028c0db0e520f3404980d7097617a42e5842b0dc201440b08725120e10e43a040d78126268c06b84cd0e722c0423b40d781b60f74394840714de1cca049c0db0e52101c04983dd0416024c13680db0e52101c1ee80dd01d21d02066cadf0e71024e33480db031209340c582730966024c392872909ae13fc257849304f209242ce816507a2299c060806d00a209d406b809b0476115c275409381260f9c3a0409381b61ca4334849d12be17a42e58733077e107458d809308d2026c230845f08ae05fc18883ab084e033439c40db81b60f4425d85df11be03f43a0810d0e720e24505410d8976177c46f82c909920dac234833f020325ec23040fd85d61ce439980ef8942080c07e842681b70f4425d87330bd2172c1e8800d0e721b840af8346819f)) (q (ReplayFast.packedGroup 6 0x1140248a13008602043248b770c7102062dd8555008e012c022804907d6134420181c10c29010e1cf838d074216741368a71008600cc5878447014a0c341b0404384da010415080010966010c1e5814109ce13fa03ac561003e01861128221018208440c2805b81d2020200fc56d008601d4041801f0d5a016c036867a804f13441f5401f80ea020c2dd85610a76011c02580450092276404380ab003e009c08c8225035e09ac31280c11606018452e8a2311e61f82043c04b008e16ec4ec856d0a7601143578657153a046433b812f0c3d020e04380830aaa010400084b3008a01240de81fd01c1021e2aa8041008a012432381bd03fa18ca041c6450c82012c02385bb13b219242b6853b008a2a7408c86430122185203ac5eb0b0a01d4041804b008e16ec4ec856d0ac2155429d8041008a01c43248641153a04641128643058a1852041c327010616ec2b680410086011c024801f0316062409e81ff0c9e28443378255095e027a041c3270ada2a74021813d0d0d01d6193856d0aaa010c03886470cb22a7409e867a80e30114024860e80df10041f5405d810a2d9a020c0010082257c037866f0d3e007402e406f8002010434f85ab096e127c366405d800201044af804700922afc347404180821a7a02dca9d0cb1009e2dd856d008e012c00f805b153a009a02dc5bb0ada19ec54e801e8083007434385e10ada2a740108000804f2764340401f808e012c00f4025835e01b4032401f8cb227643304001803e1a7c01280010c950096333802503fa006a012c025008a01240de85571226001e061822480031b4c000804b004e001c27c80410c4a185c31188d50b8215cc54e89ed0c31010600386d309f2009c00f804100b61a6c4ef85390a962a74062868080b7007c34f80070da6100c023804b13be058429c853f122e160c0b683e88083011c02580450cc2194c32e8161070e045a003c025003e009c023804b008a001c36586a502c2045c1c386c0800f011c025800713be14e448b89fd0d8a009e01386d90da613e4254805b0082007c20489ed0cfe19cc4ef853b078201d202dc041004e1b4c000862f0c3213e44f64041804a0104023804913be14e42a58a9d04a609d401386d30cde277c2a085cf15b6104432e83c110810106000801f008e186c3298a9d0ae214fc0a34027803e1a7c0238049004a277c29c854b1422009c0748686804f011c024802513be14e42a58a1108661a1a012c0010c51001e00f869e80031b4c00f8087004e12ac10b805d00de000457785fe8003009c020826d0096011400380010fe2135c26287f6800f001c013807104b601040d8869f004a09b4025811f09ae016c26188af10ee0a8c44f40718082009c10b8047009616cc038880510be08b4071882680e301bc013821709562bbc02e80870bfd01be0208027042e2dfa02ec0270082001c10b84ab04da0e845908a7d04b608fc26284d680830094013800703661732003c027042e021c012826d008a01241328ae904be0104116805d000e01c43e787df01ce131c3f4405d804e09b410b825f004a021c0208043008a012449c846108c603c41b18a710526131402c87e901da0002020c21704da099420d84ab0096011402488970fc22bbc0a1811f113601bc02e8083008101be024804b112e01143f0806f0081021e0138107004a09b410b8265036617345a240418c562262013c027008e012402086d90d3e1a1c46484a50d7501be19c8a1a8083009c36c841d0d75009e0138b2b00de010456d8af11562117414e80470092052442c825d045a0392020c06f004e00940238049010e052405e811110a60274560804082230124023885b008e0124103885705461a7a05ec027004a021c2778460810f2cac254845d123605641f683d880df009c2548025010e1174578891b00de0f62043c027017a00dc254804500922b6c0a888cf0fc2089c249402789f20094013808708be012c0238025022213e401384ef10ca049c42a885f098e10d44314111804a011c02580491236044442e817f066d04460128027017b13e4043c12309ad009e2548209004e2b6c1f7820c804f13e42548045009601243f3820912220f640c3806f0ff215243f882cf045a1fd410387d3075a1fbc18b8636804b009c0948263028a0094104813b15b62bc45c48177017a13b2012c26302520094044808716560d8c14f816b1452233c57e4025828a098c094802702ce054c18182730292063c0228049032e1f8c0888a5d12d60092088c049008a052408887cf0fd610a40ea83ad02ad009649b8025015e25a45118324831f07ac0e64153804e05240a2826304e62bc40a989730399054e022802700921fb40a28af10fd6098c09481530fc505ae0a28af104c604a40138047008a1f6c3ee81530fad059e22e814515e204ee13181290275054e26d815708261b2a0a2c129004e011c0228049028a054c0ac82090faa117448d8424828b04a41318027168e23ec1048a2907de124a094c12f04e605140138273008e0114024869f02521f545ca87d70db209ec34341578d2e1b0413d867e828b13e426b413b808e012c024869f0db21a1c36281c7142104a60238049020e1a7c36c8687142209ec35d857309c9009e0e488ed09f20dea00fc6d3003e1a1c3338abd153900561c683890716009c21680150051) (ReplayFast.packedGroup 6 0x268c4bc821902fa075c186839b0c7602e40428004804f115c004830d01ee0e6a009c009091e062412684428013002433a848f067e017c22b831907aa06240c282f3006202b4009890715da009c155850b030a030402f833b062219d40e484310462243c01540398abe159c46f85cb09ba24d437c402b804600140fc846900561bd40118039070e00f402d815f044a1b8a01cc7350de214b43a7402b811617842ef856111be03bc26482250e6d009e4838185004e04940818425007225b2009c00908ae0cfc18c83d5030a017c33a848f03120bcc056824d00d6013c12480a70a1e072a004c90f08ae0024041839f08c20cfc0408013091e0cec18e804f06360e3407b84eb0556075c31d80df08f900260418461067e123c19d831d00560c3c0278399092612bc24d83b508d2030404180810622008c046808f02f608942af88df122e0024588408f8116211c2f085bb158a2bea046c14f158a1cc2040c33b063a1774526839900561182009c33b067e004c18e848f073e013c24984af0b9a02dc27f80948027020c19d831d08c2020419f848f0066004c0be810e810725ec19f408180560e6202dc0230abe15a448b85eb07ca022c0a7404f892208e413c404b842e016a023c46d06b22c7a022c08f02f5010e1a081dc807f16c4069402380461164023809a8047008c021879b011617842b08263007d010e38d804500961e6c04585e10aaa010c49c80f1009e2d6a021c79b0116020c2f08561004602043ce8043007f00fc39c4083808a1d92040c79b00460114025808b0bd616144b782a504ea0aa40ad875104da085c12f81b3012d0116022801d0ea101160228738809303c451a811b03e901163cd80a1078a1e72011c0450ea2008c3b286f302c201241d9878c808b020c01187650de6058421780450f36020401c878d011a026c1de843d0b9e161429482a8811b1ce437980c3004605bc3b28161007210943c6880b078203441ea8886810702043ce846f00461d943798161054e15f446f84e10f19020626c8048808b020426c8045095e022c2f485cb004610bc3b286f3079a058416c843d088202ec3be841106d613544ad833b08ba2c5a040c79d00461bcc04585e90b9610243b28161141a1e3201fc92f0ea1008e00e80230f3602843ce8739078a1d42011c03f01a21ce41238023084a020406a403f8a1a006e04d803f0035020606180c70dd9013e1fb871a80870a5c10b841b0b66010c4bc402b86ce238a012c5d904d60092006c06f08b50006000808b0bc2158400184af004224bc041822504420844249804f02ea0d4c1dd800d0055013e010808b0bc215840008225125e05d404585e10ac2008400082250192000c259808306a6020436f404381fe013c136813316620f0c17840018002106c0d88b2306a609b458c84af0056083a000c09f01620294050808b0bd616142f485cb0bce153c2f085bb0ac2044c00184d900420e5c4978221044a0c4418f83c70e8a1c4c244821501821d4406b819f07d6106420a80f9011a14cc0fe81a1166a010c0c88000813f02ac259817b011617842b0809e8157029404585e10ac20f1c2d48003095e13642ec80ab0146062c0c48021125e08842448211072a080419982d5065e0114500874c815704fc01040a5811617842b084b302f624bc3a5407d811617842b080a30105008e011807d014a113453540a5848e0a3c11d80b312fd028648384b3001e022c53585e108f215844d18a3f0142075a051c3dd125e0eba050c2110211024648e8489014501d61c582d280e313fc538406f8122115c037801d096609240388074812312c403782170bf209ac0d781f3002201b4240851680df008404585e10ac224bc01080910e96022c03785e0813f24bc3a4409d811617842b0892f05c9024604881890042022c2f08561125e1a2412684b1011e124a048c4570042022c2f08561125e12c40ca88fd092e239c23484f10ea2022c2f08561125e295a047c49104222c1a045c3d10975021e06787808107028423f84870a85020646d81b708ce05ec04184bb0bc215841108211036e12bc06d89a30101020e1dd835f0651020624989390725000600089a880f7000429040758962085c11e40718136113c00e894d011e04d4075851500f501be0638a448047091c1478022809714a43b24049808a011e01f870a808b1e74022879b08b2026a022c045003a1d4439c892f0ad217ac25c878c808b011439c87510136115c3cc849f14a612da022c353008a1ce43b2809b0d8e115c3cc849f096e17842b08047089213ac1ae83650532088404582110535011e37984570f32127c25b85eb0b0a14a41214045808a1c6c3be84670e72101c3c683bf027d01162598114804713e425484f5004614241f84043834224bc0bc81df0502151c0cc4041826e0c3c04d4027810a0a3451f823a803f10842358aba8003000400f85e1096e127c36684570002007c2f084b702aa000400f85e111b1007e013801f0002010c1a9895f008212da021c01f0ada000425b84a10cba2a7433f40278aaa009a020c4a10d81009e02080450092192c5bb801a803f199c2b68a9d0d0e007c2dd85610aaa011c0258045009201d40218225044203042448a1300de01c40e080270d5d01be023804b0c8a01bc3244043803e158402082250182088424480750aaa))) (q (q (ReplayFast.packedGroup 6 0x17641988011000600340bd845b13d2117c00e801708c225ec0d185d914c200940658523035201cc20f80f3157e0052012c0c1012d007600181890bb2093401e807b0736030429183b5019602bc01882250822159c15a80208023000c00d8009001a0044234846108be24e44bc817f006a00f41158089003a06d2008c01b00060034008893900f20024012818d12f2118c0c0836300e2024c01e804d0182017c02780a0804b000c00d8009001a24e401a803d00e200740fa40118202006c006893900060024230845f12f200d401e8017016a023446988cd0ff60cd400180090049003600180830065000e0bd800300b2003401c801100a60242001c037002a05ec0018305002300a40278029009600540bd82130442159c2d785cb00520094008801f001a13440168053107e107459b402f911a06e41604029805200bc028c07d08be118c0f88081067a28d401b800a805f014c006802d07060c9c268841300b6115c02e84a700c201441d882dd005e20fc49385a706d6245c5a183e4805f104c1c180630b8e16a42dd8a2107ca00bc18a8597010d018e21e843b013207942d185a10b121654043811d005e052a030c4130706041202dc02d0826014c26883d70086116c04e85c508760dac0204055802e02d44684029816217640068063004200540bd818b173603342af807d0a96118c0d181ad13c603cc02d802300de00a201fc037002900ce01984cf002205ec02f8900806700cc00a8025003a00dc003817b00421264034805480670d4c00a40118066013c01f8061002a004410f807b0a450186027890702f601ac030807f00190186125808f007e013c01980050316018405289cf00b5023e0bd821300d6088c2b385cb00560094268802d078205944f98333049221ca035c0c102f6028c030c04f00660cc201fc03f0ace16bc030800d167205ea01fc08f00c20034257804f02f60084483803f00d6036400a408f82f600dc00a8213014e0186012804f02f6018400a8213044200b4209803309a2157c2b389170b96023c188832b08c610ec0d683b5013d018600880610622025604a855e80ff01fc016404791fa0cec02383748157018c025405580aa081c02480aa8153013c0128499000e017c054820700920c1400a8037004201a402a80ab8f4e02fa054c05f009e007404d40a794960032035cb4100d5029625782790925028e063800c806f007401b40a18a3e05ea038c363045500de01b807080e705a4054405b80e601ec011403784da2c6414b805b034e00dc159409f849a0e6a04ec91711be00b4047831108be069c234814d003d026e1828014812302442428ab4812f008400a81930059025648b808f91aa00b2046c3570455022e1ad89ca802f105c2098016810f0bdc16b408585f6026a011c3fb004501f618f802280f70c8c0114073871e008a037c391004501b617e809a80cf12b424b40638bb201b201cc06700c603ec01c4067804a103c01040638046100c0104039801a10340104001800200e202fc00108e9017600087a080b3000455c404f80020dfa026c00103dd01260008204808b00040b9403f800205c201dc001007500ce00086d4805b00043c9402b80021d9a012c0010efd008600086f6803f00043d1401980021e0a00bc0010f2d00560008754801b00043c4400780021c7a002c38900450006010800d078a001400388ed0966000400680b1004a01bc3a487530e9a1e442f485cb09fe101c00f8251141a2c6c15081e30272058c4e9807a801b00040128757125e15a42f5808a800b00340008025000e01bc2ec819b03ea0054098831b1346005c13888eb145e08d402c897b021600140428937025a2cb200bc06f1346000401280150262001c006808b0bd2172c00c8017006a00cc58781b506d6021449b80030256056c1e88440803301bc4d18001033612cc4bc8461000a07dc02e4015804a0004006805f000200941be8021078a0cb2006c001004a001c03784b3001a0064039808300910036003808b0bc21584000802500de12cc0cd80831272268c024897901460e242308005007e11a403c808500ce00344758b2d07a20af401680c1002a2c6c56282950055005604585e10ac20094010892f0e990036259800100de268c0cd8b668003000400684af002a013c49c897909e203c200ac001004a001c027807302410036006808b0bc21584257800704e60004050804d0966002400a804509250096003802500de016e27582be804b12cc003826d003a26b2003c06f000e016c1a9802480b7008404585e10ac2016c0c18020800f008403784b3000e018c041808b0bc2158449787490dca103c03e4063813a001e04585e10ac2089403784b3000e020c0314007800e022c2f08561044a023411084870bc6125404786e9010e037406783bb01921baa047c007011617842b08225018202341108489090e178c24a8a1303d2008c21b8086811b01bc27584b301f9001e037871d0dbe06942f08561000d020e004845a8103243c011406b892607cc0088b8304d600440d7848080bf022c2f08561014601f4015405b925e1b92027c00100120036259800c807b284c011403192aa008a015c4950b0e0374391402782ba030c0864013893217c2004c00908b2092401340098012004c18682f4802700241b98371091e042c22b8013031a) (ReplayFast.packedGroup 3 0xcc0f083f914f2007a005c007001e00dc0088559002a05ec24c8003005a0e1c01c800900020124103806d037e002c0d1833d062216b41a4801e802b020c0014011899a00dc01c85db02f5003e1fe809b02f500360558044800b00ac000c005120e003c0004005800a000422b837507be0d04020400580060024023800300120f7c0e9839b0082001403b89c9002e015404288ca8003000400682cd08b500060088003001a05ec0c4826f002a1764126839f01820004291807500f60c4404a82248003000c0bd845b03121764126839b076a0304234800900ba03d406580af00ca11741128023002e000200ac0110006)) (q (ReplayFast.packedGroup 2 0x1c054817a801700cc00f400780a2002c0278007003e000c00480430002012422d820700ce11cc036895b00ee022a003c00b000e05ec26884cd005a00bc01f8021001e29e4234845f06222b842de891300760892007c6030a76009a005c3fd02f6002c0168033001e108c00f400f870e133424c801311be) (q (ReplayFast.packedGroup 1 0x1400184d900ad001e00080050006136400640038006001c004800a800f00140018007001e123c0c4824d1651003e0198018800f0c9c0054005800a) (ReplayFast.packedGroup 0 0x6c22c80070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17717 : (runProg 6 (evenMask 217) (s17717,get4 s17717 0) p17717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h4 h12 h28 h30 h48 h56 h64 h68 h76 h84 h90 h91 h98 h107 h110 h112 h114 h117 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u116 := (R (R (R u114 (R (R Z2607 u98 98) u113 113) 114) u118 118) u122 122)
  have u82 := (R (R (R u114 (R (R Z2611 u98 98) u113 113) 114) u118 118) u122 122)
  have u52 := (R u116 Z2666 116)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s17717 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z7049,(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z1206 u56 56),(R u62 Z2356 62),Z3881⟩,⟨⟨(R u71 Z328 71),Z7470,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1579 u27 27),(R u57 Z2940 57),Z4391⟩,⟨Z629,(R u4 Z1831 4),Z3318,(R (R (R Z5124 u56 56) u84 84) u120 120)⟩,⟨(R u82 (R u65 Z845 65) 82),Z2083,Z3616,(R (R Z5751 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z7159,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R (R Z1310 u18 18) u28 28) u30 30),(R u48 Z2409 48),(R Z4086 u107 107)⟩,⟨⟨(R u71 Z364 71),(R Z7693 u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1606,(R u57 Z3021 57),Z4462⟩,⟨Z683,(R u117 Z1909 117),Z3388,(R (R (R Z5337 u56 56) u90 90) u120 120)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z2188 u98 98) u110 110) u122 122),Z3690,(R (R Z5866 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R Z7253 u28 28),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,(R u91 Z1391 91),(R (R u48 Z2480 48) u64 64),(R Z4191 u90 90)⟩,⟨⟨Z440,(R Z7763 u28 28),Z440,Z440⟩,Z1654,(R u116 Z3114 116),(R Z4619 u107 107)⟩,⟨(R u7 Z722 7),Z1977,Z3458,(R (R (R Z5416 u56 56) u90 90) u120 120)⟩,⟨(R (R Z1101 u18 18) u30 30),(R u48 (R u12 Z2249 12) 48),Z3741,(R Z6893 u98 98)⟩⟩,⟨⟨⟨Z293,(R Z7359 u28 28),Z293,Z293⟩,(R Z1496 u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R Z4283 u90 90)⟩,⟨(R u12 Z547 12),(R Z1787 u3 3),(R Z3234 u64 64),(R (R (R Z4949 u56 56) u90 90) u120 120)⟩,⟨(R u48 Z774 48),(R u71 Z2018 71),Z3564,(R (R Z5614 u56 56) u120 120)⟩,⟨(R u7 Z1148 7),Z2295,Z3859,(R Z6972 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z7078,(R u1 Z13 1),(R u1 Z13 1)⟩,(R (R Z1231 u84 84) u120 120),(R u62 (R u48 Z2364 48) 62),Z3886⟩,⟨⟨(R u71 Z332 71),(R Z7590 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1583,(R u57 Z2947 57),(R (R Z4412 u56 56) u120 120)⟩,⟨Z641,(R u116 Z1850 116),Z3328,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120)⟩,⟨(R u114 (R u82 Z897 82) 114),(R u121 Z2115 121),Z3635,(R (R Z5786 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z7189,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u91 Z1369 91),(R (R Z2450 u107 107) u112 112),(R (R Z4111 u56 56) u120 120)⟩,⟨⟨Z387,Z7713,Z387,Z387⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 Z3045 121),(R (R Z4504 u56 56) u120 120)⟩,⟨Z695,Z1925,Z3428,(R (R (R Z5370 u56 56) u90 90) u120 120)⟩,⟨(R Z1049 u53 53),Z2204,Z3708,Z6111⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z7273,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),Z2632,Z4223⟩,⟨⟨Z459,(R Z7808 u98 98),Z459,Z459⟩,(R u1 Z1666 1),(R Z3120 u122 122),Z4646⟩,⟨(R u71 Z736 71),(R u7 Z1987 7),Z3503,(R (R Z5539 u56 56) u120 120)⟩,⟨(R u82 Z1108 82),(R u48 (R u12 Z2255 12) 48),Z3760,Z6897⟩⟩,⟨⟨⟨Z298,Z7416,Z298,Z298⟩,(R u126 Z1530 126),Z2825,(R (R (R Z4304 u56 56) u90 90) u120 120)⟩,⟨(R u12 (R u4 Z555 4) 12),Z1792,Z3247,Z5002⟩,⟨Z787,(R u71 Z2023 71),Z3570,(R (R Z5660 u56 56) u120 120)⟩,⟨(R u71 Z1163 71),Z2319,Z3863,Z6978⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z7129 u28 28) u98 98),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,Z1235,Z2401,Z3919⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z7614,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,Z1588,(R u121 Z2963 121),Z4422⟩,⟨Z651,Z1871,Z3352,(R (R (R Z5205 u56 56) u90 90) u120 120)⟩,⟨Z924,(R u121 Z2128 121),Z3649,(R Z5810 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7198,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u91 Z1376 91),(R u48 Z2458 48),(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u65 Z421 65),(R Z7738 u28 28),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1639,(R u121 (R u91 Z3059 91) 121),(R Z4554 u107 107)⟩,⟨(R Z703 u110 110),Z1931,Z3445,(R (R Z5382 u90 90) u107 107)⟩,⟨(R u117 Z1064 117),Z2210,Z3715,Z6884⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z7287,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R Z1470 u30 30),Z2658,(R Z4262 u90 90)⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z7827,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R u65 Z1703 65),(R u62 Z3191 62),(R (R Z4722 u56 56) u120 120)⟩,⟨(R u71 Z745 71),(R u7 Z1995 7),Z3519,(R (R Z5563 u56 56) u120 120)⟩,⟨(R u7 Z1132 7),(R u48 (R u12 Z2261 12) 48),Z3821,(R Z6907 u28 28)⟩⟩,⟨⟨⟨(R u7 (R Z317 u3 3) 7),Z7440,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,(R u126 Z1542 126),(R Z2851 u53 53),Z4370⟩,⟨(R (R u12 Z569 12) u28 28),(R Z1815 u107 107),(R Z3258 u125 125),(R Z5027 u107 107)⟩,⟨(R Z808 u112 112),Z2057,Z3595,(R Z5678 u107 107)⟩,⟨(R u71 Z1171 71),Z2336,Z3873,(R Z6995 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7141,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 (R u91 Z1276 91) 121),(R u48 Z2405 48),Z4067⟩,⟨⟨(R u7 Z343 7),(R Z7647 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1594,(R u62 (R u57 Z2972 57) 62),Z4438⟩,⟨(R Z677 u30 30),(R Z1897 u53 53),Z3382,(R (R (R Z5282 u56 56) u107 107) u120 120)⟩,⟨(R (R Z943 u3 3) u27 27),Z2166,Z3670,(R (R Z5829 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z7224,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u91 Z1386 91),(R u48 Z2472 48),(R Z4159 u84 84)⟩,⟨⟨(R u65 Z428 65),(R Z7749 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1649,(R (R Z3094 u28 28) u64 64),(R (R (R Z4610 u56 56) u107 107) u120 120)⟩,⟨(R u7 Z713 7),Z1954,Z3451,(R (R (R Z5394 u56 56) u90 90) u120 120)⟩,⟨Z1080,Z2245,Z3733,Z6889⟩⟩,⟨⟨⟨Z288,(R Z7333 u28 28),Z288,Z288⟩,Z1485,(R u116 (R u114 Z2706 114) 116),(R Z4275 u90 90)⟩,⟨(R u12 Z497 12),Z1765,Z3211,(R (R Z4727 u56 56) u120 120)⟩,⟨(R u71 Z751 71),(R u71 Z2010 71),Z3531,Z5586⟩,⟨(R u7 Z1141 7),(R (R (R Z2290 u76 76) u107 107) u112 112),Z3830,Z6926⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z7448 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1556,(R u117 Z2866 117),Z4382⟩,⟨Z620,Z1819,(R u126 Z3291 126),Z5056⟩,⟨(R u1 Z825 1),(R Z2079 u120 120),Z3611,(R (R Z5706 u56 56) u120 120)⟩,⟨Z1177,(R (R Z2345 u110 110) u125 125),Z3877,Z7024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z7050,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1210,(R u62 Z2358 62),Z3882⟩,⟨⟨(R u71 Z329 71),Z7471,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u91 Z1580 91),(R u57 Z2941 57),Z4402⟩,⟨Z631,(R u4 Z1833 4),Z3319,(R (R (R Z5135 u56 56) u84 84) u120 120)⟩,⟨(R u65 Z849 65),(R u57 Z2086 57),Z3618,Z5752⟩⟩,⟨⟨⟨(R u65 Z31 65),Z7167,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1311 u28 28) u30 30),Z2413,(R Z4087 u107 107)⟩,⟨⟨(R u71 Z368 71),(R Z7694 u28 28),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1614,(R u57 Z3029 57),Z4466⟩,⟨Z686,(R u117 Z1914 117),Z3390,(R Z5339 u90 90)⟩,⟨Z1023,Z2196,Z3691,(R (R Z5872 u56 56) u120 120)⟩⟩,⟨⟨⟨Z194,(R Z7254 u28 28),Z194,Z194⟩,(R u91 Z1392 91),Z2613,Z4199⟩,⟨⟨(R u12 Z452 12),(R Z7765 u28 28),(R u12 Z452 12),(R u12 Z452 12)⟩,Z1655,(R u116 Z3115 116),(R (R Z4638 u56 56) u120 120)⟩,⟨(R u7 Z723 7),(R u7 Z1981 7),Z3498,Z5511⟩,⟨(R (R Z1102 u18 18) u30 30),(R u12 Z2252 12),Z3756,Z6894⟩⟩,⟨⟨⟨Z294,Z7384,Z294,Z294⟩,(R Z1497 u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z4294 u90 90)⟩,⟨(R u12 (R u4 Z548 4) 12),(R Z1788 u3 3),Z3242,(R Z4950 u90 90)⟩,⟨(R u48 (R u12 Z776 12) 48),(R u71 Z2019 71),Z3566,(R (R (R Z5622 u56 56) u107 107) u120 120)⟩,⟨(R u7 Z1149 7),Z2310,Z3860,Z6973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z7079,(R u1 Z14 1),(R u1 Z14 1)⟩,(R Z1232 u120 120),(R u62 Z2365 62),Z3899⟩,⟨⟨(R u71 Z333 71),(R Z7593 u28 28),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u91 Z1584 91),(R u57 Z2948 57),Z4414⟩,⟨Z644,(R u116 Z1852 116),Z3333,(R (R (R Z5169 u56 56) u84 84) u120 120)⟩,⟨(R u114 (R u82 Z909 82) 114),(R u121 Z2117 121),Z3642,(R (R Z5787 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z7192 u28 28),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R u91 Z1372 91),(R Z2451 u112 112),Z4114⟩,⟨⟨(R u1 Z398 1),Z7715,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1633,(R u121 (R u91 Z3048 91) 121),Z4510⟩,⟨(R Z700 u110 110),Z1927,Z3430,(R Z5372 u90 90)⟩,⟨(R u117 Z1053 117),Z2206,Z3710,Z6173⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z7274,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1447,(R u116 Z2645 116),(R (R Z4243 u56 56) u120 120)⟩,⟨⟨Z473,(R Z7812 u98 98),Z473,Z473⟩,(R u1 Z1672 1),(R u62 (R u57 Z3125 57) 62),Z4647⟩,⟨(R u71 Z739 71),(R u7 Z1990 7),Z3505,(R (R Z5548 u56 56) u120 120)⟩,⟨(R u82 Z1119 82),(R u12 Z2258 12),Z3762,Z6898⟩⟩,⟨⟨⟨(R u7 Z304 7),Z7419,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u126 Z1535 126),Z2842,(R Z4306 u90 90)⟩,⟨(R u12 (R u4 Z557 4) 12),Z1794,Z3254,(R (R Z5009 u56 56) u120 120)⟩,⟨Z798,Z2030,Z3589,(R Z5663 u107 107)⟩,⟨(R u71 Z1165 71),Z2320,Z3864,Z6979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z7130 u28 28),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u57 Z1242 57),(R u48 Z2402 48),Z3967⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z7615,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,(R u91 Z1590 91),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z4430⟩,⟨Z652,Z1893,Z3353,(R (R Z5232 u56 56) u120 120)⟩,⟨(R (R Z938 u3 3) u27 27),(R Z2131 u107 107),Z3651,(R (R (R Z5814 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z7199,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,(R u91 Z1377 91),(R u48 Z2459 48),(R Z4151 u84 84)⟩,⟨⟨(R u65 Z422 65),(R (R Z7741 u28 28) u98 98),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1640,Z3071,Z4582⟩,⟨(R Z704 u110 110),Z1936,Z3446,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120)⟩,⟨(R u117 Z1067 117),Z2212,Z3716,Z6885⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z7295,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R Z1471 u30 30),(R Z2665 u113 113),(R Z4263 u90 90)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z7847,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R (R Z1706 u98 98) u113 113),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z4723 u56 56) u120 120)⟩,⟨(R u71 Z746 71),(R u7 Z1996 7),Z3524,(R (R Z5578 u56 56) u120 120)⟩,⟨(R u7 Z1135 7),(R u12 Z2262 12),Z3823,Z6911⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z7445 u28 28) u98 98),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u126 Z1546 126),(R u117 Z2862 117),Z4371⟩,⟨Z599,(R Z1816 u107 107),(R Z3259 u125 125),(R (R Z5033 u56 56) u120 120)⟩,⟨(R (R Z809 u76 76) u112 112),Z2069,Z3596,(R (R Z5684 u56 56) u120 120)⟩,⟨(R u71 Z1172 71),Z2339,Z3874,(R Z6997 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7154,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 (R u91 Z1277 91) 121),(R u48 Z2406 48),Z4071⟩,⟨⟨(R u7 Z344 7),(R Z7649 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1595,Z3018,Z4439⟩,⟨(R Z678 u30 30),(R u117 Z1900 117),Z3384,(R (R Z5289 u56 56) u120 120)⟩,⟨(R u91 Z954 91),(R (R (R Z2183 u98 98) u110 110) u122 122),Z3675,(R (R Z5835 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7245,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u91 Z1388 91),(R (R u48 Z2475 48) u64 64),(R (R (R Z4178 u56 56) u84 84) u120 120)⟩,⟨⟨(R u65 Z430 65),(R Z7750 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1650,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z4611 u56 56) u107 107) u120 120)⟩,⟨(R u7 Z716 7),(R (R (R Z1971 u98 98) u110 110) u118 118),Z3452,(R Z5396 u90 90)⟩,⟨Z1092,(R u12 Z2246 12),Z3735,Z6890⟩⟩,⟨⟨⟨Z290,Z7334,Z290,Z290⟩,Z1487,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R Z4278 u90 90) u107 107)⟩,⟨(R u12 Z500 12),Z1773,Z3231,Z4730⟩,⟨Z758,(R u71 Z2012 71),Z3534,(R (R Z5595 u56 56) u120 120)⟩,⟨(R u7 Z1143 7),(R (R (R Z2291 u76 76) u107 107) u112 112),Z3833,Z6929⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7450 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1557,Z2869,Z4383⟩,⟨Z621,(R u4 Z1822 4),(R u126 Z3294 126),(R (R (R Z5070 u56 56) u84 84) u120 120)⟩,⟨(R u1 Z827 1),(R (R Z2080 u112 112) u120 120),Z3613,(R (R Z5714 u56 56) u120 120)⟩,⟨Z1187,(R (R Z2346 u110 110) u125 125),Z3878,Z7035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z7062,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1222,(R u62 (R u48 Z2360 48) 62),Z3883⟩,⟨⟨(R u71 Z330 71),Z7479,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1581,(R u57 Z2943 57),(R (R Z4410 u56 56) u120 120)⟩,⟨Z632,(R u4 Z1836 4),Z3322,(R (R (R Z5145 u56 56) u84 84) u120 120)⟩,⟨(R u65 Z851 65),(R u57 Z2089 57),Z3619,(R (R (R Z5758 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z7176,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1314 u18 18) u28 28) u30 30),(R (R Z2448 u107 107) u112 112),Z4091⟩,⟨⟨(R u71 Z369 71),(R Z7705 u98 98),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z3030 57),Z4467⟩,⟨Z689,Z1919,Z3425,(R (R (R Z5349 u56 56) u90 90) u120 120)⟩,⟨Z1044,Z2198,Z3696,Z6051⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z7256 u28 28),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u91 Z1393 91),Z2625,Z4211⟩,⟨⟨(R u12 Z453 12),(R Z7798 u98 98),(R u12 Z453 12),(R u12 Z453 12)⟩,Z1659,Z3116,(R (R Z4639 u56 56) u120 120)⟩,⟨(R u7 Z725 7),(R u7 Z1984 7),Z3500,(R (R Z5518 u56 56) u120 120)⟩,⟨(R u82 Z1103 82),(R u48 Z2253 48),Z3758,Z6895⟩⟩,⟨⟨⟨Z295,Z7385,Z295,Z295⟩,(R Z1498 u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R (R Z4302 u56 56) u90 90) u120 120)⟩,⟨(R u12 (R u4 Z551 4) 12),(R Z1790 u3 3),Z3245,(R (R Z4976 u56 56) u120 120)⟩,⟨(R u48 (R u12 Z777 12) 48),(R u71 Z2021 71),Z3568,(R (R Z5629 u56 56) u120 120)⟩,⟨(R u71 Z1158 71),Z2316,Z3861,Z6975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z7104,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1233 u84 84) u120 120),(R u62 Z2367 62),(R Z3903 u84 84)⟩,⟨⟨Z334,(R Z7594 u28 28),Z334,Z334⟩,(R u91 Z1585 91),(R u121 Z2956 121),Z4418⟩,⟨Z646,(R u116 Z1861 116),Z3337,(R (R (R Z5190 u56 56) u84 84) u120 120)⟩,⟨(R (R (R u82 Z911 82) u84 84) u90 90),(R u121 Z2119 121),Z3645,(R (R (R Z5793 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z7195,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u91 Z1373 91),(R (R Z2452 u107 107) u112 112),Z4118⟩,⟨⟨(R u65 Z415 65),Z7727,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1637,(R u121 Z3055 121),Z4515⟩,⟨(R Z701 u110 110),Z1928,Z3437,(R (R Z5373 u90 90) u107 107)⟩,⟨(R u117 Z1056 117),Z2207,Z3712,(R Z6311 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z7275,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1461,(R u116 Z2646 116),(R Z4258 u90 90)⟩,⟨⟨Z484,(R Z7816 u98 98),Z484,Z484⟩,(R u65 Z1698 65),(R u62 (R u57 Z3130 57) 62),(R (R Z4699 u56 56) u120 120)⟩,⟨(R u71 Z740 71),(R u7 Z1992 7),Z3506,(R (R (R Z5556 u56 56) u107 107) u120 120)⟩,⟨(R Z1126 u118 118),(R u48 Z2259 48),Z3763,Z6900⟩⟩,⟨⟨⟨(R u7 Z315 7),Z7420,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u126 Z1536 126),(R (R Z2848 u53 53) u56 56),(R Z4310 u90 90)⟩,⟨(R u12 (R u4 Z561 4) 12),(R Z1813 u107 107),Z3255,Z5013⟩,⟨(R (R Z806 u76 76) u112 112),(R u48 Z2041 48),Z3591,(R (R Z5669 u56 56) u120 120)⟩,⟨(R u71 Z1167 71),Z2332,Z3866,Z6981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7133 u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 Z1245 57),(R u48 Z2403 48),Z4055⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z7627,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,(R u91 Z1591 91),(R u62 (R u57 Z2966 57) 62),(R Z4434 u107 107)⟩,⟨(R Z675 u30 30),(R Z1894 u53 53),Z3357,(R (R Z5255 u56 56) u120 120)⟩,⟨(R Z940 u3 3),Z2157,Z3663,(R (R (R Z5815 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z7217 u28 28),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,(R u91 Z1384 91),(R u48 Z2461 48),(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u65 Z424 65),(R (R Z7743 u28 28) u98 98),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1643,(R (R Z3092 u52 52) u64 64),Z4586⟩,⟨Z705,Z1937,Z3447,(R (R Z5388 u90 90) u107 107)⟩,⟨Z1070,Z2242,Z3718,Z6886⟩⟩,⟨⟨⟨Z267,Z7301,Z267,Z267⟩,(R Z1472 u30 30),(R u116 (R u114 Z2694 114) 116),(R Z4266 u90 90)⟩,⟨(R (R Z492 u76 76) u90 90),Z1723,(R u126 Z3203 126),(R (R Z4724 u56 56) u120 120)⟩,⟨(R u71 Z748 71),(R u7 Z1997 7),Z3528,(R (R Z5584 u56 56) u120 120)⟩,⟨(R u7 Z1137 7),Z2282,Z3824,Z6920⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z7446 u28 28),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1553,(R u117 Z2864 117),Z4374⟩,⟨Z609,(R Z1817 u107 107),(R Z3260 u125 125),Z5034⟩,⟨(R (R Z810 u76 76) u112 112),(R (R Z2077 u112 112) u120 120),Z3609,(R (R Z5699 u56 56) u120 120)⟩,⟨(R u71 Z1174 71),(R (R Z2342 u110 110) u125 125),Z3875,Z7016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7155,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u121 Z1279 121),(R u48 Z2407 48),Z4074⟩,⟨⟨(R u71 Z362 71),(R Z7690 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u91 Z1598 91),(R u57 Z3019 57),(R (R Z4458 u56 56) u120 120)⟩,⟨Z679,(R u117 Z1903 117),Z3385,(R (R Z5304 u56 56) u120 120)⟩,⟨(R Z966 u84 84),(R (R Z2186 u98 98) u122 122),Z3677,(R (R Z5836 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u12 (R u4 Z155 4) 12),(R Z7250 u28 28),(R u12 (R u4 Z155 4) 12),(R u12 (R u4 Z155 4) 12)⟩,(R u91 Z1389 91),(R (R u48 Z2477 48) u64 64),(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨(R u65 Z431 65),(R Z7751 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1651,(R u116 Z3102 116),(R Z4614 u107 107)⟩,⟨(R u7 Z719 7),(R (R (R Z1975 u98 98) u110 110) u118 118),Z3454,(R (R (R Z5409 u56 56) u90 90) u120 120)⟩,⟨(R (R Z1097 u18 18) u30 30),(R u48 Z2247 48),Z3737,(R Z6891 u28 28)⟩⟩,⟨⟨⟨Z291,Z7337,Z291,Z291⟩,Z1490,(R u117 Z2761 117),(R (R Z4279 u90 90) u107 107)⟩,⟨(R (R Z519 u3 3) u27 27),Z1779,(R Z3232 u64 64),(R (R (R Z4918 u56 56) u84 84) u120 120)⟩,⟨(R u12 Z770 12),(R u71 Z2013 71),Z3550,(R Z5608 u107 107)⟩,⟨(R u7 Z1145 7),(R (R Z2292 u76 76) u107 107),Z3854,Z6931⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z7461 u98 98),(R u71 Z325 71),(R u71 Z325 71)⟩,(R Z1574 u27 27),(R Z2876 u120 120),(R Z4386 u107 107)⟩,⟨Z625,(R u4 Z1825 4),(R u126 Z3303 126),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120)⟩,⟨(R u82 (R u65 Z840 65) 82),(R (R Z2081 u112 112) u120 120),Z3614,(R (R Z5729 u56 56) u120 120)⟩,⟨Z1193,(R u62 (R u48 Z2351 48) 62),Z3879,Z7038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z7072 u28 28),(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z1230 u84 84) u120 120),(R u62 (R u48 Z2362 48) 62),Z3885⟩,⟨⟨(R u71 Z331 71),Z7483,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1582,(R u57 Z2944 57),(R (R Z4411 u56 56) u120 120)⟩,⟨Z635,Z1849,Z3326,(R (R (R Z5154 u56 56) u84 84) u120 120)⟩,⟨(R u65 Z854 65),(R u57 Z2095 57),Z3620,(R (R Z5765 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z7182,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u91 Z1368 91),(R (R Z2449 u107 107) u112 112),(R (R Z4110 u56 56) u120 120)⟩,⟨⟨(R u71 Z370 71),(R Z7707 u98 98),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z3032 57),(R Z4478 u107 107)⟩,⟨Z692,Z1924,Z3427,(R (R (R Z5360 u56 56) u90 90) u120 120)⟩,⟨(R Z1046 u53 53),Z2200,Z3707,Z6059⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7267 u98 98),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u91 Z1427 91),Z2629,Z4215⟩,⟨⟨(R u12 Z456 12),(R Z7799 u98 98),(R u12 Z456 12),(R u12 Z456 12)⟩,(R u1 Z1663 1),(R u116 Z3117 116),(R (R Z4640 u56 56) u120 120)⟩,⟨(R u71 Z733 71),(R u7 Z1986 7),Z3501,(R (R Z5529 u56 56) u120 120)⟩,⟨(R u82 Z1107 82),(R u48 Z2254 48),Z3759,Z6896⟩⟩,⟨⟨⟨Z296,Z7392,Z296,Z296⟩,(R Z1499 u125 125),(R u62 Z2792 62),(R (R (R Z4303 u56 56) u90 90) u120 120)⟩,⟨(R u12 Z553 12),(R Z1791 u3 3),Z3246,(R (R Z4999 u56 56) u120 120)⟩,⟨(R u48 Z778 48),(R u71 Z2022 71),Z3569,(R (R Z5650 u56 56) u120 120)⟩,⟨(R u71 Z1161 71),Z2318,Z3862,Z6976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z7124,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z1234 u84 84) u120 120),(R u62 Z2368 62),(R Z3911 u90 90)⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z7613,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,(R u91 Z1586 91),(R u121 Z2957 121),Z4419⟩,⟨Z647,(R (R Z1866 u68 68) u98 98),Z3351,(R (R (R Z5191 u56 56) u84 84) u120 120)⟩,⟨Z921,(R u121 Z2126 121),Z3647,(R Z5794 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z7197,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u91 Z1375 91),(R Z2453 u107 107),Z4119⟩,⟨⟨(R u65 Z418 65),(R Z7735 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1638,(R u121 (R u91 Z3057 91) 121),Z4523⟩,⟨(R Z702 u110 110),Z1930,Z3443,(R (R (R Z5379 u56 56) u90 90) u120 120)⟩,⟨(R u117 Z1058 117),Z2209,Z3713,(R Z6495 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z7283,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R Z1469 u30 30),(R u116 Z2649 116),(R Z4259 u90 90)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z7823,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u65 Z1700 65),(R u62 (R u57 Z3131 57) 62),Z4702⟩,⟨(R u71 Z742 71),(R u7 Z1993 7),Z3512,(R Z5557 u107 107)⟩,⟨Z1129,(R u48 (R u12 Z2260 12) 48),Z3764,Z6905⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z7424 u28 28),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u126 Z1541 126),(R Z2850 u56 56),(R Z4311 u90 90)⟩,⟨(R u12 (R u4 Z564 4) 12),Z1814,Z3257,(R (R Z5018 u56 56) u120 120)⟩,⟨(R (R Z807 u76 76) u112 112),(R Z2053 u56 56),Z3593,(R (R (R Z5677 u56 56) u107 107) u120 120)⟩,⟨(R u71 Z1169 71),Z2334,Z3868,Z6986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7134 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u121 (R u91 Z1274 91) 121),(R u48 Z2404 48),(R Z4059 u90 90)⟩,⟨⟨(R u7 Z342 7),(R Z7646 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u91 Z1592 91),(R u62 (R u57 Z2971 57) 62),(R Z4435 u107 107)⟩,⟨(R Z676 u30 30),(R Z1895 u53 53),Z3373,(R (R Z5274 u56 56) u120 120)⟩,⟨(R (R Z942 u3 3) u27 27),Z2159,Z3665,(R Z5816 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z7223,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u91 Z1385 91),(R u48 Z2463 48),(R (R Z4155 u84 84) u107 107)⟩,⟨⟨(R u65 Z427 65),(R (R Z7744 u28 28) u98 98),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1646,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4590 u107 107)⟩,⟨(R u7 Z710 7),Z1945,Z3449,(R (R Z5389 u90 90) u107 107)⟩,⟨Z1076,(R u48 Z2243 48),Z3719,Z6888⟩⟩,⟨⟨⟨Z269,Z7332,Z269,Z269⟩,Z1475,(R u116 (R u114 Z2695 114) 116),(R Z4271 u90 90)⟩,⟨Z493,(R Z1735 u50 50),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R (R Z4726 u56 56) u120 120)⟩,⟨(R u71 Z749 71),(R u71 Z2007 71),Z3530,(R (R Z5585 u56 56) u120 120)⟩,⟨(R u7 Z1139 7),(R (R Z2289 u107 107) u112 112),Z3825,Z6923⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z7447 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1555,(R u117 Z2865 117),Z4379⟩,⟨Z615,Z1818,(R Z3263 u125 125),(R (R Z5054 u56 56) u120 120)⟩,⟨(R u1 Z823 1),(R Z2078 u112 112),Z3610,(R (R Z5705 u56 56) u120 120)⟩,⟨(R u71 Z1175 71),(R (R Z2344 u110 110) u125 125),Z3876,Z7023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7158,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u121 Z1280 121),(R u48 Z2408 48),Z4079⟩,⟨⟨(R u71 Z363 71),(R Z7691 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1603,(R u57 Z3020 57),(R (R Z4459 u56 56) u120 120)⟩,⟨Z680,(R u117 Z1905 117),Z3386,(R (R Z5310 u56 56) u120 120)⟩,⟨(R u4 Z976 4),(R (R (R Z2187 u98 98) u110 110) u122 122),Z3689,Z5837⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),(R Z7252 u28 28),(R u12 (R u4 Z161 4) 12),(R u12 (R u4 Z161 4) 12)⟩,(R u91 Z1390 91),(R (R u48 Z2479 48) u64 64),(R Z4182 u84 84)⟩,⟨⟨Z436,(R Z7760 u28 28),Z436,Z436⟩,Z1652,(R u116 Z3105 116),(R Z4618 u107 107)⟩,⟨(R u7 Z720 7),(R (R (R Z1976 u98 98) u110 110) u118 118),Z3456,(R (R (R Z5415 u56 56) u90 90) u120 120)⟩,⟨(R (R Z1098 u18 18) u30 30),(R u48 Z2248 48),Z3739,Z6892⟩⟩,⟨⟨⟨Z292,(R Z7356 u28 28),Z292,Z292⟩,(R Z1495 u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z4282 u90 90)⟩,⟨(R (R Z541 u76 76) u107 107),Z1782,(R Z3233 u64 64),(R (R Z4934 u56 56) u120 120)⟩,⟨(R u48 (R u12 Z771 12) 48),(R u71 Z2016 71),Z3563,Z5609⟩,⟨(R u7 Z1146 7),(R (R (R Z2293 u76 76) u107 107) u112 112),Z3858,Z6934⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z7465 u98 98),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1578 u27 27),(R u57 Z2938 57),(R Z4387 u107 107)⟩,⟨Z628,(R u4 Z1827 4),(R (R Z3315 u112 112) u120 120),(R (R (R Z5112 u56 56) u84 84) u120 120)⟩,⟨(R u82 (R u65 Z843 65) 82),(R (R Z2082 u112 112) u120 120),Z3615,(R (R Z5750 u56 56) u120 120)⟩,⟨(R Z1205 u56 56),(R u62 Z2354 62),Z3880,(R Z7043 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17717 ok17717)
