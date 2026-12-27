import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s40064 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408201) (lf 7305793440084505690132) (lf 90117)) (node (lf 14966579351) (lf 1035944471588290644) (lf 122060287049822) (lf 14966579351)) (node (lf 6644359235) (lf 954865382698156090) (lf 6644359235) (lf 6644359235)) (node (lf 1013431976446263456) (lf 118761215451216) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1155211) (lf 3539315) (lf 828753601236353050) (lf 1155211)) (node (lf 30239724199971) (lf 1117019160754192486) (lf 30239724199971) (lf 30239724199971)) (node (lf 119310502125765) (lf 1117002666804428872) (lf 119310502125765) (lf 119310502125765)) (node (lf 8121032777) (lf 972865489569316872) (lf 8121032777) (lf 8121032777))) (node (node (lf 3422724115) (lf 837764097751072812) (lf 101166076461092) (lf 3422724115)) (node (lf 846773498580123788) (lf 837764092583657516) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 53331750412361) (lf 1035953265735155812) (lf 53331750412361) (lf 53331750412361)) (node (lf 2040055) (lf 8191246156226359771144) (lf 2040055) (lf 2040055))) (node (node (lf 85232590831888008332066826) (lf 981886982408585274) (lf 882802290967740464) (lf 85232590831888008332066826)) (node (lf 11585104751532957843482) (lf 102260353220662) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1117015867454554312) (lf 134702523777060) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326231) (lf 828755799320117260) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597575) (lf 3424597) (lf 5903651740395191353366) (lf 1597575)) (node (lf 10805813393) (lf 125353386082390) (lf 10805813393) (lf 10805813393)) (node (lf 6778593349) (lf 1035930175990972474) (lf 6778593349) (lf 6778593349)) (node (lf 59930162520101) (lf 7674476113383164837896) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 139275) (lf 3506557) (lf 6272631663363885400096) (lf 139275)) (node (lf 7046733833) (lf 900805692213346332) (lf 7046733833) (lf 7046733833)) (node (lf 6107553867) (lf 1035944469373567060) (lf 6107553867) (lf 6107553867)) (node (lf 61030076833871) (lf 7010510420318724866056) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 46731190509573) (lf 1035922481355735084) (lf 7453250308979743342630) (lf 46731190509573)) (node (lf 12819243183) (lf 8486340038001930223660) (lf 12819243183) (lf 12819243183)) (node (lf 5704933395) (lf 134704671031304) (lf 5704933395) (lf 5704933395)) (node (lf 25502367852) (lf 6493920523659648335884) (lf 25502367852) (lf 25502367852))) (node (node (lf 8043618172539877081226) (lf 954868683179196480) (lf 909834889216999492) (lf 8043618172539877081226)) (node (lf 12685107357) (lf 954873077803057206) (lf 12685107357) (lf 12685107357)) (node (lf 120410684874907) (lf 1103492970520854566) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244321) (lf 7305793435686459179020) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 7305658333195195957270) (lf 4630814725)) (node (lf 6644097059) (lf 1035947767908483083) (lf 6644097059) (lf 6644097059)) (node (lf 1026937276495052932) (lf 9150539929242110165056) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731273482279) (lf 8191020976244990836744) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1695883) (lf 85765531074571) (lf 999900283084193824) (lf 1695883)) (node (lf 102816082665643) (lf 864776897476165660) (lf 102816082665643) (lf 102816082665643)) (node (lf 7315480589) (lf 9150621005030519259220) (lf 7315480589) (lf 7315480589)) (node (lf 1007735) (lf 828759097586614280) (lf 1007735) (lf 1007735))) (node (node (lf 10256777031044682629126) (lf 116557292929078) (lf 101166210678822) (lf 10256777031044682629126)) (node (lf 11879702701) (lf 900814490588217388) (lf 11879702701) (lf 11879702701)) (node (lf 1531270608053633044) (lf 1103496267310956556) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260675) (lf 6272586616372495335436) (lf 3260675) (lf 3260675))) (node (node (lf 88521223348365) (lf 109960223178824) (lf 122058139566174) (lf 88521223348365)) (node (lf 12953575599) (lf 123151745466422) (lf 12953575599) (lf 12953575599)) (node (lf 53332690001999) (lf 134704671359024) (lf 53332690001999) (lf 53332690001999)) (node (lf 3391797) (lf 6125012668180596998164) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122439) (lf 3457383) (lf 118757322981398) (lf 1122439)) (node (lf 303109) (lf 1117015862219309152) (lf 303109) (lf 303109)) (node (lf 1035941177349128326) (lf 9150611986836148224064) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143297191) (lf 7010456377123196321800) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5436088337) (lf 981870490002604060) (lf 828755800930730020) (lf 5436088337)) (node (lf 59926403915789) (lf 1035913683047989276) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731147) (lf 136347495776342) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 101164197412872) (lf 2023635) (lf 2023635))) (node (node (lf 14563942537) (lf 9060565046) (lf 972891879862042662) (lf 14563942537)) (node (lf 20669939732) (lf 8412697176895033917484) (lf 20669939732) (lf 20669939732)) (node (lf 47834326425623) (lf 1103478675795738646) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260685) (lf 7453205258689818394636) (lf 3260685) (lf 3260685))) (node (node (lf 4228128799) (lf 1117002667811340360) (lf 972891881875308612) (lf 4228128799)) (node (lf 106115691323553) (lf 1117018059967332406) (lf 106115691323553) (lf 106115691323553)) (node (lf 193520556818464) (lf 1103490773510832196) (lf 193520556818464) (lf 193520556818464)) (node (lf 3244351) (lf 7674566191972782178324) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548875) (lf 3162443) (lf 882786897804951572) (lf 548875)) (node (lf 53330676293663) (lf 116555346771979) (lf 53330676293663) (lf 53330676293663)) (node (lf 15235326147) (lf 102261695627322) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 5460866824533992112136) (lf 7181475939) (lf 7181475939))) (node (node (lf 1155085) (lf 3424633) (lf 7674593216869081333786) (lf 1155085)) (node (lf 1035923583015338118) (lf 774704901438930972) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502125705) (lf 9150566955237920948296) (lf 119310502125705) (lf 119310502125705)) (node (lf 109412288176133265261609034) (lf 6493992579054663139336) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 12013707411) (lf 900814492534374444) (lf 882795693897973796) (lf 12013707411)) (node (lf 3288719403) (lf 94563771793452) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573321) (lf 1103463281693196296) (lf 123709085573321) (lf 123709085573321)) (node (lf 206716307161192) (lf 909801898499457032) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 120407194837147) (lf 1026922978682372154) (lf 8191246178216592326704) (lf 120407194837147)) (node (lf 103916399583387) (lf 1035930175722176566) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765696389844703002698) (lf 1103492970386636836) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3277083) (lf 7305703363693911605260) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3359063) (lf 7010456384819777716246) (lf 1335443)) (node (lf 123705863938193) (lf 126453166162006) (lf 123705863938193) (lf 123705863938193)) (node (lf 5704818693) (lf 900825484362317888) (lf 5704818693) (lf 5704818693)) (node (lf 13134568226422340206660) (lf 5534689829625983565832) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 253963) (lf 9060139019) (lf 6272640670563140157472) (lf 253963)) (node (lf 1333122666856742920) (lf 1026906483658768412) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 99740291233317385788735498) (lf 8412697198885266473044) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1958119) (lf 7674593206973476683784) (lf 1958119) (lf 1958119))) (node (node (lf 10537312403) (lf 94567328989228) (lf 7231916401692590342182) (lf 10537312403)) (node (lf 16040452267) (lf 7822284272944942678060) (lf 16040452267) (lf 16040452267)) (node (lf 6107586627) (lf 666609718919331852) (lf 6107586627) (lf 6107586627)) (node (lf 16376365244) (lf 7305577262904345001996) (lf 16376365244) (lf 16376365244))) (node (node (lf 15944730714125) (lf 981890280943468608) (lf 909835988728627270) (lf 15944730714125)) (node (lf 864795044787617948) (lf 1026930672914726966) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 990912328639266970) (lf 999890384996515878) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3457321) (lf 7674737324360576057356) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 7453250300183650320406) (lf 13221568645)) (node (lf 15235063971) (lf 1117012562409111559) (lf 15235063971) (lf 15235063971)) (node (lf 47834058006599) (lf 1035933474257289280) (lf 47834058006599) (lf 47834058006599)) (node (lf 61029808365639) (lf 6124994647185017716744) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1433759) (lf 864776899422322716) (lf 972886381901168672) (lf 1433759)) (node (lf 783720904639398026) (lf 8265042150715703230492) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1495254455284219972) (lf 1035947767908483158) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 1007715) (lf 7453277314084833198088) (lf 1007715) (lf 1007715))) (node (node (lf 14563860629) (lf 5771804683) (lf 855775195645329446) (lf 14563860629)) (node (lf 11879686289) (lf 8265096202707324796972) (lf 11879686289) (lf 11879686289)) (node (lf 117112149942421) (lf 1103512759985618956) (lf 117112149942421) (lf 117112149942421)) (node (lf 3449251) (lf 7231817308207136849932) (lf 3449251) (lf 3449251))) (node (node (lf 121506840682637) (lf 981894679258415176) (lf 882809987549134910) (lf 121506840682637)) (node (lf 864796144299262110) (lf 136347495612470) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 12913148743045081579550) (lf 134703329247300) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522869) (lf 7231817312605183361044) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122313) (lf 3441003) (lf 6272613645666841002010) (lf 1122313)) (node (lf 125905692565667) (lf 125351439925259) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 954873077937373256) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108012517094375590) (lf 7674539163777948139528) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 11879456909) (lf 1026906486276390940) (lf 972870989006585892) (lf 11879456909)) (node (lf 11068532857727317475340) (lf 8486484144393913319452) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027448523) (lf 8486529214475047567450) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 7674701293364533772296) (lf 1728691) (lf 1728691))) (node (node (lf 972865490509791368) (lf 136348770959414) (lf 1071975469710950438) (lf 972865490509791368)) (node (lf 34638307581975) (lf 8412724198492798189612) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104422856248672278) (lf 1103472078994309146) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244303) (lf 6272631652368769122316) (lf 3244303) (lf 3244303))) (node (node (lf 6375596059) (lf 116554004594699) (lf 999906876395864132) (lf 6375596059)) (node (lf 106115288670369) (lf 7379562422871689527354) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025212113) (lf 134703328591940) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408193) (lf 6494001592850987663380) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 891794097059708948) (lf 1106053)) (node (lf 10625756950164884652048) (lf 1117009263874179083) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161633475) (lf 9150566947541339553850) (lf 14161633475) (lf 14161633475)) (node (lf 7181459491) (lf 6051162634893771505672) (lf 7181459491) (lf 7181459491))) (node (node (lf 80999653353768227677749252) (lf 3539321) (lf 7453277323980437848090) (lf 80999653353768227677749252)) (node (lf 3288653861) (lf 8043555121041219354652) (lf 3288653861) (lf 3288653861)) (node (lf 119311039013001) (lf 9150593976835685220424) (lf 119311039013001) (lf 119311039013001)) (node (lf 109412288176132714901618730) (lf 7674584199774221926408) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 14161207443) (lf 981879285827190828) (lf 891802893152731172) (lf 14161207443)) (node (lf 3154468903) (lf 1035922479140749356) (lf 3154468903) (lf 3154468903)) (node (lf 123709085524113) (lf 1103472077786349576) (lf 123709085524113) (lf 123709085524113)) (node (lf 136905775325369) (lf 999917873659625480) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 102815008776339) (lf 1035930175722176523) (lf 936845486496284720) (lf 102815008776339)) (node (lf 102816351084699) (lf 954868679756480566) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825607806998102042) (lf 134701181108260) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3391773) (lf 909828289194442764) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3359067) (lf 972865490508840982) (lf 1089541)) (node (lf 15101075617) (lf 136348770959446) (lf 15101075617) (lf 15101075617)) (node (lf 125908377182403) (lf 8486403099391829803072) (lf 125908377182403) (lf 125908377182403)) (node (lf 13134568226422339960868) (lf 6124985639985762959368) (lf 13134568226422339960868) (lf 13134568226422339960868))) (node (node (lf 81605370723245044590002182) (lf 9060401163) (lf 7305658338692754096160) (lf 81605370723245044590002182)) (node (lf 32438747504683) (lf 837755298369716252) (lf 32438747504683) (lf 32438747504683)) (node (lf 119860593516682) (lf 8412724220483030745172) (lf 119860593516682) (lf 119860593516682)) (node (lf 16040911055) (lf 8781397851398063046664) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295474325) (lf 102258474139659) (lf 792724800862027814) (lf 14295474325)) (node (lf 8781505959783715651750) (lf 8486367059599694495788) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916691) (lf 1103473177566429196) (lf 14295916691) (lf 14295916691)) (node (lf 16040845503) (lf 666609717644263436) (lf 16040845503) (lf 16040845503))) (node (node (lf 1279038238836817932) (lf 1035933474257109003) (lf 108864000032838) (lf 1279038238836817932)) (node (lf 35738356211759) (lf 116554004594742) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832853149) (lf 134702523826218) (lf 14832853149) (lf 14832853149)) (node (lf 3391789) (lf 8191264172823892541452) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074183301) (lf 3375461) (lf 118759605059606) (lf 11074183301)) (node (lf 12013887651) (lf 1026943869403299936) (lf 12013887651) (lf 12013887651)) (node (lf 56630687948871) (lf 8486484164185122619456) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798886) (lf 7231799291609604079624) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1187857) (lf 900805696709787676) (lf 6494001601647080685604) (lf 1187857)) (node (lf 1417261) (lf 9150485866255372320796) (lf 1417261) (lf 1417261)) (node (lf 1495254455284170764) (lf 1035951066443415638) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 811059) (lf 792708308187611144) (lf 811059) (lf 811059))) (node (node (lf 14564139159) (lf 119856096297014) (lf 7453376409769309945894) (lf 14564139159)) (node (lf 450611) (lf 9150539918246993887276) (lf 450611) (lf 450611)) (node (lf 121510330671253) (lf 134702523645972) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178761) (lf 693631315408535564) (lf 3178761) (lf 3178761))) (node (node (lf 8117288054694580748428) (lf 1026930672914726923) (lf 7674755366246876266558) (lf 8117288054694580748428)) (node (lf 175926223028256) (lf 119853881704502) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321423) (lf 134704134553680) (lf 15101321423) (lf 15101321423)) (node (lf 3522871) (lf 6051252713483388846100) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13490004101) (lf 3162479) (lf 7305631313796454940698) (lf 13490004101)) (node (lf 1026915284114751620) (lf 1117018059967332363) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874309) (lf 8486457146985404858440) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273498697) (lf 6272613635771236352008) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14026940553) (lf 85770967531548) (lf 7453277329477995986980) (lf 14026940553)) (node (lf 103915460059301) (lf 1008892085552283676) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893198023) (lf 9150621008329054142554) (lf 13893198023) (lf 13893198023)) (node (lf 2007253) (lf 7453367386077380771848) (lf 2007253) (lf 2007253))) (node (node (lf 972878685320413320) (lf 900822189115768890) (lf 101166479114282) (lf 972878685320413320)) (node (lf 93696104730988573316399126) (lf 1026915280154820652) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101272277) (lf 134702523744288) (lf 15101272277) (lf 15101272277)) (node (lf 3178773) (lf 6494001588452941152268) (lf 3178773) (lf 3178773))) (node (node (lf 10805829787) (lf 981901276328181844) (lf 972891882009526342) (lf 10805829787)) (node (lf 869299194036617376) (lf 7822320309438543102010) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025113761) (lf 118760544362566) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522881) (lf 7453232284685629177876) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3260753) (lf 972891878654083092) (lf 1597573)) (node (lf 123705863954589) (lf 119856096297046) (lf 123705863954589) (lf 123705863954589)) (node (lf 4899512387) (lf 9150593969139103825978) (lf 4899512387) (lf 4899512387)) (node (lf 15504007363) (lf 7010393326728413020168) (lf 15504007363) (lf 15504007363))) (node (node (lf 702640716170477700) (lf 3391869) (lf 972881983451938842) (lf 702640716170477700)) (node (lf 7046832167) (lf 774704904928591900) (lf 7046832167) (lf 7046832167)) (node (lf 972888033719779464) (lf 1035937872572366920) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 893029) (lf 8781388844198808289288) (lf 893029) (lf 893029))) (node (node (lf 1220629) (lf 1008900880973791243) (lf 1071946878650482724) (lf 1220629)) (node (lf 7449468967) (lf 837764094462738476) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 134702523547656) (lf 1728595) (lf 1728595)) (node (lf 1007723) (lf 1071931485487693832) (lf 1007723) (lf 1007723))) (node (node (lf 6862900449933387776138) (lf 1116994971229945914) (lf 891817192172601406) (lf 6862900449933387776138)) (node (lf 846779546229620890) (lf 1026926274868150326) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 121510733439179) (lf 101166210834470) (lf 121510733439179) (lf 121510733439179)) (node (lf 3522845) (lf 7305766414088694906892) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 6493992586751244533782) (lf 4630585349)) (node (lf 2617548835) (lf 1026940570868416602) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276696404162) (lf 8043735284817523802176) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1099004218327990436) (lf 7305577260705321746440) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1433745) (lf 774704906874748956) (lf 747685506053357600) (lf 1433745)) (node (lf 58827831861283) (lf 9150422815860589019164) (lf 58827831861283) (lf 58827831861283)) (node (lf 7315529803) (lf 8486529211176512684116) (lf 7315529803) (lf 7315529803)) (node (lf 1949872) (lf 7305676339897124077576) (lf 1949872) (lf 1949872))) (node (node (lf 1237015) (lf 109955995058183) (lf 909828290939273254) (lf 1237015)) (node (lf 4362477613) (lf 900814489246040108) (lf 4362477613) (lf 4362477613)) (node (lf 1744981) (lf 101164466003980) (lf 1744981) (lf 1744981)) (node (lf 15973728446) (lf 6493929530858903093260) (lf 15973728446) (lf 15973728446))) (node (node (lf 86322065875085) (lf 1116998268757737483) (lf 1071967774337515594) (lf 86322065875085)) (node (lf 11732417495893667069982) (lf 1035944469373550646) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1008927827197329564) (lf 1103489672657010736) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3522861) (lf 118756651892748) (lf 3522861) (lf 3522861)))) (node (node (node (lf 73735) (lf 3506533) (lf 8191246163922941165590) (lf 73735)) (node (lf 3020202019) (lf 123154362876000) (lf 3020202019) (lf 3020202019)) (node (lf 927851487757353094) (lf 1008911876761583680) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407143526599) (lf 8191029983444245594120) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5435957261) (lf 85767678558219) (lf 972868789983297572) (lf 5435957261)) (node (lf 59926403964965) (lf 954848890023739420) (lf 59926403964965) (lf 59926403964965)) (node (lf 6376005711) (lf 125351439925334) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 891813890416492552) (lf 2007267) (lf 2007267))) (node (node (lf 12416360585) (lf 123154631229494) (lf 891803992664358950) (lf 12416360585)) (node (lf 12550824099) (lf 1035922479141011500) (lf 12550824099) (lf 12550824099)) (node (lf 9003002017000365523092) (lf 1103496267847827476) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326217) (lf 828750301761896460) (lf 3326217) (lf 3326217))) (node (node (lf 8117414157133615890572) (lf 1035937874786959432) (lf 7674737355146901635140) (lf 8117414157133615890572)) (node (lf 106115691421873) (lf 123152416636982) (lf 106115691421873) (lf 106115691421873)) (node (lf 1008928926708908190) (lf 134706147819630) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473723) (lf 7010483405318030360596) (lf 3473723) (lf 3473723)))) (node (node (node (lf 106507) (lf 3359091) (lf 6125057707475405668378) (lf 106507)) (node (lf 3691307043) (lf 126453166194790) (lf 3691307043) (lf 3691307043)) (node (lf 12101532530700077023300) (lf 1008916274136924232) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7047274569) (lf 7231844327605877866504) (lf 7047274569) (lf 7047274569))) (node (node (lf 7674638256168252833928) (lf 1116978477548142603) (lf 882806693040783396) (lf 7674638256168252833928)) (node (lf 103915728511117) (lf 9150611967044938924060) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714439) (lf 9150612004428334268512) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 882780300735184904) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738724379) (lf 954865381221548043) (lf 118759605272624) (lf 50031738724379)) (node (lf 34638576050203) (lf 1116987273641803820) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930377) (lf 118757994225696) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162391) (lf 7305658327697637818380) (lf 3162391) (lf 3162391))) (node (node (lf 10671579287) (lf 1026937269984591879) (lf 1071965570348154950) (lf 10671579287)) (node (lf 5033730115) (lf 8412616119798322495546) (lf 5033730115) (lf 5033730115)) (node (lf 123709622460577) (lf 1103503968053215306) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227975) (lf 972874286467776532) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155653) (lf 3424585) (lf 7453367392674450538516) (lf 155653)) (node (lf 14966841503) (lf 1035944469373550603) (lf 1071978771601277022) (lf 14966841503)) (node (lf 13356277955) (lf 9150539925943575281722) (lf 13356277955) (lf 13356277955)) (node (lf 1013430876934635680) (lf 134704133898320) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1269899) (lf 3252619) (lf 7010510430214329516058) (lf 1269899)) (node (lf 56628540137507) (lf 136347495776263) (lf 56628540137507) (lf 56628540137507)) (node (lf 110514274869385) (lf 8412697192288196706376) (lf 110514274869385) (lf 110514274869385)) (node (lf 59930564976683) (lf 720650714149552136) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1812127763) (lf 837764092583575563) (lf 1071957877390688292) (lf 1812127763)) (node (lf 846771849111306380) (lf 864785690750533676) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510223433) (lf 9150621013826612281444) (lf 6510223433) (lf 6510223433)) (node (lf 16712130791) (lf 891787499989942280) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590957989897410068490) (lf 981886979388424203) (lf 7453376415266868084784) (lf 85232590957989897410068490)) (node (lf 11585104749883086422042) (lf 981886979388424246) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1794139) (lf 1103486373316771876) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 7453250294686092181516) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204363) (lf 3473749) (lf 6051225692985136201750) (lf 1204363)) (node (lf 12953329821) (lf 125353654517846) (lf 12953329821) (lf 12953329821)) (node (lf 4899512325) (lf 9150620990736868098106) (lf 4899512325) (lf 4899512325)) (node (lf 55531981545509) (lf 972854494452875272) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 253969) (lf 3539325) (lf 6493992592248802672672) (lf 253969)) (node (lf 7046832137) (lf 954848888547098652) (lf 7046832137) (lf 7046832137)) (node (lf 7181295691) (lf 116555346788436) (lf 7181295691) (lf 7181295691)) (node (lf 61030076833839) (lf 7231871349203642138632) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5704491029) (lf 1035922479140667403) (lf 765703203097755686) (lf 5704491029)) (node (lf 16040468655) (lf 837764095804915756) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 118756383612936) (lf 6107619411) (lf 6107619411)) (node (lf 2007261) (lf 828743704692031500) (lf 2007261) (lf 2007261))) (node (node (lf 1286173) (lf 954868679756480523) (lf 936856486981271620) (lf 1286173)) (node (lf 12953559213) (lf 109956934729782) (lf 12953559213) (lf 12953559213)) (node (lf 999920078253867210) (lf 1103496269055787046) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277089) (lf 882782499758440460) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9463472261) (lf 3342687) (lf 8191102048734865047574) (lf 9463472261)) (node (lf 11208532131) (lf 1035947770391609434) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276696404100) (lf 981890277923536960) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 61029942616135) (lf 666607518621007880) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1302663) (lf 85771235541020) (lf 101165808025632) (lf 1302663)) (node (lf 102815948431523) (lf 9150449837458353291292) (lf 102815948431523) (lf 102815948431523)) (node (lf 7315529797) (lf 1117009263874359380) (lf 7315529797) (lf 7315529797)) (node (lf 974947) (lf 7010555456314998652936) (lf 974947) (lf 974947))) (node (node (lf 10671546515) (lf 116553870131211) (lf 1071957877524906022) (lf 10671546515)) (node (lf 12953460911) (lf 9150485875051465343020) (lf 12953460911) (lf 12953460911)) (node (lf 186922681532436) (lf 118756652048396) (lf 186922681532436) (lf 186922681532436)) (node (lf 3285391) (lf 6493947545257412608012) (lf 3285391) (lf 3285391))) (node (node (lf 103914654638229) (lf 109960491614280) (lf 130854232637544) (lf 103914654638229)) (node (lf 12953575583) (lf 125351037157430) (lf 12953575583) (lf 12953575583)) (node (lf 53332690001951) (lf 1103503966308384816) (lf 53332690001951) (lf 53332690001951)) (node (lf 3424565) (lf 6272586620770541846548) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1237127) (lf 3539303) (lf 999881587628425238) (lf 1237127)) (node (lf 827429) (lf 1035953267681312868) (lf 827429) (lf 827429)) (node (lf 1646665) (lf 1035933474525855808) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846534) (lf 7231817306008113594376) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 5436219409) (lf 1008892087498440732) (lf 7010528450110397169700) (lf 5436219409)) (node (lf 11068262641749675245580) (lf 85769021210652) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6375989319) (lf 8412724223781565628506) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 7231979435594699227144) (lf 2023603) (lf 2023603))) (node (node (lf 14564139169) (lf 9329000502) (lf 936839988938145830) (lf 14564139169)) (node (lf 169328146415636) (lf 8486484153190006341676) (lf 169328146415636) (lf 169328146415636)) (node (lf 52232641372183) (lf 134702523662358) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293453) (lf 7674566187574735667212) (lf 3293453) (lf 3293453))) (node (node (lf 6375612447) (lf 1117002666804314123) (lf 936856481612562500) (lf 6375612447)) (node (lf 106115557171377) (lf 126450951569462) (lf 106115557171377) (lf 106115557171377)) (node (lf 1585320401457250336) (lf 1103492972534120516) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277119) (lf 6125057704176870785044) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 286739) (lf 3375437) (lf 7674737328758622568468) (lf 286739)) (node (lf 53330676293661) (lf 116557561544788) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624729795) (lf 1116994970223034426) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 5534653800828964536328) (lf 7181492323) (lf 7181492323))) (node (node (lf 1946263557) (lf 3449251) (lf 8191102050933888303130) (lf 1946263557)) (node (lf 126455045701766) (lf 7379472334386467536924) (lf 126455045701766) (lf 126455045701766)) (node (lf 119311039013061) (lf 8412724213885960978504) (lf 119311039013061) (lf 119311039013061)) (node (lf 109412288176133265261609002) (lf 828752500516749320) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 14161191059) (lf 900814492802809900) (lf 7453376408669798318116) (lf 14161191059)) (node (lf 3288719399) (lf 981879282806997036) (lf 3288719399) (lf 3288719399)) (node (lf 14027448521) (lf 1103464381204840456) (lf 14027448521) (lf 14027448521)) (node (lf 206716307161192) (lf 972891877848776712) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 102814874558611) (lf 1026922976333217803) (lf 891809490222497840) (lf 102814874558611)) (node (lf 105015911276715) (lf 102261695397942) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765696389844703002650) (lf 1103496268921569316) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293467) (lf 972874285930905612) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597587) (lf 3408215) (lf 6125039690877872898070) (lf 1597587)) (node (lf 123708011454621) (lf 9329000534) (lf 123708011454621) (lf 123708011454621)) (node (lf 97926681115941660810297348) (lf 8043681241621995257920) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13134568226422340206628) (lf 5682263782215928414216) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 385035) (lf 105562176487435) (lf 6494001599448057430048) (lf 385035)) (node (lf 1333122667527831560) (lf 1035913683047727132) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 120410416439491) (lf 8486484175180238897236) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040911023) (lf 972868788104249352) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295408787) (lf 1116987273641295883) (lf 7305703377987562766374) (lf 14295408787)) (node (lf 12819226791) (lf 864785692227010604) (lf 12819226791) (lf 12819226791)) (node (lf 6107586579) (lf 1103466580496564236) (lf 6107586579) (lf 6107586579)) (node (lf 16577847519) (lf 7453151215494289850380) (lf 16577847519) (lf 16577847519))) (node (node (lf 18143888187405) (lf 981890281211904064) (lf 936857586492899398) (lf 18143888187405)) (node (lf 1564735) (lf 1035937872303685686) (lf 1564735) (lf 1564735)) (node (lf 999919527894007962) (lf 134701315325990) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195179) (lf 972886380558991372) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 7231916392896497319958) (lf 10000375941)) (node (lf 11476983971) (lf 1117012563415990362) (lf 11476983971) (lf 11476983971)) (node (lf 56630151028807) (lf 105560230510656) (lf 56630151028807) (lf 56630151028807)) (node (lf 56631493189671) (lf 6493929528659879837704) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1695903) (lf 864776894657298443) (lf 891800694129475616) (lf 1695903)) (node (lf 837765199746654346) (lf 8412616103305648078876) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1495239061718728716) (lf 119853881704534) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 1007699) (lf 7674638242969750470664) (lf 1007699) (lf 1007699))) (node (node (lf 14563942551) (lf 9328836662) (lf 7674728331454972461094) (lf 14563942551)) (node (lf 12953460881) (lf 8412670155297269645356) (lf 12953460881) (lf 12953460881)) (node (lf 121510599237829) (lf 1103472078591655956) (lf 121510599237829) (lf 121510599237829)) (node (lf 3514795) (lf 7305604284502109274124) (lf 3514795) (lf 3514795))) (node (node (lf 103914386137229) (lf 1008916276754251848) (lf 7674737351848366751806) (lf 103914386137229)) (node (lf 1581121) (lf 1008926169741606966) (lf 1581121) (lf 1581121)) (node (lf 123710025195727) (lf 134703463465030) (lf 123710025195727) (lf 123710025195727)) (node (lf 3359031) (lf 7305604288900155785236) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4899020805) (lf 3457387) (lf 828750302701420570) (lf 4899020805)) (node (lf 125905692565637) (lf 125353654567012) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874311) (lf 8043735289215570313288) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108016365720617126) (lf 972862191034384392) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 14026940557) (lf 1035913685262712860) (lf 765702103586127908) (lf 14026940557)) (node (lf 11068532859376786243596) (lf 981870487788011548) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027448519) (lf 1026940568922259546) (lf 14027448519) (lf 14027448519)) (node (lf 1108019663920054450) (lf 972881982243979272) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 972878685320429716) (lf 864793392096739386) (lf 999890383721447462) (lf 972878685320429716)) (node (lf 11437512784544503578662) (lf 8486511174787770613804) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12618104419007622332438) (lf 1103475377529241626) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260687) (lf 972867688861040652) (lf 3260687) (lf 3260687))) (node (node (lf 4228112407) (lf 116557561380948) (lf 8781650085962545086532) (lf 4228112407)) (node (lf 869299194305118384) (lf 864793388808405050) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123710025212065) (lf 1103512763743715396) (lf 123710025212065) (lf 123710025212065)) (node (lf 3440961) (lf 828753600833699860) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 7674755343157132083220) (lf 1138821)) (node (lf 10625756967207516225552) (lf 1117009265149542484) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235375299) (lf 8412724206189379584058) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 6124949611188743929864) (lf 15504023779) (lf 15504023779))) (node (node (lf 95118293082253) (lf 3187075) (lf 855785094605422618) (lf 95118293082253)) (node (lf 2617548809) (lf 8264916049926136627228) (lf 2617548809) (lf 2617548809)) (node (lf 972891882211819716) (lf 8486529204579442917448) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7315742821) (lf 972867688592605192) (lf 7315742821) (lf 7315742821))) (node (node (lf 12013756563) (lf 981879282806915083) (lf 936838889426518052) (lf 12013756563)) (node (lf 4228243499) (lf 94565113970732) (lf 4228243499) (lf 4228243499)) (node (lf 14027399313) (lf 738665113934135304) (lf 14027399313) (lf 14027399313)) (node (lf 136905708437720) (lf 118756383457288) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 120407194820755) (lf 1035930178205564986) (lf 999917876343980080) (lf 120407194820755)) (node (lf 855787295844221098) (lf 105558888153142) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610379350227) (lf 1103512761596231716) (lf 122610379350227) (lf 122610379350227)) (node (lf 3440925) (lf 936849886958714892) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3391835) (lf 720658410730946582) (lf 872488965)) (node (lf 123708011454609) (lf 1008926172358901850) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377215173) (lf 900825485704495168) (lf 125908377215173) (lf 125908377215173)) (node (lf 125909316706469) (lf 6493920521460625080328) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1187979) (lf 126452897726475) (lf 7453232291282698944544) (lf 1187979)) (node (lf 32438613270563) (lf 8043618171436002656284) (lf 32438613270563) (lf 32438613270563)) (node (lf 119860392116362) (lf 8486511196778003169364) (lf 119860392116362) (lf 119860392116362)) (node (lf 16040911023) (lf 6494019600652427411464) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295408773) (lf 102263909990454) (lf 855785095410728998) (lf 14295408773)) (node (lf 1450033) (lf 864785693569187884) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 1103475376589717516) (lf 14698569923) (lf 14698569923)) (node (lf 16510730462) (lf 5682272791614206427148) (lf 16510730462) (lf 16510730462))) (node (node (lf 1279039888305586188) (lf 1035933476740448320) (lf 1071965575314260038) (lf 1279039888305586188)) (node (lf 35738356211743) (lf 981901273039798326) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305045) (lf 1103489672254357546) (lf 15101305045) (lf 15101305045)) (node (lf 3440941) (lf 909804097522712588) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221666949) (lf 3391845) (lf 101165136936982) (lf 13221666949)) (node (lf 15235113123) (lf 1035951068658057312) (lf 15235113123) (lf 15235113123)) (node (lf 98530627489893313900199942) (lf 981890278997311552) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214755541699262988326) (lf 7305586267904576503816) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1140957193) (lf 954848891969896476) (lf 828753601907441700) (lf 1140957193)) (node (lf 26941055131685) (lf 954848888681562140) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 123152416637014) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 8781442887394336833544) (lf 679987) (lf 679987))) (node (node (lf 10805747849) (lf 123151745204231) (lf 7674737338654227218470) (lf 10805747849)) (node (lf 483379) (lf 981879282807259180) (lf 483379) (lf 483379)) (node (lf 9003002018649834406084) (lf 1103486372243030036) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211529) (lf 6051252709085342334988) (lf 3211529) (lf 3211529))) (node (node (lf 8117414157133615939732) (lf 1026930675532202056) (lf 936853183077679166) (lf 8117414157133615939732)) (node (lf 1441187619047604256) (lf 1117012562409111606) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101321375) (lf 16443441336) (lf 15101321375) (lf 15101321375)) (node (lf 3359035) (lf 6125039689778361270292) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13490069641) (lf 3285391) (lf 7453205266386399789082) (lf 13490069641)) (node (lf 125355399856260) (lf 1117018061242564708) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120437257) (lf 954873079279550536) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274597) (lf 6493974564656153624584) (lf 7047274597) (lf 7047274597))) (node (node (lf 11879587985) (lf 85769020735499) (lf 972874287541518372) (lf 11879587985)) (node (lf 95119232770189) (lf 9150593952646429409308) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 1117012562409242714) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 7674728314962298044424) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 900822184887795723) (lf 7453340383171314171946) (lf 1269787)) (node (lf 16711688377) (lf 9150611975841031946284) (lf 16711688377) (lf 16711688377)) (node (lf 136903762026697) (lf 1103489671583268896) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195157) (lf 828753600296828940) (lf 3195157) (lf 3195157))) (node (node (lf 10805829783) (lf 1008922871206674439) (lf 936857581124190278) (lf 10805829783)) (node (lf 869298094524989600) (lf 900822185827434554) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 123709890961617) (lf 134703462809670) (lf 123709890961617) (lf 123709890961617)) (node (lf 3547567) (lf 972868788909555732) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3342673) (lf 936830093333495828) (lf 1138823)) (node (lf 12953329823) (lf 123154362794070) (lf 12953329823) (lf 12953329823)) (node (lf 5704818755) (lf 8486529196882861523002) (lf 5704818755) (lf 5704818755)) (node (lf 15504007331) (lf 7231754255613330292744) (lf 15504007331) (lf 15504007331))) (node (node (lf 774698310208405636) (lf 3416479) (lf 972886381498515482) (lf 774698310208405636)) (node (lf 7046750217) (lf 9150359765465805717532) (lf 7046750217) (lf 7046750217)) (node (lf 972891882211819656) (lf 9150620998433449492552) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7315693613) (lf 6272640657369000624136) (lf 7315693613) (lf 7315693613))) (node (node (lf 1946329107) (lf 1008900883859898412) (lf 828755801064947750) (lf 1946329107)) (node (lf 7449600047) (lf 8043618180232095678508) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 1103486371437723656) (lf 5839167571) (lf 5839167571)) (node (lf 1007707) (lf 6051198665889813790732) (lf 1007707) (lf 1007707))) (node (node (lf 8043492070650799079562) (lf 1116994970222805003) (lf 118760007991358) (lf 8043492070650799079562)) (node (lf 855786745484361882) (lf 1035933474257109046) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 121510733373595) (lf 1103486373450989606) (lf 121510733373595) (lf 121510733373595)) (node (lf 3490079) (lf 7453340366678639755276) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 6494001593950499291158) (lf 1409392645)) (node (lf 2885984291) (lf 1026940568519524363) (lf 2885984291) (lf 2885984291)) (node (lf 954873085387358340) (lf 8412670166292385923136) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 134155788124324) (lf 7453151213295266594824) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1695889) (lf 774704900767711243) (lf 7231916398394055458848) (lf 1695889)) (node (lf 90067113590792198824411146) (lf 7379562406379015110684) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436432397) (lf 1026937270387376212) (lf 5436432397) (lf 5436432397)) (node (lf 15973613744) (lf 7453250292487068925960) (lf 15973613744) (lf 15973613744))) (node (node (lf 47832446984211) (lf 109960223064118) (lf 936849888703545382) (lf 47832446984211)) (node (lf 35737416605713) (lf 8043681230626878980140) (lf 35737416605713) (lf 35737416605713)) (node (lf 46734814781461) (lf 1103489670241091596) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162371) (lf 7231799293808627335180) (lf 3162371) (lf 3162371))) (node (node (lf 103914386186389) (lf 1116998270033264704) (lf 118761215950928) (lf 103914386186389)) (node (lf 106115691405487) (lf 116555346772022) (lf 106115691405487) (lf 106115691405487)) (node (lf 1826911) (lf 1103490772168654896) (lf 1826911) (lf 1826911)) (node (lf 3178801) (lf 5682272796012252938260) (lf 3178801) (lf 3178801)))) (node (node (node (lf 188423) (lf 3539301) (lf 891795196571336726) (lf 188423)) (node (lf 6778298403) (lf 1117015860944044039) (lf 6778298403) (lf 6778298403)) (node (lf 8486430125394151096454) (lf 9150593972437638709312) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143526567) (lf 675614717875765256) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 2214731785) (lf 85771235803164) (lf 8191102056431446442020) (lf 2214731785)) (node (lf 26941055082509) (lf 9150539909450900865052) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 1117018059967332438) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 936849886690279432) (lf 2007251) (lf 2007251))) (node (node (lf 14563844233) (lf 126452897726518) (lf 972888581327110182) (lf 14563844233)) (node (lf 12550824083) (lf 94565114232876) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834291348) (lf 134700107366420) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178765) (lf 7010483400919983849484) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 109960223342664) (lf 972886384317087812) (lf 1302559)) (node (lf 106115691421857) (lf 1117015860944044086) (lf 106115691421857) (lf 106115691421857)) (node (lf 1843297) (lf 1103489673596534846) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 7231844334202947633172) (lf 3506491) (lf 3506491)))) (node (node (node (lf 221195) (lf 3391859) (lf 6272631660065350516762) (lf 221195)) (node (lf 3691372583) (lf 1117019159478976519) (lf 3691372583) (lf 3691372583)) (node (lf 12101532526851584983048) (lf 1026930672914841672) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 66527500738633) (lf 7305631303900850290696) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1204243) (lf 1116978478823964700) (lf 891813892295540772) (lf 1204243)) (node (lf 103915460010125) (lf 1035913683316555804) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 1035951066711900256) (lf 16040845519) (lf 16040845519)) (node (lf 7986798679) (lf 7453376393276635529224) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738740763) (lf 954865384912748602) (lf 101166881767472) (lf 50031738740763)) (node (lf 32439015923739) (lf 864793387331960886) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101272265) (lf 1103473179177041956) (lf 15101272265) (lf 15101272265)) (node (lf 3211543) (lf 7453232280287582666764) (lf 3211543) (lf 3211543))) (node (node (lf 12819095707) (lf 1026937272333533268) (lf 118760812642378) (lf 12819095707)) (node (lf 5570601027) (lf 8486403096093294919738) (lf 5570601027) (lf 5570601027)) (node (lf 1013431976714764496) (lf 134703731245130) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260743) (lf 792714905257377812) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286725) (lf 3457353) (lf 7674728321559367811092) (lf 286725)) (node (lf 8191210140627843104918) (lf 1035944471856726100) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624713411) (lf 1008908577555529786) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 16443441256) (lf 1859683) (lf 1859683))) (node (node (lf 1400971) (lf 3375481) (lf 7305658335394219212826) (lf 1400971)) (node (lf 56628540203047) (lf 136347495776267) (lf 56628540203047) (lf 56628540203047)) (node (lf 119311039013063) (lf 8486484168583169130568) (lf 119311039013063) (lf 119311039013063)) (node (lf 61030076604459) (lf 6125057697579801018376) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10134659219) (lf 837764098019508268) (lf 855774096133701668) (lf 10134659219)) (node (lf 846773498580074636) (lf 900814488306368556) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6510223377) (lf 1117018059967381604) (lf 6510223377) (lf 6510223377)) (node (lf 2023655) (lf 7674755336560062316552) (lf 2023655) (lf 2023655))) (node (node (lf 87421711769747) (lf 981886982677020730) (lf 7674737344151785357360) (lf 87421711769747)) (node (lf 105016045559963) (lf 1008908577555300406) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909905947) (lf 1103489671851704356) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195163) (lf 972870987395973132) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335435) (lf 3490133) (lf 6125012669280108625942) (lf 1335435)) (node (lf 15100813469) (lf 126452897726550) (lf 15100813469) (lf 15100813469)) (node (lf 55531042054213) (lf 1116994970223198266) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139018789) (lf 8190984947447971807240) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 385041) (lf 3383707) (lf 828752502127362080) (lf 385041)) (node (lf 1333091880531165192) (lf 85767678771228) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 6107521091) (lf 1117009263874195540) (lf 6107521091) (lf 6107521091)) (node (lf 1648378493627121710) (lf 7305658325498614562824) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 5704425477) (lf 1035922481624170540) (lf 828759099599880230) (lf 5704425477)) (node (lf 11745452199) (lf 9150422824656682041388) (lf 11745452199) (lf 11745452199)) (node (lf 5839151171) (lf 1103503963624030216) (lf 5839151171) (lf 5839151171)) (node (lf 2007229) (lf 7010429357724455305228) (lf 2007229) (lf 2007229))) (node (node (lf 18143888236565) (lf 954868683447631936) (lf 999906881764573252) (lf 18143888236565)) (node (lf 12953559197) (lf 981894675969933366) (lf 12953559197) (lf 12953559197)) (node (lf 999920078253867162) (lf 134704671277094) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293473) (lf 8781532961585907662860) (lf 3293473) (lf 3293473)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 747680008495218710) (lf 10000343173)) (node (lf 11476967587) (lf 119853881704459) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 1008911876090413120) (lf 1630279) (lf 1630279)) (node (lf 61029942616103) (lf 5903633718300100444168) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1433735) (lf 837755296490422283) (lf 7305793446681575456800) (lf 1433735)) (node (lf 102816082649251) (lf 7822320292945868685340) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436383245) (lf 1008926169741606998) (lf 5436383245) (lf 5436383245)) (node (lf 974931) (lf 7231916385199915925512) (lf 974931) (lf 974931))) (node (node (lf 86871553228934) (lf 116557561364534) (lf 7305766428382346068006) (lf 86871553228934)) (node (lf 106114751766673) (lf 954857684774584364) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307530437) (lf 1103503963892465676) (lf 119311307530437) (lf 119311307530437)) (node (lf 3318163) (lf 828747003226963980) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682645) (lf 981894678989979720) (lf 7305793463174249873470) (lf 121506840682645)) (node (lf 12819325103) (lf 126450683002934) (lf 12819325103) (lf 12819325103)) (node (lf 105784551419033653416149022) (lf 134701986414640) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3473717) (lf 828747003763834900) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1368199) (lf 3359083) (lf 6051252716781923729434) (lf 1368199)) (node (lf 3020201989) (lf 1035953265466703883) (lf 3020201989) (lf 3020201989)) (node (lf 44535120453701) (lf 9150620994035402981440) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720846502) (lf 7305604282303086018568) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9731940489) (lf 1026906486007955484) (lf 7231889378995314442276) (lf 9731940489)) (node (lf 11068532859376786292772) (lf 1116978477548617756) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449731143) (lf 1008926170412744794) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 7305766411889671651336) (lf 1859795) (lf 1859795))) (node (node (lf 14564139145) (lf 136348502523958) (lf 999917875672891430) (lf 14564139145)) (node (lf 20669825044) (lf 981879283881033772) (lf 20669825044) (lf 20669825044)) (node (lf 65427317907479) (lf 1103489670912180246) (lf 65427317907479) (lf 65427317907479)) (node (lf 3162383) (lf 720652913172807692) (lf 3162383) (lf 3162383))) (node (node (lf 2080595991) (lf 1117002668079775816) (lf 999917877686157380) (lf 2080595991)) (node (lf 106115557171361) (lf 1117019159478976566) (lf 106115557171361) (lf 106115557171361)) (node (lf 193520556703776) (lf 1103496271069052996) (lf 193520556703776) (lf 193520556703776)) (node (lf 3350935) (lf 6493992585651732906004) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3391821) (lf 972886381095862292) (lf 548883)) (node (lf 53330676293649) (lf 1117009263874179079) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161600707) (lf 8412697184591615311930) (lf 14161600707) (lf 14161600707)) (node (lf 6913024035) (lf 5682227753418909384712) (lf 6913024035) (lf 6913024035))) (node (node (lf 3020005381) (lf 3473785) (lf 8781397861293667696666) (lf 3020005381)) (node (lf 126455515504774) (lf 7822194192156302082076) (lf 126455515504774) (lf 126455515504774)) (node (lf 114912455598217) (lf 8486511190180933402696) (lf 114912455598217) (lf 114912455598217)) (node (lf 109412288176133265261412394) (lf 7305649318299359805448) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10403111059) (lf 954857688062918700) (lf 7674737337554715590692) (lf 10403111059)) (node (lf 4228259887) (lf 1008900880973873196) (lf 4228259887) (lf 4228259887)) (node (lf 15101206735) (lf 675614719150833672) (lf 15101206735) (lf 15101206735)) (node (lf 25233924214) (lf 8191291192222633558024) (lf 25233924214) (lf 25233924214))) (node (node (lf 120407060603027) (lf 1026922978950807610) (lf 972888581998198832) (lf 120407060603027)) (node (lf 105015911276699) (lf 1116994970222805046) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696389844702937114) (lf 134704671260708) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326235) (lf 792710507210866700) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597603) (lf 3424599) (lf 828750302432985110) (lf 1597603)) (node (lf 12953329809) (lf 136348502523990) (lf 12953329809) (lf 12953329809)) (node (lf 117111478853827) (lf 8265042170506912530496) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134550210374361710628) (lf 5903624711100845686792) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 647179) (lf 109960223064075) (lf 828753601639006240) (lf 647179)) (node (lf 1400875) (lf 85769020948508) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 981901274113589332) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1958095) (lf 8191102041038283653128) (lf 1958095) (lf 1958095))) (node (node (lf 117108525670547) (lf 1116987274916986924) (lf 972874287675736102) (lf 117108525670547)) (node (lf 16040452263) (lf 8043645201829859950636) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 1103469879031496716) (lf 14698586323) (lf 14698586323)) (node (lf 16577847487) (lf 7674512144379207122956) (lf 16577847487) (lf 16577847487))) (node (node (lf 1279039888305635348) (lf 1026926277217255488) (lf 118760544862278) (lf 1279039888305635348)) (node (lf 35738356244535) (lf 109958276907062) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305051) (lf 1103512761730449446) (lf 15101305051) (lf 15101305051)) (node (lf 3309867) (lf 891789699013197836) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 855785094336987158) (lf 11074117765)) (node (lf 12013854883) (lf 1117012562409111563) (lf 12013854883) (lf 12013854883)) (node (lf 56630687899719) (lf 1116998268757917760) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808136231) (lf 828744803935240200) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695919) (lf 864776899690758172) (lf 936836690403262496) (lf 1695919)) (node (lf 837764100167843978) (lf 8486403079600620503068) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1495254455284219916) (lf 1117012562409111638) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 1007667) (lf 972874285662470152) (lf 1007667) (lf 1007667))) (node (node (lf 12416376969) (lf 119855827861558) (lf 8191237165519779430438) (lf 12416376969)) (node (lf 864788446912544912) (lf 8486457131592242069548) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510599237781) (lf 747678910258659348) (lf 121510599237781) (lf 121510599237781)) (node (lf 3547567) (lf 7453178237092054122508) (lf 3547567) (lf 3547567))) (node (node (lf 121506572181645) (lf 1026930672914726919) (lf 972886383914434622) (lf 121506572181645)) (node (lf 35738356162593) (lf 1026940568519524406) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321435) (lf 108864000188486) (lf 15101321435) (lf 15101321435)) (node (lf 3408183) (lf 7453178241490100633620) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4899086345) (lf 3506539) (lf 7010483408616565243930) (lf 4899086345)) (node (lf 94569074278532) (lf 1117018059967332359) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453641) (lf 8265096218100487585864) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870067985174806694) (lf 6051252706886319079432) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805715081) (lf 1035913683047514123) (lf 828759099465662500) (lf 10805715081)) (node (lf 97318390292645) (lf 9150566931048665137180) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 9150612001129799385178) (lf 14966989007) (lf 14966989007)) (node (lf 2040053) (lf 855758702970912776) (lf 2040053) (lf 2040053))) (node (node (lf 972878684649324680) (lf 864793387331960843) (lf 972874287944171562) (lf 972878684649324680)) (node (lf 11437512784544503578646) (lf 1008900881645305900) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709622493385) (lf 1103492969715548186) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293455) (lf 738667311682322444) (lf 3293455) (lf 3293455))) (node (node (lf 6375596055) (lf 981901276059746388) (lf 909835983359918150) (lf 6375596055)) (node (lf 869299194305118368) (lf 8486367067296275890234) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123710025179345) (lf 1103496271203270726) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473729) (lf 7010510426915794632724) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 972888580119150612) (lf 1204357)) (node (lf 10805829789) (lf 119855827861590) (lf 10805829789) (lf 10805829789)) (node (lf 8338874188302428700867) (lf 8486511182484352008250) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789635) (lf 6272523563778688778248) (lf 15369789635) (lf 15369789635))) (node (node (lf 95118293049477) (lf 3219847) (lf 999900282681540634) (lf 95118293049477)) (node (lf 7046750245) (lf 8412490002516081475612) (lf 7046750245) (lf 7046750245)) (node (lf 7969930299079227113608) (lf 1026930673317609544) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 893035) (lf 8191093033839028895752) (lf 893035) (lf 893035))) (node (node (lf 14161240211) (lf 981879286095626284) (lf 118758262505508) (lf 14161240211)) (node (lf 7449468971) (lf 1116987273641377836) (lf 7449468971) (lf 7449468971)) (node (lf 15101206673) (lf 1103473177297993736) (lf 15101206673) (lf 15101206673)) (node (lf 136905708437688) (lf 1071975467697684488) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 120409073901723) (lf 102263641948218) (lf 118759067811888) (lf 120409073901723)) (node (lf 855787295844221082) (lf 981890277923356726) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610379350219) (lf 1103478676869480486) (lf 122610379350219) (lf 122610379350219)) (node (lf 3473693) (lf 999900281742016524) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 6125057705276382412822) (lf 1409359877)) (node (lf 8265006124671624773776) (lf 1008926169741606923) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907571875973) (lf 9150485886046581620800) (lf 125907571875973) (lf 125907571875973)) (node (lf 134155788370116) (lf 828743704423596040) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 1187975) (lf 136348770959367) (lf 972868789714862112) (lf 1187975)) (node (lf 58827831877675) (lf 8264979100320919928860) (lf 58827831877675) (lf 58827831877675)) (node (lf 981897982089117834) (lf 1008922871877861460) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040730801) (lf 7010528434717234380808) (lf 16040730801) (lf 16040730801))) (node (node (lf 117108525670533) (lf 105562176487478) (lf 882806693175001126) (lf 117108525670533)) (node (lf 35737416622125) (lf 9150449846254446313516) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569875) (lf 1103478675124649996) (lf 14698569875) (lf 14698569875)) (node (lf 16510730430) (lf 6051207673089068548108) (lf 16510730430) (lf 16510730430))) (node (node (lf 88521223397525) (lf 105562176831552) (lf 936859785516154954) (lf 88521223397525)) (node (lf 34638576148527) (lf 1008922871206674486) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101304989) (lf 1103492970789290026) (lf 15101304989) (lf 15101304989)) (node (lf 3457325) (lf 8781559983183671934988) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221798021) (lf 3424613) (lf 7674728322658879438870) (lf 13221798021)) (node (lf 1351717) (lf 1035951066443415563) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 9150566950839874437184) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118569510) (lf 7674521149379438624776) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 2214731789) (lf 954848888546885643) (lf 7305658340891777351716) (lf 2214731789)) (node (lf 26941055131661) (lf 8412670146501176623132) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 1117015860944044118) (lf 5436465227) (lf 5436465227)) (node (lf 13651140118577370775602) (lf 855785093397463048) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 12416458901) (lf 123154362794038) (lf 972886382303821862) (lf 12416458901)) (node (lf 417811) (lf 1008900880974135340) (lf 417811) (lf 417811)) (node (lf 9003002018649834406036) (lf 1103489670777962516) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227913) (lf 6125039685380314759180) (lf 3227913) (lf 3227913))) (node (node (lf 8117414157133615939724) (lf 1035937874518523976) (lf 999917877283504190) (lf 8117414157133615939724)) (node (lf 175926222913568) (lf 1026943867054456886) (lf 175926222913568) (lf 175926222913568)) (node (lf 14967070927) (lf 134705074077790) (lf 14967070927) (lf 14967070927)) (node (lf 3391803) (lf 6272613642368306118676) (lf 3391803) (lf 3391803)))) (node (node (node (lf 900799099506311300) (lf 3309935) (lf 7674566195271317061658) (lf 900799099506311300)) (node (lf 1026915284114751620) (lf 126452897759334) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259970569) (lf 9150539933640156676168) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 828750301493461000) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14027071633) (lf 85771235967004) (lf 792723701350400036) (lf 14027071633)) (node (lf 103915728511141) (lf 8486529180390187106332) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714443) (lf 8486529217773582450784) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 972885280778911752) (lf 8121147495) (lf 8121147495))) (node (node (lf 32437673631771) (lf 900822189384204346) (lf 891806191687614506) (lf 32437673631771)) (node (lf 16644571321) (lf 1035922479409578028) (lf 16644571321) (lf 16644571321)) (node (lf 14564368585) (lf 1103496268653133856) (lf 14564368585) (lf 14564368585)) (node (lf 3227925) (lf 7010510422517748121612) (lf 3227925) (lf 3227925))) (node (node (lf 12819112095) (lf 1008922871206674443) (lf 118760544206918) (lf 12819112095)) (node (lf 1597507) (lf 8043681238323460374586) (lf 1597507) (lf 1597507)) (node (lf 123709890961569) (lf 1103512763877933126) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178821) (lf 747678908983590932) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 118757188763668) (lf 1204359)) (node (lf 15100813471) (lf 123151745466379) (lf 15100813471) (lf 15100813471)) (node (lf 6778560579) (lf 1026922976736215098) (lf 6778560579) (lf 6778560579)) (node (lf 1035953273856082082) (lf 7305541231908302716936) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 774704907479523466) (lf 3441021) (lf 936833391868379162) (lf 774704907479523466)) (node (lf 3288637449) (lf 837755296490635292) (lf 3288637449) (lf 3288637449)) (node (lf 972891882211803272) (lf 1117002666804592712) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 892973) (lf 6494001586253917896712) (lf 892973) (lf 892973))) (node (node (lf 46731190509587) (lf 1026915279751708683) (lf 7010528451209908797478) (lf 46731190509587)) (node (lf 11879702699) (lf 8264979109117012951084) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 1103489669972656136) (lf 6107603027) (lf 6107603027)) (node (lf 1007675) (lf 6124985642184786214924) (lf 1007675) (lf 1007675))) (node (node (lf 8043618172539944263818) (lf 1116994971498381370) (lf 104465953521726) (lf 8043618172539944263818)) (node (lf 12953559227) (lf 105560230330422) (lf 12953559227) (lf 12953559227)) (node (lf 122610245066907) (lf 1103489671985922086) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178785) (lf 7674701295563557027852) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483200005) (lf 3244383) (lf 828753600967917590) (lf 2483200005)) (node (lf 2886000675) (lf 1026940571136852058) (lf 2886000675) (lf 2886000675)) (node (lf 1026930679425286276) (lf 8486457142587358347328) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 7674512142180183867400) (lf 1892455) (lf 1892455))) (node (node (lf 1302667) (lf 774704907143184412) (lf 792721502327144480) (lf 1302667)) (node (lf 90068884478223274941366282) (lf 864776896133988380) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7315480645) (lf 9150611997831264501844) (lf 7315480645) (lf 7315480645)) (node (lf 15973613744) (lf 7674611221371986198536) (lf 15973613744) (lf 15973613744))) (node (node (lf 47832447049751) (lf 109955995058187) (lf 118759605190694) (lf 47832447049751)) (node (lf 11215908654132681342992) (lf 8412616112101741101100) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 186922681647172) (lf 1103490769752735756) (lf 186922681647172) (lf 186922681647172)) (node (lf 3195139) (lf 6051225687487578062860) (lf 3195139) (lf 3195139))) (node (node (lf 103914386186381) (lf 954873081225707592) (lf 114361558171728) (lf 103914386186381)) (node (lf 106115691405471) (lf 1117009263874179126) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690034775) (lf 1103492971191943216) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309873) (lf 675621314945531924) (lf 3309873) (lf 3309873)))) (node (node (node (lf 319495) (lf 3359079) (lf 8191264178321450680342) (lf 319495)) (node (lf 368677) (lf 1117015861950873696) (lf 368677) (lf 368677)) (node (lf 1035937878814244998) (lf 8486529200181396406336) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 135805726941383) (lf 5903651732698609958920) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5435957257) (lf 981870489734168604) (lf 747687705076613156) (lf 5435957257)) (node (lf 59926672416805) (lf 981870486714236956) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302214727) (lf 126450951569494) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 118759604944904) (lf 2007219) (lf 2007219))) (node (node (lf 14564139157) (lf 126450682740747) (lf 909818391173873702) (lf 14564139157)) (node (lf 102266595197074) (lf 1116987273641639980) (lf 102266595197074) (lf 102266595197074)) (node (lf 52232641470535) (lf 1103472078725873686) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195149) (lf 7231844329804901122060) (lf 3195149) (lf 3195149))) (node (node (lf 2214846491) (lf 109960491778120) (lf 8191246189211708604484) (lf 2214846491)) (node (lf 106115691389105) (lf 1035953265466703926) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332689952801) (lf 1103490773108179006) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522875) (lf 7305631310497920057364) (lf 3522875) (lf 3522875)))) (node (node (node (lf 352267) (lf 3424627) (lf 6272640667264605274138) (lf 352267)) (node (lf 6912598055) (lf 1117019160485757030) (lf 6912598055) (lf 6912598055)) (node (lf 12101532530700077006856) (lf 1035937872303800392) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 8121032805) (lf 7453205256490795139080) (lf 8121032805) (lf 8121032805))) (node (node (lf 1543675923) (lf 94561624227851) (lf 909828290805055524) (lf 1543675923)) (node (lf 846773498580123812) (lf 9150620974244193681436) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1712209) (lf 9150621011627589025888) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 7674737322161552801800) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738707987) (lf 102263641784378) (lf 855780693203468336) (lf 50031738707987)) (node (lf 11585104751532957909034) (lf 900822184887795766) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16711950553) (lf 1103475378200330276) (lf 16711950553) (lf 16711950553)) (node (lf 3227927) (lf 8191102043237306908684) (lf 3227927) (lf 3227927))) (node (node (lf 14966579355) (lf 1026937269984591883) (lf 1071967769371410506) (lf 14966579355)) (node (lf 6644342851) (lf 900822187169611834) (lf 6644342851) (lf 6644342851)) (node (lf 1013431976714764448) (lf 1103512764146368586) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293511) (lf 909828289731313684) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 548869) (lf 3490121) (lf 972885281584218132) (lf 548869)) (node (lf 1318945) (lf 116557293109332) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 1035930175722405946) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 134705073422430) (lf 6913040483) (lf 6913040483))) (node (node (lf 1663115) (lf 3408249) (lf 7453232287984164061210) (lf 1663115)) (node (lf 95668720124038) (lf 136348770959466) (lf 95668720124038) (lf 95668720124038)) (node (lf 114912455614601) (lf 981894677043822664) (lf 114912455614601) (lf 114912455614601)) (node (lf 58830516477995) (lf 6272631650169745866760) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10403094675) (lf 864785690750451723) (lf 7453367401470543560740) (lf 10403094675)) (node (lf 1433647) (lf 954857684640120876) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502259728) (lf 1117019159479009382) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2039929) (lf 972888579313844232) (lf 2039929) (lf 2039929))) (node (node (lf 102815008792731) (lf 1008908580441292858) (lf 972886382974910512) (lf 102815008792731)) (node (lf 103916399648923) (lf 1026922976333217846) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232909840411) (lf 1103490771363348516) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244315) (lf 765688909446594572) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597579) (lf 3539285) (lf 6272586621870053474326) (lf 1597579)) (node (lf 106113677893777) (lf 126450683002891) (lf 106113677893777) (lf 106113677893777)) (node (lf 6778691653) (lf 7822320312737077985344) (lf 6778691653) (lf 6778691653)) (node (lf 59930162274341) (lf 630578721601978376) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 647185) (lf 9328574471) (lf 738678306798600224) (lf 647185)) (node (lf 1333122667527847972) (lf 981870486713974812) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 7181393995) (lf 8265123246295321624660) (lf 7181393995) (lf 7181393995)) (node (lf 1648378493358686254) (lf 7453232278088559411208) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 10182981046450943836164) (lf 94565113888779) (lf 7010555472807673069606) (lf 10182981046450943836164)) (node (lf 12819226795) (lf 7379562415175108132908) (lf 12819226795) (lf 12819226795)) (node (lf 5839151123) (lf 134699302060040) (lf 5839151123) (lf 5839151123)) (node (lf 1810621) (lf 7231790286609372577804) (lf 1810621) (lf 1810621))) (node (node (lf 18143888236557) (lf 105562176667712) (lf 107764488405060) (lf 18143888236557)) (node (lf 12684992669) (lf 1008916274136809526) (lf 12684992669) (lf 12684992669)) (node (lf 999920078253801626) (lf 118758396878886) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3408169) (lf 7453376395475658784780) (lf 3408169) (lf 3408169)))) (node (node (node (lf 11074084997) (lf 3408225) (lf 6494019608349008805910) (lf 11074084997)) (node (lf 12013838499) (lf 119856096428122) (lf 12013838499) (lf 12013838499)) (node (lf 47833655337027) (lf 1026926274868330560) (lf 47833655337027) (lf 47833655337027)) (node (lf 57731273252903) (lf 6051207670890045292552) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695879) (lf 837755301926486044) (lf 882793494874718240) (lf 1695879)) (node (lf 6862972516324592599178) (lf 900805693153017884) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7315529741) (lf 1026940568519524438) (lf 7315529741) (lf 7315529741)) (node (lf 974899) (lf 7305703361494888349704) (lf 974899) (lf 974899))) (node (node (lf 10805764245) (lf 9060401206) (lf 7453340380972290916390) (lf 10805764245)) (node (lf 12953460909) (lf 8043735273822407524396) (lf 12953460909) (lf 12953460909)) (node (lf 121510330785989) (lf 134699570495500) (lf 121510330785989) (lf 121510330785989)) (node (lf 3326211) (lf 7010456379322219577356) (lf 3326211) (lf 3326211))) (node (node (lf 103914654638221) (lf 981894675969933323) (lf 972885284402790462) (lf 103914654638221)) (node (lf 12819325087) (lf 7114244150) (lf 12819325087) (lf 12819325087)) (node (lf 12913153249393488019486) (lf 134702926594110) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3506485) (lf 7010456383720266088468) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1630343) (lf 3391851) (lf 6125039693076896153626) (lf 1630343)) (node (lf 6778363941) (lf 1035953267949748324) (lf 6778363941) (lf 6778363941)) (node (lf 57729259987013) (lf 1116998268758081600) (lf 57729259987013) (lf 57729259987013)) (node (lf 1071983720075411622) (lf 7453178234893030866952) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10805715085) (lf 1026906483658555403) (lf 7453250307880231714852) (lf 10805715085)) (node (lf 11068532859376786292748) (lf 8412697168098940895260) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449862223) (lf 9150593986731289870426) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 7453340364479616499720) (lf 1859763) (lf 1859763))) (node (node (lf 828750302433935496) (lf 136347495350283) (lf 118758396723238) (lf 828750302433935496)) (node (lf 34638307680279) (lf 9150566939844758159404) (lf 34638307680279) (lf 34638307680279)) (node (lf 12618104422856248672326) (lf 134700241584150) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211535) (lf 6125057699778824273932) (lf 3211535) (lf 3211535))) (node (node (lf 4228112411) (lf 116557292945492) (lf 118760409989188) (lf 4228112411)) (node (lf 106115557105825) (lf 136347495776310) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025212121) (lf 134704671522884) (lf 123710025212121) (lf 123710025212121)) (node (lf 3375425) (lf 6272640663966070390804) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440973) (lf 8191246162823429537812) (lf 77978150488493595035746308)) (node (lf 10625612834976808796176) (lf 1117009264881107028) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235342531) (lf 981886980462428218) (lf 15235342531) (lf 15235342531)) (node (lf 7181459523) (lf 5903588682303826657288) (lf 7181459523) (lf 7181459523))) (node (node (lf 3020136461) (lf 3506553) (lf 7453250302382673575962) (lf 3020136461)) (node (lf 1035923583015338118) (lf 774704903586414620) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502109321) (lf 1008916274808094792) (lf 119310502109321) (lf 119310502109321)) (node (lf 109412288167125515646877738) (lf 7453223270889304653832) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 12013723795) (lf 954857684640038923) (lf 972886382169604132) (lf 12013723795)) (node (lf 7449485359) (lf 1026915279751790636) (lf 7449485359) (lf 7449485359)) (node (lf 15101206729) (lf 1103469878763061256) (lf 15101206729) (lf 15101206729)) (node (lf 25233924200) (lf 936823496263729160) (lf 25233924200) (lf 25233924200))) (node (node (lf 120409073885339) (lf 1035930177937129530) (lf 972891880533131312) (lf 120409073885339)) (node (lf 105015911211163) (lf 900825483422728246) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696388194831515674) (lf 1103503965503078436) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3375389) (lf 882806691430170636) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7010483406417541988374) (lf 7158066364012550996100)) (node (lf 15100813457) (lf 136347495612427) (lf 15100813457) (lf 15100813457)) (node (lf 125907571876035) (lf 8412616123096857378880) (lf 125907571876035) (lf 125907571876035)) (node (lf 13134568224772871192612) (lf 6051198663690790535176) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 647215) (lf 116557292929035) (lf 7010510433512864399392) (lf 647215)) (node (lf 25841543503907) (lf 1116978477548355612) (lf 25841543503907) (lf 25841543503907)) (node (lf 113263322349706) (lf 9150566961834990714964) (lf 113263322349706) (lf 113263322349706)) (node (lf 1958063) (lf 747672311913824264) (lf 1958063) (lf 1958063))) (node (node (lf 10537312389) (lf 102263641554998) (lf 8191147093527231856678) (lf 10537312389)) (node (lf 16040583343) (lf 8412580083304722071596) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 1103472078054785036) (lf 14295916739) (lf 14295916739)) (node (lf 16577716415) (lf 972858892767887372) (lf 16577716415) (lf 16577716415))) (node (node (lf 1279039888305635340) (lf 1035933476472012864) (lf 999907981276201030) (lf 1279039888305635340)) (node (lf 35738356244527) (lf 1117002666804314166) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832853205) (lf 1103478677137915946) (lf 14832853205) (lf 14832853205)) (node (lf 3375405) (lf 972888579582279692) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 891813891356016662) (lf 13221601413)) (node (lf 15235080355) (lf 1117012563684425818) (lf 15235080355) (lf 15235080355)) (node (lf 56630687883331) (lf 8412697187890150195264) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214782563847118798918) (lf 7010438362724686807048) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7600842271574581133446) (lf 900805696441352220) (lf 6272640672762163413028) (lf 7600842271574581133446)) (node (lf 837765199679471754) (lf 900805694495195164) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1495254454881517580) (lf 1026943867054456918) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 811091) (lf 8191147077034557440008) (lf 811091) (lf 811091))) (node (node (lf 14563860617) (lf 119852807667723) (lf 882796793409601574) (lf 14563860617)) (node (lf 1466419) (lf 954857686116761644) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 1103478675661520916) (lf 119311307415701) (lf 119311307415701)) (node (lf 3383707) (lf 7674539165976971395084) (lf 3383707) (lf 3383707))) (node (node (lf 6936696433977169445004) (lf 1026930675263766600) (lf 891817186803892286) (lf 6936696433977169445004)) (node (lf 175926223028272) (lf 1035947767908483126) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195679) (lf 111063023444042) (lf 123710025195679) (lf 123710025195679)) (node (lf 3424567) (lf 7674539170375017906196) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740205138888510980100) (lf 3539307) (lf 7231844337501482516506) (lf 9740205138888510980100)) (node (lf 125355869642914) (lf 1117018060974129252) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729259986953) (lf 8412670170690432434248) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755045) (lf 6125039683181291503624) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879456905) (lf 1035913685531148316) (lf 7305703376888051138596) (lf 11879456905)) (node (lf 97318390292621) (lf 8486511165991677591580) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 1035947768177016922) (lf 16040730831) (lf 16040730831)) (node (lf 2007269) (lf 7305793433487435923464) (lf 2007269) (lf 2007269))) (node (node (lf 972878685320429704) (lf 864793392365174842) (lf 792726999885283370) (lf 972878685320429704)) (node (lf 11437512780695877238806) (lf 9150593961442522431532) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930389) (lf 1103472079396962336) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326223) (lf 6272640659568023879692) (lf 3326223) (lf 3326223))) (node (node (lf 86441664369572614550798358) (lf 981901273039798283) (lf 8781560015069509140550) (lf 86441664369572614550798358)) (node (lf 869299194305052832) (lf 864793390150582330) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 123710025179297) (lf 134704671539270) (lf 123710025179297) (lf 123710025179297)) (node (lf 3506497) (lf 7305658332095684329492) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 909808495569223700) (lf 1335429)) (node (lf 106113677910173) (lf 119852807929867) (lf 106113677910173) (lf 106113677910173)) (node (lf 1613893) (lf 1008908578226700346) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 6493884492663606050824) (lf 15369789603) (lf 15369789603))) (node (node (lf 6346382602072256233604) (lf 3375485) (lf 7453340374375221149722) (lf 6346382602072256233604)) (node (lf 3288653833) (lf 8486276978811053899804) (lf 3288653833) (lf 3288653833)) (node (lf 936859236700815496) (lf 9150611991234194735176) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315742765) (lf 738665112659066888) (lf 7315742765) (lf 7315742765))) (node (node (lf 7748434236364146507923) (lf 1008900883591462956) (lf 999889284209819684) (lf 7748434236364146507923)) (node (lf 4228243495) (lf 7379535393577343860780) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322158224) (lf 1103478674856214536) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1121531563521802424) (lf 999873891047030792) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 120409073868947) (lf 102263910383674) (lf 1071953475720249392) (lf 120409073868947)) (node (lf 855787295844155546) (lf 1008911876090232886) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610379350171) (lf 134702523793446) (lf 122610379350171) (lf 122610379350171)) (node (lf 3490077) (lf 101164465848332) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3473755) (lf 6272631657866327261206) (lf 2483101701)) (node (lf 1335331) (lf 1026940568519524359) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 954868679890862144) (lf 125908377182341) (lf 125908377182341)) (node (lf 134155788370084) (lf 7231790284410349322248) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1302673) (lf 136348502523915) (lf 8191102054232423186464) (lf 1302673)) (node (lf 58827831894059) (lf 837755299711893532) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436432453) (lf 9150593983432754987092) (lf 5436432453) (lf 5436432453)) (node (lf 1949904) (lf 7231889363602151653384) (lf 1949904) (lf 1949904))) (node (node (lf 954848892909928580) (lf 105557411676171) (lf 891813892429758502) (lf 954848892909928580)) (node (lf 4362477615) (lf 7822320301741961707564) (lf 4362477615) (lf 4362477615)) (node (lf 981901281160872082) (lf 134702523580428) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16510599358) (lf 6272568601973985820684) (lf 16510599358) (lf 16510599358))) (node (node (lf 88521223397517) (lf 1116998269764829248) (lf 111063023288394) (lf 88521223397517)) (node (lf 11732417495893935505438) (lf 1026937269984591926) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832803997) (lf 134702523875376) (lf 14832803997) (lf 14832803997)) (node (lf 3506477) (lf 936825695286984716) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1105927) (lf 3457381) (lf 7453376400973216923670) (lf 1105927)) (node (lf 303139) (lf 1035951068926492768) (lf 303139) (lf 303139)) (node (lf 127007486189767) (lf 8486511185782886891584) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563297027211302) (lf 972859992011096072) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3288473613) (lf 85770967367708) (lf 7674593222366639472676) (lf 3288473613)) (node (lf 24741897609229) (lf 8486457122796149047324) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 1035953265466703958) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 882806691161735176) (lf 2023669) (lf 2023669))) (node (node (lf 14563942549) (lf 123151745204235) (lf 8191246172719034187814) (lf 14563942549)) (node (lf 3959873587) (lf 1026915279752052780) (lf 3959873587) (lf 3959873587)) (node (lf 9002984002601856041108) (lf 1103492969312894996) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260681) (lf 6272613637970259607564) (lf 3260681) (lf 3260681))) (node (node (lf 8117414155484147122316) (lf 1035937872303685643) (lf 118760007335998) (lf 8117414155484147122316)) (node (lf 106115691421881) (lf 1035951066443415606) (lf 106115691421881) (lf 106115691421881)) (node (lf 14967070879) (lf 16443179112) (lf 14967070879) (lf 14967070879)) (node (lf 3440955) (lf 828750302298767380) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1138699) (lf 3482023) (lf 720660609754202138) (lf 1138699)) (node (lf 125355869642884) (lf 126450951569419) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729796874249) (lf 981894675970048072) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121032807) (lf 7010483398720960593928) (lf 8121032807) (lf 8121032807))) (node (node (lf 14027202705) (lf 1116978478555529244) (lf 8781442902787499622436) (lf 14027202705)) (node (lf 97318390243469) (lf 1026906484061798428) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 1026943867457142880) (lf 14966972615) (lf 14966972615)) (node (lf 8121147479) (lf 8191237149027105013768) (lf 8121147479) (lf 8121147479))) (node (node (lf 32437539397651) (lf 954865384644313146) (lf 909820590197129258) (lf 32437539397651)) (node (lf 1531963) (lf 9150620983040286703660) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 134704671227936) (lf 16711885013) (lf 16711885013)) (node (lf 3277077) (lf 7231871351402665394188) (lf 3277077) (lf 3277077))) (node (node (lf 14966595743) (lf 1008922874092453972) (lf 999907975907491910) (lf 14966595743)) (node (lf 4765294659) (lf 8265042167208377647162) (lf 4765294659) (lf 4765294659)) (node (lf 123709890896033) (lf 1103496271471706186) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162439) (lf 8781397857995132813332) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 999880488116797460) (lf 1335431)) (node (lf 123708011454623) (lf 123154631229526) (lf 123708011454623) (lf 123708011454623)) (node (lf 5704851525) (lf 9150611983537613340730) (lf 5704851525) (lf 5704851525)) (node (lf 1876069) (lf 7453115184498247565320) (lf 1876069) (lf 1876069))) (node (node (lf 774704907278172292) (lf 3473789) (lf 6125057710773940551712) (lf 774704907278172292)) (node (lf 7046832165) (lf 864776894657511452) (lf 7046832165) (lf 7046832165)) (node (lf 1663051) (lf 1008922871206690900) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 828753600028393480) (lf 1957999) (lf 1957999))) (node (node (lf 5704425491) (lf 1026915282369413164) (lf 7305676356389798494246) (lf 5704425491)) (node (lf 11879702695) (lf 8412553061706957799468) (lf 11879702695) (lf 11879702695)) (node (lf 5704933443) (lf 1103490769484300296) (lf 5704933443) (lf 5704933443)) (node (lf 1007725) (lf 6272559594774731063308) (lf 1007725) (lf 1007725))) (node (node (lf 8043618171440365453450) (lf 900825487650652224) (lf 891820490707484740) (lf 8043618171440365453450)) (node (lf 12685107373) (lf 1116998268757737526) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 1103490771497566246) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211553) (lf 855760901994168332) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630683653) (lf 3277151) (lf 7010510428015306260502) (lf 4630683653)) (node (lf 3422871587) (lf 1035947770123173978) (lf 3422871587) (lf 3422871587)) (node (lf 8412670170696942895236) (lf 954868681233039424) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273482311) (lf 972858892499451912) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1433739) (lf 85770967105564) (lf 891813892027105312) (lf 1433739)) (node (lf 96218878664867) (lf 8486367050803601473564) (lf 96218878664867) (lf 96218878664867)) (node (lf 5033730061) (lf 1035944469642133588) (lf 5033730061) (lf 5033730061)) (node (lf 1704112) (lf 765686710423339016) (lf 1704112) (lf 1704112))) (node (node (lf 10256632915856606773254) (lf 109960491499574) (lf 999900283486847014) (lf 10256632915856606773254)) (node (lf 106114751783085) (lf 8486403088396713525292) (lf 106114751783085) (lf 106114751783085)) (node (lf 186922681647124) (lf 1103492968776024076) (lf 186922681647124) (lf 186922681647124)) (node (lf 3227907) (lf 6125012663782550487052) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230797) (lf 954873081494143048) (lf 14497022056) (lf 121506572230797)) (node (lf 12953575611) (lf 119852807929910) (lf 12953575611) (lf 12953575611)) (node (lf 53332690034719) (lf 1103496269726875696) (lf 53332690034719) (lf 53332690034719)) (node (lf 3375413) (lf 6051225691885624573972) (lf 3375413) (lf 3375413)))) (node (node (node (lf 581639) (lf 3408231) (lf 936831192845123606) (lf 581639)) (node (lf 6778363941) (lf 1117015860944044043) (lf 6778363941) (lf 6778363941)) (node (lf 1035941177416278150) (lf 1026926275271098432) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 135805726941351) (lf 6125012661583527231496) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288604689) (lf 981870486713761803) (lf 6494019616045590200356) (lf 3288604689)) (node (lf 59926672416781) (lf 1008892084881113116) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989323) (lf 1117019159478976598) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 999900281473581064) (lf 2023651) (lf 2023651))) (node (node (lf 12416458889) (lf 126453166161974) (lf 8781559997477323096102) (lf 12416458889)) (node (lf 20669939748) (lf 8265123224305089069100) (lf 20669939748) (lf 20669939748)) (node (lf 52232641470487) (lf 747680009770287126) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244301) (lf 7305631306099873546252) (lf 3244301) (lf 3244301))) (node (node (lf 2214846487) (lf 1117002666804314119) (lf 891820485338775620) (lf 2214846487)) (node (lf 106115691389089) (lf 125351439925302) (lf 106115691389089) (lf 106115691389089)) (node (lf 193520556818512) (lf 134702925938750) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162431) (lf 7453205263087864905748) (lf 3162431) (lf 3162431)))) (node (node (node (lf 614411) (lf 3506547) (lf 6494001596149522546714) (lf 614411)) (node (lf 6912663591) (lf 1117019159478976523) (lf 6912663591) (lf 6912663591)) (node (lf 114912455614661) (lf 109958277021768) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258185) (lf 7674566185375712411656) (lf 7047258185) (lf 7047258185))) (node (node (lf 1812111379) (lf 94567328563244) (lf 999900283352629284) (lf 1812111379)) (node (lf 792728653582860428) (lf 1116978477548781596) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6510223439) (lf 1117015860944126048) (lf 6510223439) (lf 6510223439)) (node (lf 7986667575) (lf 972886380290555912) (lf 7986667575) (lf 7986667575))) (node (node (lf 85231410240267290920763402) (lf 102260353220619) (lf 7305793455477668479024) (lf 85231410240267290920763402)) (node (lf 11585104751532957909018) (lf 954865381221548086) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16711885001) (lf 1103478676735262756) (lf 16711885001) (lf 16711885001)) (node (lf 3277079) (lf 747674510937079820) (lf 3277079) (lf 3277079))) (node (node (lf 12819095703) (lf 1026937272601968724) (lf 118761215295568) (lf 12819095703)) (node (lf 5033746499) (lf 9150485882748046737466) (lf 5033746499) (lf 5033746499)) (node (lf 1013431976714698912) (lf 134704671621200) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3342663) (lf 936849887495585812) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p40064 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18ea31cc6ef0c71156e378855a8aaf1bc42ab45538de2154a2acc6f10ab101d603080748e2b1bb438a47178dda1c5a90cc0832431066e041819a8333020c0cc419f8106067a22ec06708b9117e033845ea6c31c0c945524b8816492a9afc04724710a3e032828ea6bb0cbc978535b85a209b2920c07b01fe06940bf4fdf8f8a1ed643b87b483a30e8c17e41cf83a21c9c0e74f619ec2069c0d28f2a9ec33d840d48fdea16717c492040998102039c04c4ff1834e06a485981551fe1118603384608fc31df43f05359873e0e5a3c1c8930f054d5e07e813ea6ab18946675353805611029a8c107005d4d3e131921ea69b07cc067534b805a1102911c08524454d26030804700e91dae27686ba81631dac058534781ee13ac067534581ee4d0e27680ce8eef21cc3bb5341879a083a99fc3690e851fe63fb87508963021c25847bd810a0c7406747698692033a3b2c0b10f7a0502003c0b10eca1da444988830ea21fe4037800708a512d604384b4a66b019418f80ce90eb016499a48418dfe4892258c4e909611a9e42088750d4d4cf626a805907fe11b422a533b81d60c1299cc08709ea12c299bc5f90a2d4cd6003806ea667121428b476f8ede02c2998c05902814cbe3b280b0a65b0de43428587181d21ee44d887b0da94cae201854f08754ca61a383eea64f176c28b532580b200e423a806ea647177428347e390e61f8a990c77d0f0d4b4600780b125a21cf23d6c8410f594b5604292d4a63f091418047ff8fca1ffa98ec04d05e6091413647678ece02c298dc37925a702c4969817ea6330c8c35b5317a60a0f5298ad2f3041d4c4e1a38300a6230164069809100de1d543af42bb86f20aea987c5230b7a162a964c06525914c3603e82baa6170ce41ea47d591361f52984c34704d9116603384eb080611623b1c7ad10821d8a983c0e905ee0d32973c08101d20bdc973530591121faa143c31f050d1c2e38593038e42221c44d8898a6031f143d4c8770f511d2e3a58824a5930c7c96452ada4da1782419c89b10651f4e95687d29113222c44452ff8a1e180a40fc89b103d4bf61a98360a5f719bc60e474f879e1d3c3e952f986a60d7a97bc66f243d4bd628e9224a5e313bc06747ab86a64bc215ec2bd01624b443d552f38f421d564418754a5e30d7c127837ea5df22943e952ed810e12c2975c35f25d34acc385409b8102026a3aec8950eb9489636a8721244a21e2973c04d012d4b9644a87aaa5c72a5c1338af4a5c31da405852df91061fe296ec08725b713a406747438e8602c23bec8830ef91ef63be88830ed11d0e3a1876a8edb02c43b6833d0e8b1d143de477991261de23c4c065050d1dfe43987888e871d0c3bf813ea5b3020404c52d783ca04fa3c2c8950f094b5612282ce8fef224c3fb52d38f0a4b4644a8766a59f1e74108419d81060672966c0b706994b2e3bc88930ea11dce44a877284ef021413b5249810e4922433c89b10cd09de19382ca84df09bc00b82768343020c08681a0a593090c14352c780ce100c22e52c580324b0e016826ca46301249184897912e1c82960c08303414a7e27b85fa8fa31aa439a474d8e9a1f42127d29f0fa50936126824f0dd54afe38092bd8dda0dcc38a52bb8e021c4e2bb86ed06e61c5a2b9c6ed0ae61c4a3a5c74b111d4ae64249298a56f1bd433a8708a56b04640b452b3910e1f0644d87c0a5634a6c2ef474991121d243f583cea55f1bec22685668fcf0924017474f8e9e1f9a956c74f0fce0f42955c3d106da4aa63f387cb914a1f2a953c57f25154a962ef92a3903e226c42352a184160f423e1c7c307a21d243f5529f914a1efa94ec361249b1c8492687c2a53713f435b52998a06177a94bc35104fe0daa43ec87d0da94a563c9882191162082418c831114a1e3a949c7010e694a4640e928f914a20c2946c0f306994a2e3768712a5131b5441a888b10f94a1e2b39285903a20a64528828a5070e541cb835905914a0693d86eaa4ff222c3e1527d86960d0c067527b805200ac30e527984a60ca41645277874a1ca293ac327058d49ce36f86d90ade1c4a938c70924df177c936c88911162122935c51b0a7949a600a802b0875499e1ca839924cb021412283270591498e1df8394a4c3021c278840b0969497e785846b1dfd49761cf8398a4b702dc05d85d88fbf13dc10085d88f770c3419e83b70f76224c3ef525987461ca292bc06708b149563fd925390e61dfa928c0c1018e00ba927c72110aa4936445889c8493091c12486eaa497019c2788458a49313cc25a52478d6e1afc191924589f6033a921c10b0a6d4906276923f83ee176291ec0b5018608d291dc6ed0e021c5a91cc06101de01d291bc5f70e5148d62f48728895b021c20284aca46713ac033847f0806116a918c06101e2123403a44ad89d212b2917c4eb090e1162916c721079e226444d87e8a4571c6c253869524531624913c721106248964528896a4470ca416552218e361a54253868ca43f1c2c315888710a7226c429521d85ca486e39087b510ee227a288c71b094e163a284c5090a22033a90cc1150335485e37286e10cd2198c1968286a42b1a0438752138df21c32908c52f0a6200ba907c70d0d8e0d7a906c71d06ae0eb41be428f84960c94147520b8e3616f42918588a413140c902520784fe0a9a902c44d08f1) (ReplayFast.packedGroup 6 0x2954a1b943d0e661ab43578737285222cc03b8515019e07ec2d2942f148108661148219019d50f63808a7f12ba501c52a94372852507ca20943f287a203aa20c5710bf550fe03f807909fa1332a1ec889242550ee0988554a873501c52a94290faa1fa41d5872d0e521ae41d28333079e26c2a1bc07b00fe16ec2e68a41144e148c2c85435824606c2a19c86510fd50c61c28990a85f01ec03f858f0a46289aa14c07b00fe16b42d98a4127fa280aa12c3ab07a1501ea03941f8d2a29daa07d2ef0f1d501e53b8719280e01ec03f807d281e507c3908899112e1e6441c885d0d1a1a3c34f86cf0e6a163ca128a41136216c4a14540f94ee1c64a03807b00fe01f439088970f321f7442e868d0d1e505c34f86d114ca1cd41c186ef284a2644394940f136150b60ae81d2a8571c84360870ca85350344765427912e0d4c9778382a84b01ec03e83ab07020efc4c85423902220daa10c3470d75507e3ee8720a83b0d4c1c1541b8652506612282c8a82f01fc03e9400a82b4c0c3865413840e0fbaa08c72f0729503603d80792815501e513870114fe257436b807b00fe01e403e94071362484c44387910faa20cc906920b13222904a0787290b625032a07c07b00f20e84a06c8ed2817082c0d75407944e1c0453f86f30dae1b8c03d94071482502698794051069501e4ae8a27280e26441ce92630e52063c2d788ed1406146c3868887103e048c29f540780f601f41ab83830fae5016444870ca80713b428a80cea7ff01fc03e869f27fd5006304868ea7ff1a3453b53fd8a3a163a9fdc08101ce033a9fcc01504d94fde201848124ad4e9610793a501214fd602792d8a77b03d49de534383ee03d49a153f3835602429f8c6ef04e54fbe2da81d8a7db00e423484551f6b1fe40374fa79f6a19347d353eb83f204340cc53e98b3a48629f3c57b0c014f9604893a504214f8e0f58369027d4f860cc819d022a168a9efc04f01351976325887a8cb300ac084810b08c2196432e86eaa7bb0be4394440f8b6e1ca2206c40f081a1baa98dc07d06264c6a9edc1c925b14f66204843aa7af0f9c39453d589d6116a9e9c871106a16229e8c6ad0e654f3e19080f307c20d329e6cfdf05c94f2e26c884ca7930f8c39453c78096026a967c779259d4f16191834ca69b018c9a653c3862a4b829e0c0cd0a2d4efe07992370a2d4ef62f88234a777004496c53b984060f229dbc04b25b14ebe074804d275d4ed61d38302a7670ef406753b18642080c9a253af85ee026a922c20324894eb63d18740a7570fdc22953a9820a05129d3c05508754d760ff806326b94e963ae879ea74713dc2305245865e49129d0c4f708bd4e7e3ba875ea73b100c27b9256a7370d4c1be532b80a64caa9ccc43d005a09ca9cbc4eb24ad4e561af87c10fd20f3a9c9d2530e814e4627585168397072c394538f85f61ca29c6c0eb039a4b629c5c40324ad4e26201843aa70f00b421e53858dda1ca29c1c84d259d4dce9b983c8a7031ddc3a0537f880611829bec01f04d90dee1bd9224a6f7013496c5379849209d29bbc4f90806116a9bac7470f7d4dce1978732a6e313ac230536f80864b629b6c7f10e414dae28786bea6d3013407382fb038e025a9b3d24f0c5d4d96073809aa6af159c417c82f0f354d1e02680eb25b14cc6075809aa65f100c21f53238e421fc41e85311838e072439444098812101c37548a583d2213204cc04d0131228e0d192d891431f2c3df489f9132212c2ef489d81ea145a44dc8131131225628e8893883e14f215dc07d0575222e26c9322910701e4988488183be4d5a43ec067268d21de0ef93308f571c743d5487380a209b2037c05900dd1a4638c86908d1b1c64346468f8e321a3a345c7190d151a2638c86888b231c6c2c8458d8e3616322c4c71b0b1105fe03d817e830301ec0c0418380f6060a22ac05f08a9024603c809088a7017c229414180b6050209fc05b027d12a603f84a886fb1c741be458f8e36163a2c5c71b0b150e0e38e838287031c741c0437f8e3a0dfa438c88b10f920b6445882c9007222c40147cf91161f3a42ac88b10a921ae44d8880901b226c40647b191361ec23c8c89b0f211cfe441873e8eeb220c3ba484d91264cba39dc8930e75202644988708fe7224c40447f18fe61fc23eec7f30fb91f263f987c88f731fcc3dc47998fe61e620f7c84d03dd212e426884a9073213441c482f909a20ba412c84d1049204e4268812900f21344034797909a1e5a432c87710d5218643b8860902321dc408480590ee201242bc87710ad1d1e452874690bb22944324843914a21723f2c7e51085206e3f2881a907f21cc41f47a390e61e8a39ec8950e791c86451872091332284390488191321c8243fc89f0e4121e644e87208dab220436a479b90fe1b523a3c8790da907be3cd81ee801f1d1c00747418e82003a39fc73f001d1cf639e800e8e771cec0075363864e0efc16752d78206016c96b524183ba4902143c065050d4c3e38d930ea4f3021493c5275810a49d2917c067245d027e040809e8c6f1bbc31b44af810e12ba259c08709650a2e032828a85130194144428d80ca0a32167c085059d0b1e04282c68593021416442cb810a0b2a166c08505991556378855488b7019c22d414580c6051204bc081012d0276040809c8c6b1bbc31a463b8dde)) (q (ReplayFast.packedGroup 6 0x20404194e2a93704640eb50dfa1be484c443886b132f1c644cb50df8d2e265a7abc5ad1ead433e93f92f8a0f73f440d38f1a9ed3532ca7094e5004a0b44009826d04ba02fc012878905a202148678f6921be0a648754f698106021483d80bf004a1e241ee949b1ed153b674d82a1224553ae33b867d14cd3d1e7998f3f06d23d1a7ddc08101063eec7e354e586e6539481154e98d3a5052a73d24d25f13da68718f691185539615a825d12c61be438690a1910e1f0497c4fd58c1218aa7e1c2b51e3d3d5e04380830b9a169a78fc0851f863c7c0d381a91fa93c7e7e18081010a3c7c0d28f569ed302040428f69034e4282a71c5b504560752a70c0810106088c0e7811925fa1f2438e94dea1c7438c81b8369219d537e34e8720a9ab129c2c454cf8a3a14fa989c53f0a3a2542873c087010616bca6b5023a99626744b4902321ce23ec0bc8a4f262616bc509835702460d843e3882528ba28c2989c99d2996408c87388fb02f2293c4b48357010e020c2d48a310a5a284c091836122e71f1c412945ca1cf25a405f802521ce1e24a6a9173262624b28b9c5b1149e021c0408085004a020c1688873039e0f7c5439049856a129c8249172a1cf533c49694d50b62293c0438085150e097415a84a721cd4126824836922411a3e253868ea9bb14fca6dc36129b31f2441354d78a5a16a2a6ac3a50102020ca69c22303a9533e1d29078a047408ca67825d0f55408ea678969017e009404194d30f12097481154d385a25346009802504d9533e49694c7a626531a83cc081010a0c0a811d07906d2408a7ddd4c906d23eec81081ab1e65533612a8302a99702f40118144a12705e484954c98102020c8338fc103563cfaa63c3a30102004c042802524b253169f88302a98721943ec506990fe215c3144fc3810202140418f4120d206ac7e154c1860652ee009802504e550cea19868aa96f52dc38453138e4e02040429312a94f1c744354fd98e3a529a7e3c08101063c967928fc69eb71be4a5d4f259e4a3f640d48f5aa97f1f543e64fc79f8e41b2a5ec081010641ac7a281ab1f8952ee1b694b98e1a52de3a68890a96b1a5c4b154b38046004c3788136a963020404185b5044a07523a5c74b0a7d3d3e0d581a51e9d248e4918878a95f50e429e4fc79f8e06ac7a34f25834a069c79252cba64a4b2c09f54ad863e5282a55c6c30d9e159aa54c7c110d60b841b254a78d2e0ad444b92ef06f9529612882530dd5528e3758253073152861218288a93f4cc41d392d8a93b017411c873aa93703cc1f4834ca93301fc26f884ca92f0a8c8a0549581ae037c7074f9b896e13147cd549381d20bbc04d549183f60e3c0cc548f81e652360fa80cea91703cca44c1f7019d521e27c845ea90b0c741645483863a0bb412282c6a9031824317547fa8e2033c0418398a8fb109c20f89ce9e4f12ec25b8f26a8f74c0c9094fb59f6a114a3b1c2d501221d8c986547983ca040c0bf547786420f22a3ac321069951ce42588988d4b1a143525471810a0c9c067546f8b62075aa36c11325811d9602d8764a64307940bf9321028151ae02a802ea8d313943218454a8cf07e40868144a8cb07ec1c78327079149d61c79274a8c749fc3f55461a41612dc2ef545f8c0e18aaa2ec51b0a7d516e2be85b50bf951662d98728a8af041c0cc54558dca18d2a29c52d0aa5514642a8868a89f0d8c368862ea89b1bb4221c3a70e5110e621c80190885512e202843aa8934a2ca23c6df0c6d5116413944386a250f63e4835ea873209444c54378b5e14b42aa54178d26505aa18c81f10a618a4367853ca85f14b42ac5429831e075aa0fc4330ab5501e07985fb03ee491a9ffc87f10ca1a3a53fc6e50c6e18d402a8407087529de42e87ae94cb1f5c93f92fc94ab16ec2d24a41932214fa513c5b113ad280e42385de93af063c2d24991904a223c3864923904214fa459c8870e191a4630b8615005d168629685a2845329dca038a55116629042d685cd045220ec3ee807b00fa168434885a50e661ce436b83ab0e520e04a1848ed8dc2168a3b4c3410ed122ce114871b283e489a348c229106e219441d87dd00f601fc03e869f27fe1a4434b86930da2248c53283830dde26443cac39f0e511686114883710ca20ec3ee807b00fa1b6c37087290e6e1ccc1d593ff070229dc34b8991073e248a114c07b0452146453b85a10a2229022d0d40714aa50dc11486e10e661ab4a1488b300ee01fc03c807d0a66168425785a68b4314d437087330d5a1abc39b85a103f626c406781990a2a0e3c2ff93fb1f0508a6a038a55286e50a4459807700f601fc1148a030f2a23b49fe8a410b4a275c0c489b10e71275e1d5879511da501c52a9437285222cc03b807b00fa16940c78189132226c439986d728720e024d8c6af0d5a033c10c880f8a2a17fa3cac2291406501c52a807f00f21e5427e850f13ae107c265880f104249ac513495d8d5e033a3cad40714aa50a4a1b807b00f217fc1038795035e26c43c9873711121c044ae921314fd1e5603d80790dde29940d78a770f2a1a4c432941693630eaca038a55285250dca178a410b4a01ec03c807d0e5206bc1c2878f13224bbc1c04229a80e2954a1b94290de250f439b83ab0e5208a42ff85fb040e0f6c2b789b1144e29fc37b870d287f4c141e84229a80e) (q (ReplayFast.packedGroup 6 0x1f143d486ff115a019c032806100ae004400f87cb1052159c2b484d7027a0fdcacb89d527da19a4aad860504e6344c3a3559784fe0dac1d883cd109a481c15287512649095e4de851b0dfe0d4445680570042004420b843f0a7a556c40e8827103e565c3e588290f92211c13f85670ad20d7c1b085e106d6135c227813d027600f412b80e107624b42abdc3a12af5565e2bf89d4ab2b146c957559387460d1c1f9557daafa26f2ac8c46d08e6467a9cac3512729563e381955aab1b0fdc9f6558b80ce01940308ea52b13435414e912aab0f0a441498eccab0b53c41af4f1580ce018478a864d1dfd560e500827f128156064aa827f14a51f3e3e79534aaff289413f8946aafb048c4674ed185223b42abdc5b1031e074aab5d49d2ad62132abcc36124fe2122abbc06700ca11bc14d9152aaeb0a6474455739cde0a64739557185360a8c855556f877e55b61ce83eeaacb176439b55618b621ca27fdcffb1c660a6c7f45285a50a14f286bd0d705363a42458d1630526444a422c297052643b23e7c7010e2a15dc2bf870100ce01941b9815d02c62114ab0806500c21f3c4ea8a53140228944ad851b0dfe177c4238849103e20b429e856708ce11a475747cf80ce019403195651382286c4588947134e19e437e8351217241148ac8ff50bbe083410480fd089621243b287cf2ad70ec41b55565aad2272c4de95650bbd55a603380650cf2559e2269158aacb146c42388490f82207c416853d255e105c49d835106be557612a82630c76273a422d5632aba09fc49d8955128e21144a0556380ce0194ab0c6a90cd5557e1498f0eaabb294c500895b135e0d442ef88471092213c3e0882d0fe20d7c14883cf144a146c37f83690ad1556e03380652ab3184c334482f8df620bc95748458a364abc2ef88291089531606380b50a2d4aae39294c490eb1d5c3fd846d10ea114a85ec1e503ce4aaa3d6c39f0729116e27c845a8f1742f414b90b88ec7101425a42bb8b3a4b02005c24d0f1100161bc82d5000a05fc001800b0ec500163c5877f0f5a1d8415d80050121555e03e807b1d7a0e3c734476386121d8aaaac4130dd5554e2cf9260aaa3014c21e84410a9e126a088c1110289553e0728074aa9b06eca2b554b8dd6552627a8413095d551e43f954590ca1a22aa1d2212a83219441b553f90ba1efaa9ec88710a618a2a9dc58b2a7320c40d75537811e544aa9ac701251554ce1ce8728aa631aa4a97c7050e6554b637a8708aa571a74264537189324dc424e55298a5e10f2a27c823104e215c3e4944eaa4f1094a92c6090c51537636286c729b9548e2da85feaa4307d4a38551f8d9e14ec31753c7a78e074aa8ec6130c69546e33886070d3218a4264951990262162a25c6370c6a0154a25551790fe20442685515885e10d4017551383664a542a05353802a4d4aa88c69b04be0ce4175550f8ae250daa86c04f013d437e74f913508d244da499c27f22812416a63811c91ff21e493f835e823b047447f899d1266437c482550b8d521adaa5ad13b22e312dc89a4f698dfa182c91247d18756048638287d0823b047447f892d024245c454382b50d3a0d5c38e94b51ed21ae4199921c9ed30ad438e8f690d3e1ad490d82e9011e23ec1d283eb07561cc41be94e90fb2293c4329220a96b047412e892ca2e33da408e88ff125a1a7438e8085296a2a1c35f82b50666486c8b882e5052a446aa84c3ab1fb154063039224a9d3021c04185b10b4d537e188884ca9a71c0c38a54bd87fe4b42a5ac0bf1e6700943c448ff9ed2229e380871482431c747b48087010623fca5a812112b2229c4a890e7128a2264412894b1e6651742dd85a70b62048c4614f338e3a52d444c88250102020c28d9393040e14fc08c81cf11860694a5e48a78102020c45388c3074a534c7995393a8e61782799c959129616f44a2851d2456258a453c17912b223fca5a871d12960b66913930e824304744b48f690242538446181792a1223fa090cf69010e020c4a885ad0b521b842be8716823b3da4a65950105b2537ca7488c312b2542c08e8f5712a104764a294b5114e1c740408077010a020c0bc8721112e1e6494793fd011e12947a08f33036206bc1598121023a4e4c440550ba1ce25440bc95098102020c0478f44aa0f16ec34f8738a9bf5384a6f8958a627109c811c79b1f03209429e42d9aa02408c16c42e18d2e23d216ccf6926261be438e8081010a1c3444387c110d64be417082d91f01537e1ab871d0102020c11181cf02320d843e494dea6271c740408083296a230c1d29507128a2264412822303aa073c2d881192625541e1d280810106534e2db94d2a047540438e902329d252d44a2889721ce4a3c4a88179261e252aa74d4e92a0154162ec8738a9d31be438e94e8a04754047b49023104a14e40d1871d0102008c0098123026e14fc362870d1e4652a44435503811e0ba2a77c69f07561cd2811c71d111e226490994b49f8b3f5c7e281a71e453da61b990231ed253bca63950191fe24a437c871d282953fe09194fd86c253ee3e488910e1924a634a8928a9f302040098085004a09cc1814fbb9e3e3f1c1bc8fbaa9ef02040428300a9eb15b42a954f38c5653c642b87c4a9df3da4a638904a9cb0d441b04f6986e6408c7b490df1265538e04080830b6e04c40eb54e1874a) (ReplayFast.packedGroup 6 0x4421d854f018e02d40318e292b2e390c2b18e3d0a2e15bc3408a2c9fff018c03081e303da39127ebc0c5016a4f249ee834c9437019c7eb8a1b2016019c03095bf1c713fe60db92d89437286c7f9c15d1c7d3f5e71f8f1588c656b491a4e75818600749608e358742066a50dc4630042004450d843a9a271f241b24a1b9436118c71f854f1a263f5c2fc94c49a27018c0308d12943701847f98a1b1db611bc8de4a1b8cd63fcc78a80611c7e16ec2368e3502ae39d42ee85ff00c2018c50d8e4c8b8f1e043f285c69fe7019c8d5806100ce573c76c4f1588c638fc740c0210022152c21d4e3f9d02118c010801d00223b5c2da85b3087604dc71f4edf8dee1c3276bd2351dad38fe03380611c7e403423490069daf019c71695c29d0319ac2dd8f151dbe46ec8878ff31dae17ec0aa8e809fe73fcc033900e9fe701942369161052e463a76fc66b1e2a3ffcae092351dbe407414b8ff89dbf16ec0328edf1fe5572e38492b306c157067ff8f1500ca45e689e829722f13ffe0308edd1ffe48d623194c49fff19ac7ff901d8b763b7a78ac0611e2a38fc78a923508de407291ac0672019443e0338fff201a11b480c4fff80c238fa78ac66b0b76007c7ff8f15237617ecae58155221e3a0476b510faba6019cae08293221d3c560338f152b5616ec23180c7016a05542fe85169e2b019c03086b51dfe0194033866700c6018472b8eab1e2a158c5124fff80c23ffc91a8d190e5148d603395aaa377019c91a91ad08da46ea7ffcfff0cd538b6ae98e2cabab476c23a91f4aba337bc8d2c46908de479a7ffc5bb08c6019c0aa85fd298a570cae98e8180c601847408f0b1cae177450dc56314353b5e03380611dfd38b6033806124be3c4a335ce2d0cd63b5c8d295d12bae118c23684691ffe5754237872900ca007cae5911523cb0a4c8b34fff9ffe47942f491e0abaf3b5c8d295d108de01948b38297232918c6a788630abab56446f355d388de11b48ff55d19dae4694033806522aa0a6c8fa55cb85ea21caae2c333052e562a8d2ced70cd638b40338061234a3bfc91a806108c63c2c2328ef51ffe0554301523580c23b728d2c66b1dae469403180610be205bc3358e2d1dae48d48d2554d873e066291ac0610bd23484ae48e231e2617a4ae585f100c23a040328eab1a42019c77f80c30c8e48d492c839f074e553473581a711d64d841ba523580c2348406280b52ba248d41a695c4aba3019403082991d55572e0308d210e51572605a8011293e1ca2ae2c0611d9948d6030923507c63b32ad1d2e929c9564601080110de21bbc21f51a580c23c427ffc0210022154421d4edf82aa17f276bc66b1c5a01848d28ed70bda057476f4ed79c5a19ac8d295911ffe05742b8846500c23b5c23195c49fff38b48d280611ffd51f6a3e842113f556468d295c91c5946963358e2d234a11a4239841700ce56442f695caab23019c0ae95a2a34b19ac716846300ce46942f6815d0ae25714ac855cf80ce11b423b91b0ab2356448d155cda9f64bf2ae5c15d235d469623185712b8a05748d255c58042004421d55af9dc2119c76b466bab5e19acaddd5bb089a286aad7d5cb1c5a56bcae2806702ba569aae5ce2d2b5e5726033806102ba3b62ad7c06700c23bfcae28463018e02d403391db08e656baae2d5c51c59571e3e094e4ab8b118c06380b50a2e0084008843b0a9e019cae1c061201e3bfaae0c06700ca4552807d1f108ee47d2716c06700c238b471c900f201656fe23b9010a01f19ac7168067201e404480685ed04ae2974adec6752b77558c5294e2d88c6031c05a8e2d08da11bc80e901b203e17b428b55ad80420044720c571087509062cf8762847f090411f87469c5b018471a8e411c5a058c71f4e4180c23904031820702d256ec2f695acab77018423194c52b5b565c71e466b88c6031c05a80610bb6140c33595ad0a2e38f2ad6c5db2b5956e62338ef2ab6f1824349862aab6b184c31b4ed19da23abaad6c463018e02d433585172b5956ce403888eab6323dc10589b6ab5b140c0308f0b00c2140c7ffc15d1db519ae3358fff0a06118c06380b500ce56b40ae95af8a2e47c2ad6c46f0cd63ffc2818463018e02d40ae851723fd19ae2818463018e02d4335846f0a2e406aad4c7c106c919ae03380651fde0a6c80846678cd61b7c33355a583be419a7ffc50308c6031c05a95a50a2e3ffaad2d5a502ae140c23180c7016a56a2ad5d1ad08de46faad2c06300c256940b755a98a2e46eaad2c46304ae16042a795a4ab4f569c23a84692361569e8cf846f234d569603384630a065314ad1d1ab08d2468a9ddc06700ca44dc14d91b0a0e3049c29c85809ebf02d49dd4f4b9e9641c40d48f5e9e9706ac0d28f4aab431bbc39455638e0a558aacfc0c7004212baacec13702cd566e4438e5d8f820d7a715c26325f1383e7068e2d1c12069c7154e0d9c1a383c0d48e5c9c1b06ac0d28e0ca73f4e7c09352858a364a14957559980ce018476c846b1dc1565e03380611c8611ac71c5569a546150a3e7c06700c6018472d846b1ca5095e3e782570e02140c50d95632abb294cac09568a7db0d4412e869711fd095e12b88a69a27081c0b34257a57e54d43e787110afe15dc4cf89cb137a24ec4e083510a36095caae835f0f8e2094425853d0bc21efc070835106be)))) (q (q (ReplayFast.packedGroup 6 0x502223c2791c46416c11e84471c7d3b5e0d58e3981aa4e92451c06500c238e4751444788c6031c05a88a308c6031c05a84470afa145a223c061088e4f241ba44479a4e119c68e427984f2388c78a84469163031c05a802100224612223c447047a11bc2348e2320b6058c86348a38be6145a223c279047a11bc234866b1c46118c06380b50a2e036c07e80210022176c2f68571088e10ec0ef80fd11621df43d0821103563e8a223c5db03be036c05a80111146111c458c47923d1228eac89008888f1df43d088a3042109e611e846f08da19ac711905b02c601948a990cd04f2458c458829708c611a42368ed708de464417b900684f311b423788b11f6e11bc236806522c606ac03c80db006a015c008801f04f21dec3ae935b012109e60ef80db006a03f4440887704f609e4223844925a122c6237846d00ca22c2866c46d08de43328a9ce2308c63a0411e846908da11bc8f14ed7ab223792716c5370dd5388e11e8e2d0cd60464031806102d219ac76b85f10bb608f471180fd22a608f42379200a2a707b427185c78ac6171c23c4e6b87a20eac39b4e238cd60464031806102d208f4716823d0cd6118c06380b50a2e03f406180b500c2007400885db0be23c440f684e30ac611e43c082250fca235c2e28583033639ac0d492d91c45416e8a9806120b6566476d5009818e02d40088517293e402439451859c82145a8a9c23d08de11b423180c7016a019cad591bd266e4c3282dd30d08c6031c05a933700c219ac08c8fad80c605b223cc1ed0ac6050211ed05b047a019c7d6847908c6031c05a91b108ee4cdc8d5505b8cd6018c7d68061023205b27d6c479047a19ac0338fad20b6461c82d823d00ce019414b9154a0b7058c23c4fad9f5a416a886d10d08e611d48f9510da3b211dc8ef505b80ce046423180c7016a00840088163201e575428b93bf087610f42fb85550dca18dc17a901c9f5b118c03395911be63d7e23a8de088f308f423c8f5e9f5302d4008809a9ebf019403390b10536432a23cc4790a0608f423b84731ebe19ac06d803508c6019c01080111f5203f40ef82110f421dd409385390876477a7d4c06700c6416a23cc479047a019cabb91f29ebf11e411e866b00ce01940d181ab1ebe454c7d48fad25ce0a4c8864fad80ce01948a9829723093d7e33581a3047a11dc0d580671ebe3eb2986c66b02324b96031806102cd46ee06180b5003a00440de954d012d11e623c81df00c6019c0f190590cd6018408c92350bda05a223cc463018e02d423c8516a33f1df407e888104f21cfa23dd4d924d511e611e866b08f611e40338065233e367c7cc9154a33f018408c8063052614040b48f998be65722280c0670022007c9f88d8688f319ac27e811900c601847cc93ef0a0205a42b8857d11a6235c47b86f70d021c244468805083e11e27ccc23d0cd6036c01a879f0eba019c39287271f324fcc16893bb200e4074ae2958b21df0a4c877501d80224df2803c0c5016a4f241a64f9980ce01947bc829b1f5911ee2ed823d0cd6036c06280c3016a019c00e82110426068c0d583cb08f63d2c0cc8501073e0e147cc83cd069a3e22280c0c303460074033866b08f63d2c0cd85ad0356019c69e872888f7068c7af423d80ce018433580631a3e3b6472980fd08f63bfc80e8e7b03be05043be87a1047a140477e85f3233e0354803519f8be6176c030806700c6394c0ef8d1f042206ac803d5c91c3914062ed806100ce018c72981df01fa05043be87a1016a00440709006847b018403380631ca619ac76c847b203a39ec0ef80fd02821df43d08463298a3bf407085030422068c0d58e1d00c2019c05a8011012e0b4411e919f1d7108f6070806100ce018c72981df01fa05043be87a10ef64b940328ea50186007403e8311047a1d94986850106ee08440cc81a51cc9467e05a8011012e019403380611d4a45841778e8d231f0a447635161816a00441798096a21f01f411e873ca03b019c03081631dfd11ee030806708f63bfa806c03b0352049a804c021002216cc21d447b88f640242b884630042004421d8e3ea01311ec03080671a3e19ac08c8463018e008400890090be615c421d95c91dde38742578efb897e3bea804d00900c2018c0b4500980c2019c2fc8efea00f08440d181ab25b2387223dc463018e02d428b847a8acb1b942ac447b80c2019c76c8eff02c639ec231802100223bf480385dd08f61c442bb8e3f087e556caae447b80c2019c77e8ed900c6394c77f81631cf6401c2ee856514ba11ec20b8e3ea00f019c0308eff0cd6046423180c701863c0412b85030bb2160452e852d0b5e1bdc2ac841708f756f438495b308f5400603380611cf239fc2328e7a9c7f019c0308e3f1dde3bf42388f029c7f3fcc77c84651e1d38e62328ea89c5338842328e1a94373b142328eca8cd7286c335806700c238a4ad78ed89c53286c71f806700c238a40ae8e389ca3018c0308e5108ca39527f9c46b2b7138de231947c9c5319ac50d8e3f1c6e01842338e289c6f01840ae8e429c53057471b4a1b9c5211d450d90011fe6019c80850018cd6019cad34e29943619ac71f8067233e05748004a1b88de11a43358e3f00ce569c0ae90088cd738fc3358463018e02d40108011143610ec2a78e2908da11bc80d85710a2d38a603084630042) (q (ReplayFast.packedGroup 6 0x4f92887c201028943c60f3931a867b19bc19e487581ba21d23c5d5710f1524ce33b8932a1df1084a8d465989f21962733c6e71ccd398e0798e629c6f1a4c71b4e2189fa3882806c0ff2019433602e910e9fe711bc7f95071a34a5752831c6932a4d4186112945aa0bf0c84a47505b82064c8282ac03b27e5222e070888a910700cc441504b8b6653d273bc5af1ced40d63499480a03b03aca4f500f83ee4ef2804c0e727b5220602d8880a00f0e74931411583fa0452494c69d1251265e38e8996a003010caa74fff83fa4fa27ebc04b27193c167828fa301353ede97684af0a5a10142ac49d7a5da12bc016841113ae0b327d1c01700320b2406684ae9f331b3c2c74f3b831e3c562d286e907313c3603d807d28393c1605c80bb059200b42574ef789f60ca40674ec99d923a3c14b90f09d930a441498ec89de713dc9fb4ef18262156275ec7210f3206ba75dc6e307253ade13382e89d0304641b24e7f8ada17ea73ec22b2a4539de0c788aa9ceb090c3c44e718d921c82734c67304be1a6ca2f431f863e0a32004c029002a09ca003c007000200247da4e67872a0e6c1cf92789cc70fa411a4e5984860a2a72bc6e70cd1394610385e29c8b4ea40b84e4181d6027271fc051026d38de21394809c5316cc2aa4e2381ee03cc3004e2188da44326b2cd6524bd387e6b28f129c1731bc0918aca9acb574c80742bb884e330208ac1150575286e072936e9163091413848ab8a5a1692451c6eb0812186c01747cfab120a5c87744438b6a110a3b3c223074a0fb23a2c07b02060794968466b8d3218a219ec6f50c0e54f4384430b86a2489211ec699243d08e61858239047a018c19e846f20c10cf603180611cad0c2e185806300c208e411e8463018e02d419e866b0a2e3952335c2390f9d0cf6031846d08de48d482f430b8472416c11e866b08c60c2c19e84690e8a0bc403195911ac91d1623785ed0bf2018c3a2876703c6418a3b3c06320651d1623785f900c640cc23484630e8a02d40318011293e56b479d474581b61c9401a85f30bb6018c03281ab27ca0b44803901d0e8a0a5c14e90348e8b11a423180632b5a412a19ec30b00c6018411c8d0b05e20cf4705806300c208e418585f90bda39647ff8e450bb619ac01d80d50356396c3a282d127c91d16030823900c60194724901d052a391a185c463047a08e4ad680631ca211a423690548503147429e4279903e211c2f242399c4608e4231802100223904335823d20b6388c13c82392b3e0a0428195ba8503058c07e846300ca018402b802100220c2c03c803b1e2a3c147548e7f09ba0ffc0ef81ab01aa10ec29c85710aee049c7db87710ef21cec1408880888f51cc2f2430b88c622c4231816300c239fc710830b1d963a04ac88fd68617118c0308f0509ba01fc0328ea901fa0c2c50d85631e1a56b47409591018e030c2ec82570b0215142d491bb0e5108e6acf823885e317cc3944239847a388c13c82f10ece111c82d81630cd603f4032806100ae1d1445184dd07fe08e47518e791d8a3b8c18581df01be4cfa11cc0fd00ca018402b803f115639bc7398e77061607ac9f183690e861deca4a873d221e08e4738931d1cd922ae01f80fd00ca018402b81df11563b0c74e93e306d20c5c3bd87430e7a443c06a82391d66385c98e8e889157077c01f80fd08c6031c05a806500c2015c06f88ab1d420f341868fa3264e084a455c0df03be015c185919f25c1228e0308ef108ce3c223a2c23d1c4609e41788767088e416c0b1866b01fa0314032806100ae007c4518e7d1d4e3bc476481df07ee00fc06f830b0e8a1e143ae873d221e08e475d8e8f115649d41638e6706ee0694a3c48ab85a20bcc9f98e1e9147416c11e8e2304f20bc4223866b016a004426e88a3293e1d9c0b180fd08c6031c05a806500c2145c2f6857111563a8c7628ef70616158c73c8a1b83be037c3b248ab8e4e030c00e8011003e38dc4558e75070a168c0cc86e5074e22be1368638915704640308e0d039e107c46948a39c4609e41788463018e02d428b85f30ae21ca403086ef1c6e34723d2c6f10dda16023b3c76708c6031c05a80610a2e15c47cc88af083e34723b3c07900c2386c2338e26867b02d4008949e85e309e411e80610ece0bc403c807b1c5246ec73484651cc50bc63b3823d04f2228c030844714360c2c711905b02c6400406f81df0cd603f402b8745067a3bcc17883f7007e443a178c06100ae3bcc75e83f7007e1cf411c8e9105e240723b3c23d04f2228c030844714360c2c711905b02c6400406f81df0cd603f402b833d1de60fdc01f87670f4a3e8c3a2820f221e1cf40d181ab1d7a08e471491611d211e96030801f00fa22ac75e936307dd1d9e451830b01be0314030801f079a3ba43b3807d2aae0b3c75e476780c23bcc01f83f703be228c07e80570e8a1dcc8878ebd2012107c09347458ef638fc3b3433d847a09e44518061088e286c1858e2320b6058c80080df03be19ac07e80b500221194281833d07960f3477190710422068c0d592d91c510cf618580df03be018402b801f04261e843d28fa30efa1d1403e807b27c60cf475b8e631dc60b4493a507183be03f403080571f4601f403d8eb728ca398a804c061003a068c0d294911cd13ede07e884d0ee241c27d1c7a10f3a1df44268e3f8892) (ReplayFast.packedGroup 6 0x22443e087f106be0f3c12a8a9f86660bf2478d5972b1233fa265c39f02724efcac88ebb078e583ca3e95310e3223c42658ac3157e2a7c30586f506a21c34443887b0a362af2265c39f02724efcac88ebb078e583c47883ab2a62127c26586ef0f2a166c1cc86e30dce4f44ad5d5ab095d132e38c86950e4221fc43587f10f921d3442b88872c222be457e8aaf0c12109caed866b0dfa0d442655611879e0ccc17e8255241d583e04385ad29ea12bc01080cf0ed2145418093fb0bfd23c609c8719073e51f424f88f10dde1e542cd8399069e1b8c37393d1095e101431c825502460d8cb06c7c92c031a5439055fb8d2a5052afcc6952bcf1bd4a0a48f18e32048cae3869511e24c9c5ed55c78246565aae0c66f2a59565ea6e9596ab2302e40668341095e0c0400c92d8aa970bf4180804d25b2525607586bea923095431d43d38f321fc4105839f24ba0e4c0b983ab28160f4c044833306014ea6369854091e31a5438c839f275223c463053a98d2a1c641cf820b0e42048c3f88799035a06cc0b98089072e0c041d593a891e3226443f84271026215c26788f120694ea619983d2a62f1a7c94d48f184aa0224181459984aa0bf211ec4fd0bf504e615693bf073e127c11e86ef2bf254c4aa5947d0f2a16642cd9491075604e49de9317275223c4a9e8ad6a75354f461e48f191e24a8298bd53d196523c638c95e70fd1132e322836a82735244ac8813915fe33fc091958882735644a48838b075654c4161839f093e4c5c4788afb15822ab437a83510e1a3d6c443889102721f04406881f0fe20d841e781190666045cb0084caa62f52441d59591292a0ccc9d48123262e0f3c5ec95c70fd15646a9882ad093e5704ac895faac170f4434f960987561ce2ae0c2ad093e1c6434a95c12639564634a9590a92b1bbc16182c1073e516c25780210056104cb0094950dc61eb42c08375078e1cb4a3f81450d7603d4078816eac0f12bc274960589ea1ada98bc12329ba4c5ab01c12329ba549ab00c0872a2a18d431d841304d600ba265caf1159e107c28184cb0a7a022436983052bff09541af55fda8b612baafdd53d15f95646091931d0d9e5642afcc5ad0f294c5e1059316a8b713a4a2d55f784c6517aafac70d110e214c40f951f0a7951f61df947d0e6e166caf9c6e3200d55c627484aea7bb13f435f423d855a4efc1cf849f2a9654c49ee91872ae2330c65f86070dea19bc131823caae3461c21386992ae22bfc5f3812329ca57ae3e387c9104a1c843658540aae354c4ab8433d867a318aab8d1872bd60cf4ab853ddaa6257cc9ee8cbaabe757cca9e8cb8abe71c64a9e869515ea4eec5ee538d82464e32af8c6990679552e376870123be4e14399838b0b32552a8cfd19f0a8154f634a953ca87350e42a155eba9ba1c3444387c1233e57aa9eecd0519b24f7457b55ef884e49aaaf6c40b09e212baaf5c81f0a7e14f409195e9084e2bdaaf4c7192bcf1a5443553bf8b62063c9df4ebb9d761cdaaf2c3510a464892af1c1730b1957861ba8166abbf1c643048693249e18aaacdc3512b35577619786baabb71c6430486932a8d576694a945caa4f549c38655d78de21e52ac4caff18ce082cac455d58bc249b43845351810e154c2aa840526a15146a289034aba710142bb8552a6fb0eb49be55cf847227824cfc239133d276e11c89daab931bdca0a55918e3221e498e927f10421814ac84a039066280aae2c0f100e9570e9058cdeab831b0ca0a55bf8a3621c298bd3170e1950063499400ab7b1b4c1af55bb842a033aadcc0f503a956ce4128858ab5313d419495a89f33225c98e928f1f3156be25a95ad882656ae202863484a7094c1228636ab530b3c01684b4ab4f0d449ba94e4ab33105c31a410d83f204340cd55978e1a469644387c1103e46929edc3ab27b61c32ac8c6d106c61504ac5c255082e18e2ac4c3ab17ce55de3e194e4aae3048c57d554f8c26553aaaec20b036548d691a853eaab750e42a055578f12199aaa7c7030cc555363df835eaa7b182c98e5527ab52221aa4fc123293d4ea662c8c4b1582146c9d44e1f8e024f426b2cd651c3d4a4628e929127f9546e91a8540a5234a4429e54f5a8e64f42a62c05504e5527e10594e528c60f52a4ac6eb07161cdaa48c7370dc61eb29a7c67d269d4c161ea93050e114f7628d93dca91f49fc41a5481803209caa3ec73728e71b5c394545b89ea1aea520c51b14813916722816ea84f0d14182540586a23da29b6d36d07a54ffea0e824f25f14fde226864ea7e7182c37d8746a7d3091431c53e58246517213cc123041609e4a2e53dd824629029edd30525414efe2d286db0f29290637b8a40a77b32d456c8c3f1986328c95086f7280a1faa9ddc123264d4ea6091853f104e1fc43e492a129ca2e729d2c827271b1f24a72537da87e484a9b7c26b0c714d6e93f8360a67f21c4434533783e2033a993c879264349fca72531d8e324ffa98dc42520694c364438708a4eb0ca435e526382d6123c0b3525f8246497a467c239119d497e2a19235a9b20d924dec239137906b610581aca4030ca435c51e984960c9416751df8e021cda8ecc107026d46ee0f88234a30f1c643499186a34b14fc8cfc6d306c1464638e9426a30f18249ff5185a6061c3a75ec20b1d7945861ba8dd2800b0c34002515381aa))) (q (ReplayFast.packedGroup 6 0x16bc208833ca5ef0464971c577286d0cf609c85af0de254cc09c8e77165e16bc378935b0f2a54c42d7852d0b4a05cca4a833d1a0a2bfc6338cff16f2341c5f3826725c6181c1a8940b0f250cf6a98966d067a2bdc54c92f715f50cf6a4a95310b5e14b42d281732cd604647db855909ea4f4420b87390de64f6c19e566d99ee2db497b8cfaacd759a40d681b1011e2ccab34c7930f3249fc39086cd06c1599ea78945e867b317c599869b06792cbe5979604aba7148c2c454f584ce53d2597c1390a5a16bc59795d32c0d2cbe5979604accb0e84394566396ce587c5e956618c16340ab2ec2672b11596e07486baacaf16dc778560b87320e5419382c8a60b082c98255d7a55a1c32a7ac879281749fc42a83632cb218ba597c1390b5e2cbc37895329a530464a724b2f827216bc6948b2ea6b71e54a7a52e3811e502a75ed41510f21b1c9ad4d29abae53d2597cebd0d2604e473b96570a5a16bc59787191a522a6c133887910aa40d420b84210aa615d45684d29827214b42d78ebd0c121a4cb2b8b2f093e4b8c59a808f04ce34a420b84210aa615d461a52e3827214b42d785a526a23af430486932cae2cbc24f92e316de099c0478d29082e10842a9857519214b8e3498719041621acaed87e92c153af609c8e772cae14b42d785a5165e1c645b9869718c22be40b9935119f2023c75e4b2f827239dcb2b8b2f0d2a1c6443c888924fe1a5438c9415241e1bd4a9892e2965f595c24f81390e3214b42d785a502e61a549a8965d165e576c34f87330de65052597cb2f1132023c3cb88132cb5597634a81390a5a16bc2d281730e32127c43c889910d649fc444879710261fa4b2e95db0d3e5984907921304ce2c32b30c20b035a0f5408c83331f6e13a435e565d8a5a16bc2d28173093e5984b2e8b68acc314b42d785a502e64a840d683ab02323edcb2fc4f50e714d46b2f84af005a008400c857126a1597e2749440acbb023cb2dc4cf0362596620b81190ab1595e09c96558b5e575ab29c5750aa9594602a80510ab1593e93f961ca7d34fa4164564d8dc619a25a2c52316891d263a48708827304e4b02c4b12c0a4bb2b25d20b194959262918ca4ac8f0ce49ca531386a24c4a831c42520c659167c08858ac871474b20c51b199958fe2139290aa4b493ca9253e98c2e4fa2b1ec6992c77109ca575639884a14f2b1bc697113158d60b982ad073158ce28e94aeac630d4443d88b2a8b7516c976562f84ce577ab16c6d70db2198ab15c34f0731104638091df1c3e1ccc2579549082216941c686eaac530ab4a0056278a1e4f9aa6dd4db0a85589628d8746ac43005c143561b832a0f1c2d286e10e6d584e30386fd2b4d4bde34d82670c0e1bd497b559b86a21bf43a35491a9e20d9298cd3190d7d4e969d2945ca8fb1b4c20b949106c54c5e5ed961f16dd2ca61338ad5ab36484a4ebc36506c21b4c36385410c4a1c22457c20707a904e609c849f2a6251f44eb94f5115e2ca45468ad915ae2a8c56a869504ce182cb0e87c510ae219431586890cde1a7c56d8b998e021cca594c13928fa53d4457849f16522d3c5dd94951976099c047961d0f8a1ed44089620965351f424f8695173230ec5948b9104ce023c1a893170f8a0d7a5ccc695093e2e64b0d9612a62f18244088865262e1332b0dc7192bb621e434f927f0e661c045de961f16a1584e34a87192a62127c65c96251979551e34f954697331a5438c95311732576c34f8739075648b419986b897331a5438c8cb917322edab08c6fd0cde1c2aa7ac3d32c2d22be09c89d72a6222bca7a8a9915f62ab4a4a8af7084e099c30383512a33561431754f5893e275ca9894f50d2a54c4b08871915ea589457c54f58d2a584c38c8af515522e6637e941493af16c41d08f3b29ea275a457d47d02722e644574d29899e546431748afa92a048c24f88af084e57aca728b13011e586a457d49503462dc45ef808f29ca22bc3e484af0e4200ac00c809f026e34a25ccc13928fa127cae38b98a62f4c5c3444b998d2a1c6439088990f321f2440996110246589c04781b3099e107cb1494e5173158a610594e517c22ea45ea87010af24a2ab13d4e5161d51f61ce947cac4b182c43f870110ca1cccb11c69f0d11588617593dd0999587e133961d86a20d7a79dc5b107423ceab0dc267084e57ac267836310221b3443f555588225552b0ccd130e41585e45784ae87a700b400c83d2915f033405d88aeac2b023c26756138d2a584638c88992bb6204c34f842725361322b07c0f7069957fe28786b6ab230e840c785a50db61ca2ac4d4430e414f7619993dca92b1a6434e8b70a77f08c42fe53bd8dc21692900c2c9063a4802457c34d28b50f4e2098405115d04e61cf8087277e04e4ac883d3270a166c1cc86e706b24ef470f84af00421da4067949506014ef605b80cb095e006420292d90606132e31a827287a7132c1cf93bf02725644a988ebb28fa0eac1e3960f277a1c64ac48adb188232dc34a83d30e41562638c95ff2b1257e456b55ff8e3257e461e55898e320e7c34a8721245a1f241e98333176a0bf49d4c3512bfd1666105932287a71f243f8839f04160f4c1ea834f066616641af48f190b2216c3e4882527520d8a265c39f277e04e4ac88ebb28fa0eac1e3960f099623c40918aff15822ab49098351110e) (q (ReplayFast.packedGroup 6 0x226498e87c9102605cca42958b06a20d7c12a863b082e578cb1996e2abc75ba45a48ca72dce129c16b84ceab172ed4b53851d17955216b7887210f9232d45ec8ce52c3a58cca16c2552e1550160b1942ca6cb0cec19a80b0a63b5b64b768637069e095447f441b9f46106a907c3bf2d693c564358847031e16c41d084470bbe081c2dd81d51e2a3c142d34fa38b625a6253dc4f3095d22be38694fd112204643f888af03a5296e20f926a9493063c2d883a11d7a50ac08c87f126ca074c00b82072c160f4437483ab0b523e8c1cb44298d5a142c35b441b88525a7420d96bf16ce21e493f967f17a516fe19687888837483c28e96bf2d3a226441c88252c6614fc08f8125263a296c20d84a724162d7220dd6bf2d3a226441c851d082e292443c927f03460ddca028f690a22106c915807b0b7e05fc3c3951d14f65c3aa02c51d2d7929261a796891491296e20b851d2d3a5a6cb5f887924fe226441c81a306ee297c52d8b6f2dee106c915817303d229240bf834f06be5c243c3531dad7e5a7443c927f2d022de2907d69b2d7e5a7444c8839196e330c253964a885310a4b49920f0e3251eca0a86f7177d483eb498bd116ca0d44a1587c92d152ec61229484885759fc5d94429885210ac38d83a11762226443c9633107249fc4448417241e05ccb6c8a49069e5c341af520f8a3a1444386920f2cde59ca5d8c71b2b1529261d096fa93eb182ca9e8747055a58aa4f9c5bb0e6d10ae38d969b2dfa10ac4fa89f2941b1b8c39a49df8e3621e493f961d007a0d4444c8839061618444ef49f5894e1c6c44c8839241651ec5d849f3adfa2d3c5dd89e386a25b723fad27f2d1514a62dd95e288575a6cb7e871b08c6068c30f837713ea27cc5a48cb5094e226443c8813107249fc5da83510df20d841af826504b2277c36785290a564c7439d82d70fea10ac26749df8e3648ac438851103d2183c07f97028a43147425384a3883e140c29e84c91022208a214c1a32d362834a0284292d3a5afc43588990e42211c40988250f92277c6448bd319e629245268b67083e140ca57854324d6111c2ef84c90a3e148409281e309461724b87883c93bf5a7439087c9113220e441281a30a3a0ddc29f9633023e049420f841b175e278c4ef8b43193a48ac28885bf02fe1e1cb87c73f04b25872b86c2550c7110a621496932dca221c90996b7174a226420f88250a7a24f6362941488531c6cac5851d0e360ddcb72963311321c84a3d88870852107c20d882510721f2449e8939175a2c1429f85112456047c2df817f0f0e483cb84c2590e7d5c0638c947aab175c1437c958a93231be44c85405add25c04b6a8ce719fe5014b83d22b0b7654c2b80d6f12dd25c02506d69b2e0e5bf4b70889910265c245de8caf18ea330c5068b5114220d4428184a72a561334211841927031c843e4929d06be096416b8f9901fe4e048065709adfa5b84b84947b17655c2e20b863aae1321ac4438899102651ec5dd8ba1160e129c28192b72a562ee420b951cae0f5bf4b708cb728f62ed2b82c69d0d2a2c4aac5c51d06a21c3444387c1103e21ec1af82810c0a562a4c8c99105015c0e0bf877f0e815c0644c882528f62e9c44a8bcaadff49bc38656fd8d3a1a545a756fbadb2499c31c56f98a3a162ab7bd6d519ce144467f536583a64d940eb56f58a3a1442b79c017005a10eab72c81f10d61c6c36587192dca14f2b78c71b0e323392b77c6ad0bb15b9eb708ca7196a5b9c2538f98addb5b649338636add750ac3e4835f0d9a1b1ca0a56938d2a5a4ab74c6950d3a2db2b73c69519695b9620f8c86adc75a2c5af56e18e361c6465656df8df21bd45dc5405ad7e2f6c67e96d5280a33fab6ec25d11fd5b6e1a886f906d55b6637386172c155b5e19c83ceadab339c28e8cb6ada7146ca5756d186b20e4ab42c701077e5aa494984fb0bb202f4b4256cfa5da5b3627984f517315b2e1ca8397010a0d62b64c083010a0e5ab63c4fb247d5b1636983512d790d661ac835b005d5b0e11081d901ca05a2b5ac397072a021437196b4abe757ccb5456c1877e0fb2b5fc71b0e3233cab5ecbd317922f9cb5dc5bd24555ae638d871918a55ade38d871917a150ae448942aad0b07f4b4256b5877e5ace94183972d630ca439a56af8dee1be45e056ad819a1762b55c39324f21baab54c3bf0e6d5a9e38c8bcb2d4b225c9478510ad47101425756a18dde0d6430b86eaa6a316dc9a84a038b7a280c905569f8e325722b4ec6950d3a2de2b4dc5b72d330e84ad056978b6e04c42ba855aad2b089c1f756938d3a2d92b48c34f06bd5a3e0b98394ad1b1b842a2928aad1709741af568982e61442b43c6690cca13e492b56858192080c9415683823253f23f5c24904d90b9e1d087b30fd60f3c1ea83ab040e0e4c0ec82ad01120b9a9a8c57726a1526e43c887f24fe1ed41b182e90112526ab40cbe72cff0974b0e56338e3658cab3ec86b2cf71fa41ea5679841659deb3481b2aceb048c75e56738dea1be45f15671882618d2b37c2550c2618e2451c705114559b616d8364acd710142594ebd9d7a1b0436694fc9cbb487c44386d11cb956163639584ac0b012c04b53db84c658729add49519ca2db467b8bd90e36597219ec33d2c094d46098855a867b04e42d7833d0a5a4d442d2441186e648ea19ec1390de2) (ReplayFast.packedGroup 6 0x5024b11869b0d262d92b11d69f16ca2f44133835106be1f24a1555f5aa4a3e041d0920f031e05cc007841b2d7e5becafa8b5d2cba2f22afac51b05b35afcadf860905b233caadfc8791132528c41c930f17a54c5e5ed94d7262d562e34995c8a6271bfc8114f8188365bec9898f8114925bac13389f9284b51ecae48b089f035494007942517ce2de4670835104ce146c1af87c7084e3e02a12c00f2a4a1c64304887910aa562c1338b5d284a2c52ac5ce372a494c4e20d96fb2a4a562cadf8b2b16662c0c37b851b0e32182498955bf84ce109cb738b9d0df257d4acb558baa4a003c6268c672a57146c38c86932c75549600795252a5655e634d8693169d54aeb758267169e5c04583552596a2330c34d871904ce56245de55199052221247fcbe7162a2f2447f8bd2a84753642a0442b88561efa9bad5b31c6d416ead99034907f508c264400f907e003c20d8bd5107e003c20d8b6919ee1a5c49cc71913c520fe007893916da099c41f96f10d3621e493f961d17b120fe00789390b62416c5b6826717b258743e3882519a657bc65a45c5816220fc2e24b5f869a1ae249cc9cd12712d2637f93752c392c368ef87e50bb124e600787190c1224e45a48693161a1c04953971310fe109442b826720692c365af8b0d16aa1474653d4a310f12d266538c9f176a2d2429194d78dfe0d449ba4b499692587c5da505b8a5a416aa05c35129461464a05549b84ce0d44a4d54a386a2517e37f8870a84b0d4437f95bea70305cc0e94807900e21629a8c4170c5d4b4e133949aa0b704c42bb85549fab18243454a3784c628da78ad4a32c152ea638c9524946f5874a788fd493f31c6c38c8b6493bf1c6c38c8cea93a309fc32848ffa61e20e4b1b47e5a52613ec8ef452b89e6176228fd55509691336aa08688801f0e84ac5800e8847140c44f441984ce23fa0ebd66f2df1003eb5a841b2df6003c0eb841916e22f7c64a8cbb0a060d442db89e30e3633ac0c7852d1cee16a42dd85d51f6e177c08c95788833075c00796b508361c644e896fb0a0610644e696fb1e2a32a220cc7190a0622644098897094e592c26484cd00f6105c211841926a21c645a589f9176e0d449c042658ce2517a0ebc00f2d6a106cb7d86ed0742099429581d70a3e1b2436684210fca24e61d096e28fcb2d9413395188a3f226443c881324fe140c21084c9093e1f945b2851f169d075e38d889710f24a3c93f85030842545c04487e5169e16dc0988b5b03ae05cc98747e584ce58744e68bba8a570e842078c7289ff16a40988fb684cb003cb5a841b2df61c6413284ff0a06108443c8855206a099c78a89cd168d147e2db818f29ad13fe20d96b5001e099438c96fb074221e493f96e3174a587c59d42658e325bec28f826486e316eca1291de84cb099438c96fb0742068c1bb8897251e1f2c42e9417094e58d4b2591872bb6482c1a78173055a1a7c18a839717320eac2dd922b0d8a14ac82d837110d6211c2ef939301c213fc10492d286e301741b8893884cb5bec3f28264939b15dca9a47e58e325bec28fc8991026140c2108447894e1322132c6090e320e846138b27171e16dc133835110f258d4374940a801f5ad420d96fb074259cc0078c95083e58ccb718cea801f59ccb7296fb03460ddc38c89cd13a2277c43c927f11322094409886b108e28ec5e68b61146e0d44b0e8503083e0d841328259088e177ca57952b24d6047c10484df0b92147c3f2800e93bf140c78a49d1adf62cf44f18ba8939b1474290871913a227345d484a706a248ac44b929d0b7621744ef8b990d86588ab72d6fb18be5c3cb8887191e2a313ab39d6fb07425c0cb72970d2dc659cc5b2570dae061c64b89850310d621e478a884710aa5c342ef8e370ce216ec133953116c55c4e38c887910aa38dc21394af0a36099c59c56e5adf65c0c1d096e52dc6314ab72c7192dca0e8459696e3831e16c4b715711985e148462f56e584ce5b92b87c503185d58d6253871b112e461cb1a964aac53129c21382812522208c0b988652c520e62b86c719084e5492b84c4272da521061a8852310815c0e2139632adf71a54a4a56f7acde4c3ab76c40d08c1592e947885d2c955b9e38c96e5a49e38dab71d535280a229ab6cc32d00155af631a805504d95ad62bf9534ac6f1c64b1b56a78dee5022b4dc0cb0a2d5a1634f85bb17314af606683292a09499e27992ec88574a3c2c5441bad360e8420d842b2d0a063c95e948524cd4af637192bcad0b106c21583a12d0959be41a8821050152162bf84109f4716ec12b442b9f4610aa98ec04f03ad10aea428695290a1c6420d969b2a6a4c742bf887910421c843e4842b168e2d4cb37926a88571c843e4842b2cde52bcb40c6d32d1559be20b841f0c764ea45d2531d87421c6498e8173112e217444c88392c97129c288858d0d9e16ec344869f1731521620d969b290a54d4b37857f2dfa5a4c34e8b41083e140c1408827103e1f2442385df0b7a592ab37c41b2d365214a9a966f195a314c5b2857f2ce75b9464387e9108e140c2ef85bb23be0eacb6b566fa90a0e8438d8899263a20e40b9930f0e361c843e4964b96b659fc5e3562b883e52ba933d6d92c16499c00b802d087618e2961c055258610eaaf1c029005a14daac5d20f031e5a12a42d6e92d360e847d196f10e42))))) (q (q (q (ReplayFast.packedGroup 6 0x51ec58344ff8b76548a20dc2e7083614a439f84ff0e361474ac58b1315aa58c4310947a8e7f106c1d096290c121c64ac58b0a8a530b9c2948b4f16522eea294c41b05ce14a439f8b468a530b9c20d9579074223fcb70852891ff2d1c1338ad517651cfe1d08b07094e484c443883310ce500415683990e7e5a22294d47b2c6e21e443f88391112219425395c128022ee415695310a520e62173c8ff25a60b9a536c57b25fd0b9e1a786e9001e3bc4b5f82e714da2de46798be7084e3eda536c60914da147473b8b5d20b62c5273bc267084e39da536cccd0a3629b2173d6bf194a2d446618bbd195e148c17353138afa4a2a969c00f0afa1b8c945505b884e4c4a7dbd61f29b20a02778c5cd144d39de82d828099ab11dc688423d8b7608f2173c60905cd333e1d083c7030e0e525b4c3c50d5e1cd2536cbd329ae598a4fac5d10e7123feb7d841b11fe1c04536861108361c04b5f87050de60e8466796291982129c90f889702e627d2536c70114d923fe47f8b690c221c6cb7d83a1199e182443c96290c221c6c65294a31779333eb1d8cc296d329240074b458b76210247fd6fb083623fc536d6bf195e5c246664a498afa54d247fd28b0afa003a420c5b513621cca39fc51d1689184628e96488c1f0f14b5883928837003c2da85cd2b210b66aa08510801f0b6420d860f19ee1c645b48697001e292467c460f88360b643078cd90836003c16c860f1a0a1bdc19d861113be5254a0a46118836003c16c860f1a0a2104667460f8d2a106c16c860f0e321844a3d8b0e8c23183c20d82d92c69183e20d82d9001e2dcc34b871907421cfc20d82d9001e336c536841b05b2003c5b986970e3223fc3718897251e33b4539930f0c1e05cc3084a6d85b2003c20d871916e61a5c47f8ced07421c6434b8897251e183c5368cda91ff0cec2db852d031e333c51385a9069e335227fcbd116522d9216cc2d911fe0cec27f8841069e106c5dfd49528561f241af826713f24d42420c5b7069e1ba40c78a270b5213cc778811929fa1bdc37c8bc689ff23fc0078b7905b222bc19d85b70dd213fcb5f884096ab49f41f948ff867616dc27f8b550c121a4c38c82d9069e1ba447f94f5177d13fe16c833b0dd2063c51385d50b6213fa5aac00f0c121a4c38c82d916aa2c545ae86ff1cee57945b34e77867616dc1a786e91cee063c2d48cd58baa33547784b5585b21ba419d834f04ce2d52778c5b71f6d2d562db835f0f8a215c81a84171de10b6616c8b550676333c20d935aa43f1c64b524cd582324a725e5d5850c552d5666a82d90d2618245e58b550dee4d3a5e5ccd50676333c5e5826719aa182434982d92d5e487c594866f17822f5c29197069e2b16ec9154bcb85b22ca45e54cd585b2003c19d8ccf19ce182438c8cd50a464c5a536d68f261d0b6678a8a6d05b2106c9695351a8f62c4a969c71b2b162d6ca4a95c89e2b29b416c8693177e329e3499524977f1c6ca124b578dee401c0b9940896172d1c5858b531693146cb184a6d86760b64667969311ff2d5cac589f928292106133887910aa49fc1b2835f02321b449a8855885cf099c1a88b4885b30b9c00782d902e6210216cc71b0b0622bc16c88ff04ce2d7429195be85b322bc367860905b2338247fc71b0b0622bc43c964f11fd210600782e70e360cec2db88af07420e641568bbf0c1229b41338b1510822d725dfc8af16f2526c5f34a6d8e36160c19d85b7001e22bc43c927f14da587458a4a6d87425b1496942e785ce003c19d8ccf16ce22bc1d08267200e0efc1c98bd306a2088c53642e7994e0cec2db800f115e2efc0c796bf16ce33cc62a8bd3199a098c304833928160b9a5dfc33b001e0e841ca8bbf07562d9c62a8bd304c6591a667c18f177d329e098833a977f0e841ca86f10a5a39dc3978f1496af1bdc37c8bbe94db0ab41c783ef06664f341af48af8d361a4c5bc433b8676329c457841b16d233dc34b87191493572466748af8676329c20d83a1115e483c0b9818f13be5beca3d8bcd2d4e2f0a457c33b194e106c4578b710e322d5cb7d95c8915f0cec20d8ca714da22bc4ef8a4917be5beca3d4a4993be588a457c3a1031e16c4b1a8cd917be1bdc9098351110e22bc3e0961d05ba2922b1ac7192c471a5ca3d95c9178529b662f87190d2e5724623433b994e003c20d83a119f22dcc65e8d050e321a5c19d873fa41e05cc0c78ced244e4c3c66d433b8836003c67c8b731a0a0cec676851d0c1e1c6434b8be106a23da40908d028c230e84b59460f98c21a5c38c962286771c6434b886b0fd22264425882510f231845388a6d0742063c2d88cdb17c2146ca2e94a30232049408f860f0c22074c39f820707a217841ea83b10766170419d92e0ac470eac19c922cabeb27e45b28b0b0d2651eaac5c69b2a4b099cb7552f58d5254c435c93b10d6d3e060908b10994f54941d08f81241e063cafa96f1194e5abcac58cd317823314349860906a24bd2ac5cf812bea0e84907818f2a4a329cb78851b2c46562c5ec5623ade258c43048b6d0d3651ea653d6f1001e106c67f8cd52daa2f6cb7d8609194d57d67c083a1241e063c1df95252bea588cb1a8b5b178e332c34d871b28f558d638c86930c1258d428e9631161258bc3378121178958c637c9630ac6b51ec5df56238742483c0c781730dee) (ReplayFast.packedGroup 6 0x44dc528c563227d272e38e83530e8d238e4718a5d0472272c95388e30e0229723a5c74b0e1128ce2b1887492ab0d5c1d6836a922f095415682fc91c7558c52986f526a24c34ab18a53016a004400f886712aa238c1a383a32e421a7c52c860b0d2a1a2c34482ad094e0bf41808a3327e24e3c2d892d891c72554429956326a2294c06380b500ca008400889171cd22944377809b2b023dfc04788e3074a1ca42d88a33096a45742538a5892ab558c383806506ea2552b90c3470d7115962b28638acf713f424b566d88665472aeec6612b0914a634985289fab1a4c7ea505581aa41520c6c5b10319514e2d794529ed31c647b4474380b61d0a85ec1dd21793ed60ef969290ef11cc01c806e90eb21d4236925310ee00340018fb4a953011c3f34345868a0b7e38f82df295259ea1a2c86b10f21fa493f966d07a90cfe1a2833f019d54b62d69720aa330efc1f78345241d258e30c925691671c04399832f23bd224e45988932a6a2f9a359c7050d661cd2449c89312c657742dd8bc70b9a2f442918bc70a1e04845d68be32e6e4abca8c952cabbb2f1c37b88b3112657742fe870d110e207c287973f1759258eb9e8be71166224caee896312c2143c5d697370e1e221c40f973f0bfa1cc49d886b8ae7f16b42d98bd1112a2eeab9ec8b32a695cee0bc858a916715f44598be6ae6f258c4b0867517c64ade97a81209167224c2f685710af62eec5d68bc7256e221c40f8a5a912757745e397370bfe180c2e685710afa15ec5e88bbb17ce2eb429186f7112622cab9cc05308755cde2da8aad178e16b45e885230b662eec091853f29ba20944478a490e1a2f9a449c81f11254ade95b953117c55cce07a92f0ae5f1cd4194860f072e044c0cd55ddabba258c4b097330e661cdc9e8832f2e5d5cce2f885d12bba258c4b097330e6a417c35d573584665c92b99c5d312c62584117895cabbb08c45ce95dd0dc21b5c379870117ce5ccc58982070e1a22443f8930aae671e545c58729074e2ab41a994fd0232048c5dd97318ae238a2a1fd43f0e112576356895cabbb17ac2fb95dd2e624f4439686b6abbb17dc2f595dd12c6258439c821d045e1ab406757318bee17acaee896312c25cbe0fa822f019d5776b9683212bb95cb63578738ae5717449e8572987d65c9e191948aae4b0f0c1e080ceae4708cc1f753bf8ae24efab90c5cd0bfd5b061ce96c0ae3f082c2f054278126509ab2ec083010e16a2838d0711dea597478946ab8d561af2b8ec0e501355c6e30a84310c69001606b8004a9eb53d431d57198f0a1d4ab8bc1cf28ce059a32fc65f0dd54fbe1d2822b27dd5c5628e8540ae27185c134863684a7094c167571183e24b02b87c1f5039d520ea4182cf0172033419485170d795c3630b8636a3cb11bc4415115a22a4794789570786060c141a082ceae0704c411285710bfa073c08a8554ae030ad417256e580ea05a2b71c2b52c5254fc34556d58232543ab62c1fd039d098613092f8acc70974b3156a785a60f3a8b6c4310a5e1562874c083010a0e6244dd6b10d75128e28184a309921b2c44d4f8b810e5a9a7c2c20307293dae7b5916d1f160b5c8794f6b9ed60b4c16d8f849ed73dac16a90e8a62f02cc05f834c831b063498b56bd87a612bab58c0cd2d615a6e05b969aad67015431a52cd81924b32b58c0bb06995abe1e984b4859b091416653ff8dce091cb5e53f983f64b028c9c2b527fd463601493f89e233c448b282972325456e66684a719c13c1e8ad8f07052e4632b53c405005d5a962598615080a18e2b4fc27f19655a4e07e8140ad1f0d1c1825689868e0bf41f79673864e0b3ab32d66504d91f0e3e1835e882b1ba43738414a2f345e476e45858faa21ec2c2837e85670acc968566f86560a22b32c6170c69598eb6b946325f159762338efea4a316c429a818d24a2590653d85a8a4a316c49d985a5095e063492846118c225904657564f83121692b25c50309a159260e681c902e1591e1a9960d86be1c64b065637806a01ba887c69d05d53b068878166908b3b04745884521a558d61a98fd8854f0974153562984ba4be2b11c51b0d2e52baafac46b08ee3b62af2c5710c0556fe0279330a93708040b74ec1a9363b02addc4ed0a2d55e6abc86bea2fb45f477682972291562e72d85631e0544beac5912f05463ab2ac5c29905363b3aac2c32d051155e628b84ef0d71550628185e4a9eb10ec30a8636a9af14f4140851b1989148634a8520a9370a741488e9e842b062410a81d2a92b3b84a15d17b052e4502a12c185025208540e74ec1a24a2114760540b86ba1022003c05f000d50262da9384a803042408586ea84430884add5207a40e449414d8ec0a79b46dc7cb84bb23794ece2d885a2a6b70d4c1a88b84a6a319dc52949af8cee26ba4aaca5d12aa24cc529534f84fe33f298bc5350b494b4e1d69394a40f0a641518e9ea1fb4c0490350e18b6a1ca282dc09306013ede2c081689de30eec9d94e77874e024c1a28300994f14cc2574b2fa4ce2cba5dfc26716ed0b9e17386f11767003c5a3c5b52cc92ca61128602882b10541ac4b0ba1c2440c34290fc91ff143428a947e8a531824344441b8a1e126a173c52908360d3c17388ff177d14a6294869308360b9c47f96eb04ce5c0cafa48ff801e1cfe3748ef08a530b9c3498719194e)) (q (ReplayFast.packedGroup 6 0x1842ba83b7247a22fc0b483512d051a1e48088e3023e1bcc370806300c224d44cf83510d0e26842ba83b7247a4ad4a7e46878e0e1c34443881f00c60184a2e95d702321a1a480c8e3023e1bcc386888f10961c1c0318061128e0d44a7e88dd82321d162f08687840e5782324c18f07420e52200c23913810ede2db943a86235a0ca1b423f8bbe13f4a10411f876e047c471823f0e561bcc386888f10964ac211fc11f11c60edc3708401047e0c44acf93b2862308fc37080c3016a007400881990b4a1c9c2d792d90de61c34443881f0622251c6a688bf29fe2502188c35115aa53f412a825d2d1e243409188b8847f1bcc3868887106602d4008831107460e9404b823f128e253449788bf0abf05e4987423f84721bcc386888f109617842ef80e101860074960888510520f2c1a88ad529fa00f411f83ab03c2157c46e88d70a4615a41b486488abf019403181a503563d1a11fc6f30e0a1c3444287cb111e212c44389010bbe038411f43118de61c14386888f109622143e588870abe0eac2ef85e101c2240411f871b10661f543798947125e148c9058353273621ec3438960847f1c6c41487cb10661f543e0805706a20dac1b6827f144a263c291920b261e4bf497c939b0ace08fc1ff84dd007a0c443a24901929a4a5c51f455f8abe1bcc38286df0022007c136863712021c74490d6fb282924064c789951202262433b962e8abf1bcc386888f1096157a324c06500c23ab4845806f034a4c522afc5e1068e504a200c705076e047c37986d70dc6238c061801d2be605cc200819b0abe188c2db89ed16ae279a311c795001d157e03380610e1a221c442888f103e20cc414884b2df2177c50a8a3f09fa146c93592af082e125c4e24401abe60edc471811f0de61b846af8a270b5e166c3868887111e1f0440f884b0bbe10042af89471472235a2afc011016a4b6493584c5096e3ec2200c5e1002202d496c806500c2234c4a094e503562b547be82931c490ede471811f076e100437987050e1a221c40f87c10abe16f42dd86df1242256c51f8a59131e192438e92f9140258c412a926b0c46105c31c8a6294b31c144ad86e11abe289c2d788eb140228e609194e492431bcc386888d10c2221c3e0855f0ac616f40f685bb0dbe29646d389210c9225044bb83510e3a4be443d82550c0e18dc4fd492184721f0437986e1124227144f6871d06a64bf42ba887b0232181c2ab84331471369e11c86e101860074af98da7033627144f68e518b6e04c4b294da7877e1ce434f87050de6357c2d795830cee19526afc6e12e79296640f945d0246296436b894d22ca22fa52cc2390796019c0328a5904fe42dc8aa4a5984fe2962200c7050de61b84512894706a21c34443888d110a1f0440f88610f9634344f38239128e28940f685bb2afe19dc1b583ab0e721a7c32a865109c61b3c200853f08a64954b494d0d847227042ba8d0d1a52155a686c2391382105c21995f1144124864be85bd13011f8e1a9837e8ad71a64ae4455d8aea50da1dbc11f0de61c141db8947144a0d44abf8677296e0dba1dbc7050b76238c08f86f30b8616f42e0855d12b628fc1a88edf1eb6221c44287c10f960dbc1db851b0c9228021dbc3cb1a1a0c5c414823900c601842b58747080211543fd87e3076e4be4b148293052224841a38e4a9a1b018c0308d0c8abb238c2de811f0b761bcc2ae870d110a1f2c6af835104fe0dba6afc6f30e1a2214414856b110e207c3e0894d1a9a357c3798da69abf01940318d5f20861d1a6d3c06300c2192c3a38d0d9a1a0a4c1af4d4d8dae1b841a9892f073a289c45f87290b5e4f944a0455d91c616f438285bb00ce0194031851b0aba41046a686492b053536033806300ca410413f894c8c931b84b9f449586ae0daa08fc8e3018e030cac08701145a475408f85bb0bb21cac397938f0e0a29f422689e112ca0d44507851b0de6019c032806300c23fdc6a68da722d21924a5187472046212440e841728ba125408c84fd1ca205a26a6c6f30dae01940ae8d4d024623dc8b2c3a52ac1353628d8d4d28b93fde507851b00ca007400891650ece517409b8d4d903a3fdc6a686490e8d4756ac0870112ca1c1453e8a2d141e0f2c033806500c609fc8aa90410b0204f423190b7226d459603180610232048c0b3822311ed42de033806100ca3a940ae81631fde42c409181251b53036c10792f300dd047eac08701145a047c4b2870514fa283c379806500c6158c9c78da9208718fc8224da980ca018c6af83510a3621ec3e6836e823f560438089650e0a29f45168a0f0a361bcc032811f105615a42b38da922ca0da432691d50e5a480a6d4d5810e0228b4471858108c62594507851b0de61c1453e811f105615a409e884706a2177c2f080e11b52209c3e48361079601940308123024a083c3d0875504fe01bc7564da981c2146c1e5806500c214f4a2e8123041e1e843aa827f10ee3ab208fc3510a3622dc1e5806700ca018c0308057103e51740918125023e23dc111827f22ae3ab48218da9216e113c09e887b01b6083c30693aca3c711a48f155818e025602b9fc5af2e7b567c2d157378aea44f2ac0c23913c24e3c2ba806700ca0184008801f093210cc537827304c643629c7c96504fe1c1453e53518b6e49da52ec4330c692966033806514a7) (q (ReplayFast.packedGroup 6 0x274637e89d0a62b1adc8ea86b8a61f262418f86b8a6034504829836923390a9e98082a6a61b07dc0f895f28fcb0efc3f291df25260e74986484387223ffcb55465186a21bf413f968b0ca2210c3df530dae525b0254fc3ad241a0f3c1568a9ea5e7024c18252db8e3a48b295ac6f1074e103a4b5c26712d54acea18930c8cdb002c33652b1802e4e1a943c1790f55002e195800aa4e3098c4b5525589f65c9a7c2c1fd1f09125613f8494a47b2cc463182b517d93b4691e8ed11d2d48f691e8297052643d291ed0dd053a44c2729c05900b6017c7295203853e0a4475751fd8de247be2d78728a3ab2e649d89292a3331bdc2de9270a2f706ac01d80d50d3a02428afc5710ab543b62d685b5033543263938300a17b010cb8e5077a4d6146c9434fb18a4653527a2d0771f623d1285bc1070216169285ac5b70ab1422e04283292e6541de0d58f44a0df06ac0d28f3ea0d746643239132a09b0ca416749558dfa09fc4aa504389d6117a3a7d20d075a1d3a820d031220245ec1489140a06340c414f8295224940c6876829921a540a6b9287369f331c647cc501f884219aa808c56f25153f067e0915d23da19348fe4fc19f824544321915e9f83191c32291ee9e933d240d481a51eb93d267a481ab20dd3ca67e08f289eb33d6478e497b824625ea7fbd397003201d27e5cfc9034e3f6a7e0cfdd034e3f2a7accfc1034e3f4a7a2cf59034a3d127d8c1a920d53df60d581a920ed3d6e131825d161d3d1e02387ea9e673ccc0674e5d852e3dfa01bc03700dd389601980908283040c0a04da7820606026bcc3a503a9090627982409abf1bdc340870925665a2a6a6d01b08da4042686c4f30ec52f2e0ef8da896af407c2b1901094fb07848144a6f862e213222cc47f08b1298e1ff84dd08a92966019806e947f1be437b8ba2944b16cc2b885fd02d21554510c2010221280627496a293e716ccaf249ad802a26b21bfc35706fd271603e807b1e8126b6015843c935300b4015940a934f48c430144cba26e0da48cc4325808e132a125c24b064a1e224d0c4f1081611824cac05b00ba0dba4c7c5ad0b9a16924c4c32d051925ae4b586c3179525ae72e870892c316f42f0495b865a5282450c8a12c3924d62d9850f1cfd243637285a50b52104c53d4901a7ba179246ec39d072e0fbc0f8973291930e8c994437190d64e4c3f48370915b01a4903942a9157161c84047778c9a19148d847458d323412343c1f1010603d496d465d83e2066232bc03501fe069406d865583025c64037464b89ba0ffc22945e388fe4e722aec0ff03ba0602227c3db0e510a1624880f1050717b4add40e38cae038c1b7420d8b5e22aa104c20707c227cc2f041ef84fe195209dc5b12709047e8b992fc81c715843a34041823e1bcc36f86e111c6030c05a80e303de095c2f1870514fa573c4b283510aba19745078041040e08d42f088ad108e21ac3e0881f2c3a1d14935404184ae1b8437988e30a4a1c1453e95cf12ca0d4432e8a0f0a36113c22888b70dbe019403080570d0e56c4104820d0eee1f3441588470bbe22b4141856902760102141c25712ca22dc37986e3018e030c032806100ae25541b5899907560ec41d08849109a0e5452585d90ea205cc756887703ad01061a882850506192c96886d520460104a2148498dc61b8442448ad8dc61b8438d871d14962664424c18f144e0e84a08477786a2018c03087c1103e58741b0926b0232059c0b4874510d61c6c38e8a4b133216c40c783a128091d1620b82550c4e18e453746878a3617844238849109e1f0441687f12c3a15a41ea83d106d20a74737465d84ae238c03280630aea0edcad8923d2062178485a8d790ac21974423455d81c607bc12b811f2b9e1b842ae80e303de095c4b28351023e178c47186f300c60184507851b0ace20ac41687c1109223741b045e381c607bc12b8a2c83df038c0f78701145907be38080e3023e1c1453e86e106ea07ba2aec8e300ce15d41db95b1247a43220f7c96511c616f452585bb018a030c033806500c61574827913706d207bc1e48a272b6248f485f455d80ca018c2b1827f2079149e8df91ad0c8e44f2292c701136d038e08f852501c616ec37986df0dc2149c4d38935133e2b5412a870d110e207c1a88ad529fa04642f1855d1341178e091926b1192105c513896b0e3a572431386391359149e47189a90b7a269a292c0e311c61bcc36f86e10e1a221c3e0881f0e0a149438d85bd282a251c512961d1a1a09544f38281082e189c31c8a208a4b1494379870d11221fc444387c10e0e047c4a683512c3a53f412a811906ea0194031806102ce081c1ea83331089149608f85250b5e16c491e8707003a004409b806300c25782292c0e30dc216ecb9e41ef80ce018c82685632331038e38288e30de61c34447884b0d0e5c7c480888510521f2c44387c104721c1c03180610e8a24ec4ea88ad06a25874a7e81190a4e07bc07185250a7217842c0820702d1038e44887f1111e212c10685e301c60f520f7c209027a0ecc85e81ee8a4f03f429385688a4b00f411c806700ca018402b81270ee21ddc3ab806f121a159c752852529392436228844f2ad51d1647186f312021a1c370811f0e1a223c425971f121a256c08c870700c601843a2495b8e1a221c40f945d29fa0d444a0490d80c6) (ReplayFast.packedGroup 6 0x3b9c35485e3aa3a178c35b4ee79d4e2a1c38c8a1314e61a4cb848a309d4f006c06080271d4e118275cc02724ad3ac614d82a31fd13a9e06080270036495c38192a69caf0e74874493f927e006c533c0c1004e1aa435b850f24ad25d63c48664927f006c060802708c122d637186e70cc505d638e8081010a4b6ca73833304aa0bfa045c46f2219006e045801b02e922b683d8fbe91433d4c83281a91fa11dfe17886be8037229c45a829b05460a84a9a877f017e02f41e4801b018202cc7998081010615dc0ae8163039e228446688c725a6230a450c08101063ac47e394c91eb20de44bd477faa6a1c0414d88a7003602f406080b3017e3ccc45a8081010a020c953815d02c6073c3bf925d1cae2284af2477f817e02cc0098025069a09b415b42b9927e25d47dd88d0856f0a6c15182a121a105d60ba82b729c20ae44ce94c7001d0ae615b94c701162a1c15082a31d4d0ade543808b0536016406080bf017a006c0598087010201dc042808313763ccc4b4877f133a532c1e483ad223a420c7ba9147207e451415c82b701a600cc0f2810309ba52f23bfc08b115a006c05e80c1016602fc79980850106497472b877e915b006c05e80c1016602fc799834d06ea22b20bac08b05360a840ba899d1d6a030405f80bd003602cc00980251e660dd445690d3069a09cc533877e9d6b0efcaab4175950e022c151829b017e00943c481749d4f24b4744c6972e02433c3d94177841659f20bac8fb01163a240bb8ea702ea3ac60408085010641f47b781a7035242a40aa8fe69d4f021c04080831ef63fc484341778102020c7bc9085034e06a485881551fdd05d6341808b1d12020404181751ee23cfc1bc8f7507ba4b6c4dd417587fe137434282b9056e016403b808301a600cc0ba908d20fe020c25d86b5211105d60ba817725a13a2602c8087010201dc042808322723dcc84091372236034c019817502ee13741ff82b705724b42732c4bb2275398612a94e6914353247ac81a50b9306a47aa408b8b923a9c04585c9114202fc0598013010a0094041834d2c5e24141ec83991c2b09b437386369143531c04588a10efe1c04040808325161c54953815d02c6073c70795e491433854059801300ea531cb5a877f810202144b48a8106ea1bf413f877f06a24d641cf83ab06060dac12a88a09c2b02fc059834d116b55acb17477f817e02f41e48025051225a44dd899d15020eb4835408b811622d470a877e9cbf3d2c7944e159c2a242c05f8025051202cc009807504da0efcb5a8e4f86ea41023bfc08b116a38543bf890b81020214743477f80260094136877f125a249438092a70cf2242a70ac0bf017a24141e448b59d4e17223bfc081010a035e70a80d71c220b4c70b40d785aa0b5c744408b8b92021c0408077010a020caba8eb12c9a22d44b48a8713763ae472f94cb133a39941d68e611d6a38647738ec31c9e0adc15c80d709ba0ffc0f2810301624b44253877f0116060272fc0bf2d06397a75cc5c9150e1c644dd8969017e0214012808315020a2475c899d07364d64373892d0c6e1a5c12a95889d7339941d686471d41399604280831d7257c473256839cea56d2b26d53523be02cc35f85ed0afe56eaaf2c8ef0cf22342758c9d92aea3ac44dd557581020214aab811d07460c02758c9690dde0f2caba899d075a3ac2abac01b017a030405980bf1e660214041839b26b20dd437486e31e8e4102758c3cb003602f406080b3017e3ccc7538a8106ea41aa753c0b3003602f406080bf1e66299e30987050cd1172653385c89d0f0e7c1804e85817e02f47434a6794ce29cc3398e849d0f04741e44e859d0e2a0272bc6e31cad397e333808501060e6c733964c94cf02cc00996b500e92766a9a8165114d20f6aba8e848b933a1caf280bf004a0a2404380850b9220f475396831d62190c53c45c98b9220f63238a67150254d4323857f0cfe27622e4c023017a02fc01282890b92051472445c9817e009414480871d4e13740408e130106397c0428e9b00be030405e8077020607942e48ead0e623a8418983791d5620f42ec858303061dfc05880d701b23a7435a8ea8907b17b42f78ea91cde03640d390f08b93020c72f81e5010e3a9c1ff84dd004e004c2b185870b9220f496f845308c6119c21e8ea2ad073a6c3428eb0aca7069c108562f920a555e04280831d654d66042808326b13ace1ce83969d0f1aa405f80252aad385670a8e8705b63acaaf8c3791dc9579605f80250f123a94009829504e63a32ae0c02d00560d72ad8c6950e32148c25394a310d21a22acfc5b72b070e94ad04a378d2628da938c67d24e156061cf958105865b42ac0c02f032e5b2a9b7c43726dd0d5618180e925b1046e1aa811b06c153fe69394ff1c0555fe2368d86aad70efc48254ff88da37caa7ec2432bb953562cf923ea93b1be4974961ca8870dd46eb48638da20d7a3a6c74d10c550ee377804704e60914137872520024d7c1805431a69609caa15d421001d1fe63fc864aa6074c0cae0496b8d3625aa3efc7230db61f7ca3389a10b5141a63039068a827037443b54118dda1bc4a05cc7502462b425d4c6931751501e28a938ea65f1bbc378932ea7cb495435b53dd8a1e4daca0392fea75b144c35f538f845e180a9c3c7230db60304994d65d0bb10e0e1a982b50705)))) (q (q (ReplayFast.packedGroup 6 0xd2400a8e171b5a01d437786f126a6124a6fac67d19bd36b600a807500521b6436b86b5090e124433182890dde00246c68e5d16bd367e6cf86450c8e37d26cfcdad0c86367a72ec2951b49385e1a38dfe9c2b12146904dff8dda0dd468c4a6782ba346250fc01d00461b7436d9247040207f408b4975868e287c53389750dda0dd45af8dcb1b92374423792311a3125d653384630db21b5c3768341068e37fc35a83751b924cbc919801712e937fe5338a1f08c61bbc37884391bc9350e21c8de894cf0d1c533847516bd299e1a38b5f0dda0d1c23383751b96299c68c4b5f8dda510a53cc02d00324aaa533c463143e0d247fb8dff02ca374250fca1f08e211cc521ce051a4e05946eb4a23809e4cba50fc4630dde1bc421c8de908ee34746f381651b91286637786f1087127fe69d8de12bda12ec6f146a5862a1a92006c00d08a527c64f8910122820a4c77049f193e20a6c14a8e8a93e3434c1508e9e93d749740fd839293af087430049b38bee22724cbc21d0bf926364c689971c2e0a64709499785360a8c7b8498d9f1a39747134985a40e52523c5c78b2ae63a0a4afd3ff04dd25160b2883c927f03acadd49259236247e84f829b1cd9246e15082951cdd23be7fd88ef1c860a5c7fa491582260662477ceb1053238c241eced111de0adc41e48ef9da20a7c15082951d3923a634e82e891b711b42328ef8917b03bc0e2c04900e905d623891f08037009400980b3017e006c38388db02ea0b441a681c5051209b41ba9030838b05d40e282d10387004c012893e82eb071445e88db02ea070c47485e3136523a6040808511de0e7ca6688e891df178c4c948e9a6b2242c1d583330bc64e544af41c3802600941368f3282eb22f40e281750d2a178c53c4175838a070c45e871b02ea29e473095b482eb236c45e81c50bc626cc0e188bd0e3602fc0438085004a020c144892529ce05d4253829522420de484348e18d2a487a46dd4c7038a047400980251c2a395a45ec67700351a0e30986a90e0a299c33145e38c261aa4a9887050bc6198a19dc47f0c69071600d867d03890b862da822514d907160e1871b038a531c08e8a6b298e247c34b8e57069e5b720e2c01b0026009413981c30e0e02fc05e80b301020214041878906ea41041a68f29060623a41cf898d0792071484941d58246275a0e2c7d11d4d070e17081c3038a0cec04180870026008c09b85b10b521b9404081d5074e35e400d80bf016622f434186a916bd22f60098023026e020c2d880870b521b9428c8119004e105c220863704aa0d943e388250a8227ac37b95268d0718d4753433b85c2071408c801b0d0609541b287c7104a0ceca5d951d11790cee4f8811906751a0e00d8683003656d445ec67714850cee20b8542838b006c873868321ce0b8408c8a470e321a540e282552c310716873801b2b6a18ec521843311dd070e17082070232006c45e8225038a04c40e188db11c253a42dd95a10676265c49493931dce246a470d59713e1236e79495a1297522f61708119017a02cc0118013026e52cc87388bd298e08d42d98795132e26141a98f1f253922f64708207122a24a4047967685c30b844ff801b1eae288c50c80bd016608d449490e711b659d445e947b1289236e46d88bd917a265a50ccf57144624a4103801b29d228642dd83a1132e4e4cae48a1e944702f405994c7046a0e9c50cc081010651ba4ffc01b144627fc47094e314320e841d386f7132e24a4a0a49ff94461bc4170801b017a02cc0d189ff298e08d42d987951432265c37b95fb148d27fe0d18a2305c2006c05e80b3122a24a40478d43046a27fc75a89969a87006c040857114321bdc6a194149447006c4f88a232b8e2382511c2e1003608945118f2904aa5bac78fc695148d288e00d891512525494b758a3d04aa0cecada89972bce290a502c08f024606ca341c67d14790b861708a470036020404181cf11c23d8478f86830e3227feae48a1891df19d44e442e185c227fa45ec3bf1fa10b860408083039e006c4778a0511ea020404181cf298e22f4170871911b52816873801b1e3e3d8450287190d0651ec44c8879104a49fc4a28123287251f429f4a05a1ce006cae38a0a91df288c00d80810106073c87388ef2b8e006c33b8a0491df006c33b88ee9447006c0408083039e439c38395b504aa288c38c8f6f0d2a236a7b7c08101063eec1ba8f449447006c87388f52c06282a46dd5c911b527fe0408083039e006c7df90e70036288c09189fe94473dbc7b08f1f21ce006c3418a2313ff19f44ff4a238e3221ac44c8879110e209493f945d13ae288a7e8c087010a020c1cb839b0e4e1ba42d44fcd82464a727e1c0810106073c4778a791f8624927b7c01b0cfa29aa7b0c0870102020c7b08f6f20e606ac7a64fc78ada4bfa7dfc67d11d13eee7b78f1f0e321a0c44c929d10f22094369835124fe0d9412a863b082e15044a24f6f810e02040418f611f993d56219945520953d4e2d9856d283d3cfe38d871d13093cce00d867d0cee247cada89249e53020404293b49dcf265c43c929d24fe0d4c1b2826713193a9ea75801a927f09b4ada401b927e3a9c530801b21ce293c38d8a870d2a129c51892272415006e00d8ee70182009ca9884609dcf006c06080271dce1182266c4a70d2a13342c44ee78036) (q (ReplayFast.packedGroup 6 0xc546a28d3d0a0e21341fb85c308a506de27a84ae8273000c053817f05da29e431287230de21b6c1688eb50976131409c8de28007029c0bf82ed14f21bbc3788e8b0dde05fca5d80a700060d044ba81c1036e350435a8d4909ce13946a28501268506de4ba81c1068e1894001817f014e0bb453c82d11106068c0db81f10d6a403c15e8dfd09ce37e215ec4e1097e37aa0f8cd751bc90706053817f05da29e400181c11a8207c4ab88d3e83e31ad46a482ed0db2351c69986ef29761b5c1a0868503e221f469e86630c8652b453a8d9f0a1639820f8c6d703ea1cd20e0c0d3014e05fc1768a790dde52ec02c8341038235046998d3b0d6a01f401c8d471a9255c418a8d3f07f201bc3a887f7109a51a40ed887d1a790706053817f05da29e4001862506920d1c16881b7038212fc6f28db30d6a37ac019806f0ea2202435241c1806601e402c86f11bee36d435a8dfb1bfa0c5403788830ea2068c4268e3f03b6355c11a850f0edd06de39186f10db604e609c81a3110504e62578a7b0966032c09c81990b4905fe053800300b21c941a48341068e0b441818d2f010a01e4069803312ea01bc4418751034605fc6c586b51d62403c6c98d851b1e12fc2738d8909d24d346ae81ed109a0c6c18c8d831af607d4032947082ff029c697803312ea034c1a3806f0eb2206c16888830346000c37786f1069212ec2628d891b0a10140bf84411b0e014c26b8d4b0a0e06a42ed91bb1ad105fe50c84811b19029e17b81f1057a029c231847314463612053c2bd03e2029c17b82ef1afa01f40018349068219540d181b7038235a46a5803501fe019c27e808100b21adc27c925500de4fec9a6905f1b1e1d440ed8d5d1b0613643bc8783109a05fc1da813e8cab0af40f882f70caa013c6c295ed1dcd19561a492d8857b07c427e80a705ee000c03486250de20d246c3846d0d4e364415e84970caa1dbc6a587fd809604da3b7c6ef0de2504433e8e0a8cab0bdc6c383490006029c0f886a7057a36141fb803908da135c1778d7d010201640d181b7038235a46a580ff00de43c43a98d83219a07d46bd86ad26690af623682f701021bbc378804f057a362422093f50042068c0db81c124aa35a46a58d8f01fe00d42c381e90ca91a9e94d81f0857b013c37786f10edd07c617b82ef1afa000c1a08d8b0d6a3ac44ba8d93062a07c46c384e50d4d07c617b82ef1afa020439186dd0e4a1b6c0f840a785ee0bbc6be808100061c8c36e87250db60d241a080a5014e03746c586b512ea364c15e86a703e3019c275887d2bda4d0c82f81f113d636242d18d8f1b064cb46b446a79b0a1ad46c98d911b0e0fdca3486430d4e1ff215ec0810dde1bc402792d90872110428580210441000e1a083470006036c0698d6f260e34b2001c2bd1a62000c23189ff05ee36146c58a232afd27fe2318a191bca11b44ff40039a620af437786f106820d1c0018d8b1bca4c1c176805514f21102001cd310c4a1bc416880031ab23c7c6b98d3b1106068c0d58e3f1aa93c7e1768a791d6b1bbc3788e8b80aa11026acc6f11ade36146978883034606ac6a5878d80a604da001cd310dde1bc417b8d85009e000c3b7c4050881000e69882f71b0a013c1778d7d00fa35bc02c86250dde1bc41a08d8909aa3ad40378003006a352c09b81b9034635a48788e8b088207746c184031ab21e343b78181062a161c6c987311b1d35666c387ff1ab13ad63a887590fee206c4458d8f1b1a3bcc7458d871ab34cf46c8863d0c8e0a246bd4d31857a0d041a380391a62356417b8d8b08e601bc3ac8eb51dcf12dc6c44eb585ee362c312881b1116363c27992ed0b06167c75a8d689da3191c6bd4eb583ba1bc403786570ea2352c3c1804b026e068c0c08d8d020605246ae4d59868e0d0415e8d31007235646a08d2f08e60bb453c806f0eb2206c4458d451d4f29ec25b8d3e9ab318941688d5908e611a46f695ed1aeb12fc6fb4d599ab213146c54d598de2220c0d181ab1c7e13146ac4d319ade35d498384c51a590af675889750d6a1b6436b82bd0cca198c698848525923632698c4eb0dde495c925802d003209cc6c28d891a620bbc25f8d2e9a63364c37786f11afa57b46c48685192a109c63942bd92ea1ad402c86ef0dda0d046988065295a0a241478d911b2600b411b8d7d057a4f546c386431d690af635a8d93062a01f4168850b2ae239846c481db0d0a138415e4d3192ea1ad41a083471d4e4c1c1768a791a624f545af8d9f8dde1bb46cf8eb5993619f46494d319d623a9c176834706824c1c53c850b095e34c46f48d47097e37ea698c29b1b3a34c425f8da09d631ad437786d90dae1bc41a0843908fe198c7458289298a3a9e6c8829b1af53a2e37786f1002e4d2a730c6ef0e4a0d243b487bd01025302312c6ed068e0dd4312834100521bbc00487891b0239761498d969c2f13e435b4dad8dda4582312c349002a385c03a83470db21b5c37686251b5a19a424491609b5b00a41434625868e2d7c312834100520a241a383491c2e36b472e86ed06ea372c3238d969cbb1adc0158a1e8c4b0d041a383491c2e36b435b802b0c4a287e27c84608c4b385c37780090c4a39740b28d808c4b0d041a383491c2e36b472e801500ea1bbc2478165029e056c50f8dc91baa358c6e586250ac6335a72ec341068e) (ReplayFast.packedGroup 6 0x42ae06490aa800b079c002510d852e525a842c6d92109303e26b8c0e8edf03bc3b7493f8bd224fa52cc0d314b107461a381d0a1e302f49c3455d834a15722d0c5af0b41271603c89c4834307e40d050eb81d64fd22c2c71d0b0943961e2972ea1b70184a5450d7848a520a4d8c5b51361434634c96e6a19f005492850cd8b6a5c0a75bc69b1d6d42c6ab192f4a1570f0495e50a987465a3a10ac5b10429428e1ce920ea13f175cb0d50938b625642846c0e727e911fe23f93909ff3039c7fc4d938b3e364a3f3c0510fcd422606a9652828307940a04e2585aa38926bbc1fb28e107c623381f08cab19546bb91daa10b1b7c3738df6a1070cac1464e95aa623a54090507d8e1e221c42988891d7a59646ff507b884e4aca832c4172411412e2ba941e900f201c90446238b62188a823c577251507be33c81eea07f4894a5790398c0a56622cec6e90dc25aa42ce9006a06f0e74a8c44958dfa1252805c6b90d6e4b24802c4590ccd3fee1a593ac9fe30dcc3f24fefa55a3b7a7f3c5d527a103e6381954f2ab256d41968e7480e701cc04980f89fbf12749bf849a9f8b181c80f4e518a5a39420f7c6ff089a07ba1dbc571076d3efe28e94cf0b163eee08c93809f1b514c50085a09f1713bc6ab4f878e721ad41f74f718ce2181c34c924f203d3dbe2d993be9ec31bc4a2c4f458c0e19c43274f398cf209fc8ac4d779aee47c26c7c3a31b1d3cdeb37828f07253cd609185429e67023c90d82ea8c37186c1674f31821e0d72797c30505fe0e7c8264f2da7ca1afa753c5f91139139e75384e71e6d3cae8c68e3e9e4f57042064379a2360de489942d9894e0b643444eb19d621cda791d2a906d53c8612695849e3f09fc5ac4f1d8df21c2a78dc3bf1d625aa2315c2630c55218e38e835710f518ae43f872110ae1f24431862a9e2f49f46aa487589ae21d2773c1df04211ac638285d10d621cca75ac66f0dea4baa758c3ed07d6495439a4ead8df652ac3294ea98332067c0fe85a29d4f0224273903705b6411a74ac32b27713a2e16d82d521c939ce26284bf23a139be38287369cdb4dcc39b44b589d212d2730c4b7097a227a71ac1f5046a02e41e44e09816602f411a4dff90f21b24314474d892a1d344e84dfd8d16530c1be4dfb874647f26fcc107033537de206845c9bd71a745b34de389ea1d8a6ecc5cf07f136ce1318db306c9247e48f8dd91ce60a4c8554dd9853a0a44737491fa14639b414b909e8967080c0904413882612ca48dcdd91236247c6f185dd21ad378e86d829b1d29246e48d82a1052a3ab42ee8ea89bb3376485391170bba444a6eccdd91bc60a4c85c85dd22d5378e74185dd1e2d3766aaf91629bab0d1c35f4dd1884e19aa6e5c6c50d82248a6dac3a703a536cea78862c9b6316cc3014dad9c6a0e4a6cfc08709e652226a8cd511f1a3db41698f869b2707f42954d8f868e0faa6bbc65508e63bfa6bac3a5073a066241fc695094e20fc7d84d73ae56501c0674d7185c63f7c1af4d6f886651542ab4d6985a2003a6b1c223119135660758096881f0e84378840e9aaf0cbca464d3d81be34f26aac3a507dd35466a8916f05ae43d26a8c2db05aa43aa6a5c1fb2e1d352607093ca9a8b013c7c54a3381b628ca69fc46f201534c62f78d309433118c925476b9a7e1dac50c8e089a7f3c84798876b1c120a6c1508d3f1e39350612682889a7f4b2478d4d3d861e4b8269dc46f28d134de0f194989a1f03dc6874d3189e65352696c4f30b3e12d232fc4ed0bda17620c1c1830b0612d232dc65b0cbd343e19192f0987312249254c0f88ca4eaa5afd4a5059d29e6242924a94eb07fc0a24a1985463cc24ffc06101de033a4f5c1e1061a21324bac07d06264b8243bc40928d5202619484f5095e4bb4016859b059e1e54164476fac4201d23b5cf2f02ca3c8a3afc59f25d91a9e1d3809303b11a96b6b94632d151a16067895d0ed64f4232ac6551dea11b48f0465588ca11a478542bd8e320af2312cf451f89170e6c58d85098a34ba280c39f13d5139e27382d705a63ce2273cf3505aa40e2270cc4102462b0a1fcc5b12c9d0c6e29184cc863330e47d88c36857b1c6c38e8c0e84773c9c80241c18382404c25f8f2c8383131425b8f2a827323d40918a0a8007000c09c81c11a1e08ec0b18d208477000c68c81c1827207040af81651aed070609c8d7102c2374a09cc003068e37fc09c815b1b5904e61a380031bfe1bb41ba82070e461c941688d510382076469b90550ebe4b7c09c86b5246225d45af8dd91b921dbc2438dcb03e30fdca344139868e1bb41ba8d5105a2070469b80031bfe374409c8d63029e36b209cc1ab00761bb41ba86f103be454c2ed8dad0b02123c09c41c1868e1bb41ba8d51000637fc030834905de0bdc80080431b62360403e823b007a36b40a784910912123c6b181c11ba2372c6e4805b03be03f46e380e109ae0fdc18992d083830594103872300ea29b4244848f0d6e36040e08dd703e237442ee8dd483e31bbc6b18dcb1b9237542b1935483834914101938682ff13e4aee8661005a118209cc4c51b91029e35a87348007000c376834706ea0a846eb4003814e000c27e813908e627fa09cc003014e05fc1768a7902721bbc3788e8b01ba016469d84b710ee34fc3a88759103606dc3fb8d3300fa352475395ed09b6))) (q (ReplayFast.packedGroup 6 0x2504a088ad49c4340b406180b500c601842ba8e2102de04c411a4e6ba05a15ec9724e4d8f8640b4453806300c2283c2ba8e2102de081c4b28e4d0756466c8284e4d82321494453957712c91f0e81688a70a4a018c03093dd02324fcc471804102ce081ca0f85bb0f86251c38688910fe239aa3e1c525114e40b49ee93f300c2018c08c88e302ce081ca0f8a2d1c9a16ec02089650dfe0d4439b83ab1e460a4c3e1541f80ca01842f08847109e1f043f883d50666501c4b2961d282309544225407928e575a9f9c1190af6388276cc1e304213936033806300c239342b18ed8a7bb229cacb8a2d28ba209c3e494e512c94b96816841b80ce018420d50bfa8ba2852816d3dd25ca046445395cf205a565c4de502d8a4a4f7445395cf27e6238c972823900ce018c09888cf1382082c7f7902d0ac642fa9f9c06300c215c40b753dd840e229cae782390a4a4f7449d53e5823251729eed21311221fc456a83d504aa0ccc881519ba33601941b4913c9cff39fc87d510380ca01844224e7f8c9a440a4dac50f0d7526be2d98e7e933f16cc2fd4525933e14944d789b5136f1c6434a9184935f267c4d78525936e149495349afaac626ba788c06500c23c429e5c29d1d553f1e2d98fc6a63b014c98e51f384aa514278dc39d077e5b2478d49478dee1be44a351e3ae4a3ac27d6cfad1a0619fc64d4fad8cf219cc64b48db91b63c3c8f191f2916b1b9c37186e90cd25b6445a4e2180c23eb25afc32716bd236e71088db1e054efeaf583610d9a1b4caad53b58b6e156a99bc0ed02c207142ad522f8aee51226b7c5751add430e37894010a921f9a829c617048618da7f0c3530f824be443d82550c0a18da519d1c12362138c8d890c3237a414c5198ee0915b2bdcae38cba8cc348bc33048a1914222b27b1cf630352069c7f04f638ed606947b146618cc21dbc35e4f3d81064cda450c8a10356069479e50c1839e003c960509589064b1a0bac46702e941768f391f508ca47fa82ccf3502460d8a7a6c07900fe3d327cad0c11f2a069c84a432584860c941455057a0ba415c26f9058a0bb138c26e905ca72b45bc2ab53938dd64b2629a92c8a70f08942da8db4a59314cc0174325a592090c02382730c260c92964d23104864b243c4832d0d79042e0858e3ea487152492153818e6e17f47c585faa32338fc3c68638a0db0134139502f87921ce2815c6992321408681081dd03ca40aa810d5a5204929f653e81e503be07ac8364a7d94fa07740f3902e94fb29f48105373824658626d6cdad07353bde0428ef6914b01ec452535583f60e3448a5353974e2f5c2268bc08c5b181c131862ca1434284384534d877e4ae61ce8392a5670cf42d0503383c607b481952af8252073a8a8d1c30eee45027bccf7922560b5488f503f8e6a495439b4fc5839e07642d893f895874accb899514915f22bc5b986971a0921c61318e2b101719ccb3344c98b9a54c211ec3a715ca08f456d839f1572132457c934d15fa1bec28d83530e3a4abc81f48038e4e15ec9ee44c9874e2b949a68afd0df608f456d851b073e2ae41a9871d257108f61d3839f15720d4c38e8727047a13242ac852d15da2b9457f869510151326401823d0e4e13242b88552901721c444b44c9874e14b45768119073e2ae41a9871d15ca4bf43df887115fd08f61d3880311ee23ec393823d0ada4f7211ec3a70746105c401839f15720d4c38e8ae509922bb4291880b05ea2bfc43887bf1c562be4ada8afd0df6182c2b8823c90170e9c57f83a707460e7c55c880309922bb43938fc515a2105c1a9871d15ca1a5425388710f7e202c715835f099e2be412a8089086256d417f845d15fa0a3c22691510522460a438c523251e3ec42dd953127e62bf2264cac326a61efc43884c8a6a75b5497e4fc59a1a12b4a204871875a2aba3a3c6711f891326977852d0fc605cc4c7423d894e1a54393874710e2202c41a84c9047a3ec2316c6730c5920be29185bd105d200e401934d874e23ec8584803874e2bf440183a7073e2ae41a9871d253a4abe34a8afe90070e9c579839f15722b943938119255e0e9c5728119286e15d456887270a5a156420b839f15721c742818aff0d2a21e4401867924094abe37d8af306a61c7457685230b7a4abc568904b15f24ae634c9500a55f4abc41692b89e473c8c1e8534b82f2489a99ed227297e2552997c1fd0339093ea72824f244d1f4e1d687d3244d4ba697492fca65b16ecb8f532181da4d2297fc6f50cee1c2297ac69515b14bc630589d0a5d70dd40b552dba1d63cba94fc72709d64a7a959d2b30c6918ae34c862aa57b00ac00c8136a503004400e806125014ace348826b0c754ab672c8330885705e421592fca5531c1c1ba5283953a048c5bf5281826e05b2928d2690f19493e38e83ad2645489e1d6837ea44b21ac423841f0a0650e42f281ab2a2d487e48a92810331486e1059392a41f082c0919576a4074c843c94313862e0c4c88d51f1aa92168a1b1d4d906c52b2e56595c7192d29560b98a5496bf1b8c36e86e916bd47460878a74a3773aa42d4516f825604cc0175161ad924a0a844c1dd21113e362d78f8c9f1703d47c5465783ba195a46dc46b11b5451e1d29694a2431a5cb80511d853a480a512c2311449433e01490cea22f0e94a1342e78c3e0b9a858d0b10241) (q (ReplayFast.packedGroup 6 0x221c3e08239008259fc484801d002259fc48494e515aa046412a82b702c6509a00ec52515aa09541a391028023106c04b801d0b5e16c400f89470e1a221c40f83b911c6004420b926b0041007e4b28a0f11ee22e45164011928e0ee43868887111e212c00f8011004357a450340118e1a221c40f851b28ba004429e401f80ce0184b3d85e4802300fc38688850f96221c3e08011016a4b6423185250796019403095c7117e0d44b3f842711ca5474475827f2db60dbc0f08bcb1c72384a00ec41b0412010404b801d00ce01842ba80c5056d007620d88e30a4a018c030801d141e292c00f87bf0f8e4a3c412884b0042046409188f7044605a473582810b7a5182010d4cf141d007e292801d0836010406380c300424bf400f899880430074104852512ca283c51c88f70042211c41587cd04460d44b458a4b0a3a22dc20d804111c6118c1e580c70186018c0308057023204940b48e6b0bb21bfc2de89610e6e5aa42b485670bbe03841ee8999027a2f2c26b827b0eda3b3a010c01d0a4a088c525871b141e106c471806300c2207c4198021023205a47358281241616f47304021903e5174516401d8836025c391801d0931007e2ec96a8803b01042928021003a007c2dd87372d5214dc4a383ab06ba1c3437588870c0a1d0c38d83e706a616123a1c94d13da28544c0851b10c51266292841b11c612644a686f90e1a5bfc44384fd0f8259fc6ea89108933149404b841b0b72088c10480410e461c9c06380c300ca0184010801d003e1c6c2ec8537128e1cdcb54870d07560f741ae88871e2244bc37587d502ba18147e28fa907ce0d4c1be891721410f9e4bb892f169225f2104c09708360824516896507ce1494061806300c239140b396c10aea046471843e78a4a088c82888f70aea22e450742098a4a0104471806500c2251c386888f109608242ba83e7040e17844c285bb07c21cda1f3c525128e1c34443881f00c6018474881672d8216c408c90bf2b9a25da1dcc9e72b8e235a104c52500ca018c030816f041245e2062c5510931025e03280610022007c062809704e627c204bc09708663b3431d42b78a4a031c061806300c205a4a1b83df2ac9031604b86f10a4a019403080a79d9a0ee204bc41b0186019471980a7012e0314151829b056e398c0b1912c856f019403092071b2e3952062c0970a4a0adc1ef80c4856f3b3404b852522060f84062c41b012e03147198207014e238c23180410e6e16ec3f088a9145a251caea40c58a4a01940308011003e0e8c1f283e71fc5025e053841b1c66238c2318525018602d40328061003a004476580c502ba0104766874311a60e8c6ba83e3012e38bc48f82b71cba1f82469cecd014e0194469829b054235ec39448d38836238c71980a71d960104766874308c61f844548a2d2b8e279a454c8a9141e259445cc123274922a6ae3894115aa098cad089fa8fc314941e588f711a6235c37b870f0a36501c4438885103e20a4a2e8569006a2f2a3a1c52500ca01842dd8f430e6d03167198e4c814f3b344ed87e11c663f940ae9313014e038403280610e8638bc06287291a22345c06bc2911a29031629280c5018602d4030801d0022007c1d18d75073a035a3a1c52500ce0194031806127920f7468d8d091a2a342c68f81eb062e0da407e84d711521d0a06bc097058e383406b88b89fcb276c765ce331d23018c030801d002256724edc7e102c6276a72ad3d70a49276e03280611d9a27c23f0c41b1c66030c03180611c9a3b349408e931cc6276a053ce330836007400881370a4a081c032806300c2059c0208ecd014e34541dcd3c91079029e292806500c20ee441e83dd014d0ee629283cb00c6018471e8e551d22077c07e82911d960f74774831706d24f8c3f083b89e870f7441e4e4d80c6018400e80111c9939760d581a520de0a5c7a145058a0a4b42719c52504463b347198e5d02ba509c29283a51f52076272ec525074a39743944ecd8022007c7f2826c93b7276c7664e5d80ca0184008801f27e234846d282931b1938ce29283a500ca0184008801f0e524fc46c08e5d1a3138c65078a2d023e266213dc35704f60ed41b54e2f80ca01847178fe91c620a447194fe985260a747f44fe58a4a0e8c008801f27e21ca27f1c26d108938be03280611fc638bc14b8fe4a0a31494032806300c245e482883e1233550be2be942ea88715c4a1754418886026aa17c52500c60184118816ea84f149400f941f83a250469b188c8a7e7165c75d50bfa99e42fa9eec5af285d4c4e0328061124b24948538e83052642e2972c78b03562632229c4d708a54aa61d696a724193e8e0e9901d039d278634c927093b70194030829d05223aaa4eac3a705f91f0e38c922c8a4b149411c87c313c200447d189d504c6273c91794f493ab08e4292893b0f8627844e086ff06a258743df95632a6a27542bb89db137a1c6430596249f4708e449d83510022007c12a82732c3a563c3df89d50f961bf413f836b07561c048ef93131f4541ee38d8878a05b1a5c7b44e6b8afe28b2051c0a300dd393609b8168883715ec20d4e218d3241ea292c52500ce01841ba857f254e126c28780408f874aa4292c7c30a4a39347358e2113ce3b7c44387c100c601848168167023253944a0502d840e279c76f88910fe2019403083d50666) (ReplayFast.packedGroup 6 0x442da85cd1092427c420441b91ca004464b89d3018e0e842da822518f6565c76f8119110e55ec0e990e1103e20cc64181870dae2d147df435798fe031463b427b8b7a3fba063c357257e031c637858500ce31cc349825f90f249fc71540c7818e097c2d6827b1152106c335827a84bf031c1ab825f04f61ee4454866b083731fc20d8c7c91531aa4a9881210bae0f2474a80b90642199c9c886bc8cd71a64335474b98f2146c64786930e951ee63808fe70dda173439b95310e8607ec0cc8535243d1d0e2e6898f194e169a335c51b0e9509ee63d851b192a097c03386950e85097e06383570e023f9c2c285b1289a09ec637866b0b62513459b869b00ce309c39087b918e6097c19c912084f70d5c06385b1289a1c047f3827b0cd7047400883a506e6088c3b383c316a909ee1ab80c70b62161433585b1289a09ec454806710f22084af78c7f04ce4342454c69900ce5c2459c474b884e1b0603394ae8cd751340338c2f167a325434b87210f720ce412e912087e3549459c435786ae31bc34c8c7500ce5724634435787e219ac45b85850d820d5cb7d806718f6146c3a1ce0b12451b061d18347117e1d0c64e86c11046215c71b8dd52af2095499d47438d32531c3a143f1802222dc06385cd1eae16b4a98874b0a2a1434b9290290e721b8436b86af0d6a263c2d192590d0e12bc2fe83f1005a0064144827512891e6e720965b01391d0e033874310f219bc41090b111d519ae2c288bf11c60d5e033866b190232743608baf0a36182441283570dfe1e6a335c69900ce21e43a18821115219bc469866b11d60d5ca84812091c7031c45b88d7117e16042d8843911c64962488c6f70d2a2426033941491af0e942d888d70e5122de45b8acb11ef109c34c806710f252bc41086c5282a1b02475d5ef18f9239664b8c7b1c162902467c8ed047122de45f88cf084e22da467c0c7119e22fc2d883a70e5210e42c088e3884e379a467c585018e1734a9888bf11ae110cb7d88ce91af00447ab85cd0db61b5c6ec8840919f233c0338879112e208497788d72bde30a246bc8d3056a483433548d3abde31fa467c06716862cfcb088b04917f325c1bdcc950d2a0dea45bc8b70d36019c43c94af28722154133951e916f019c5a1856b167122a60338b4116722c14304851b06ae517a404c2b51bf91f865ab8fbc8edb4f842d3474b846254b23a1c06710f21c2c42a86c31ba11c5e49e94ae8d8357bc640466babde2e8a1bdc06706f516165fc8bf100ce1a6421394af0a362fca2b4c4271c421b0c36296450cd5159e13186070a4b0d44acd954c893315f45944401859e4134193873486f7572463d427b8d361a4c5a04125875a598a063c125018e31ac6378c7304f63c5425384011731031e008812506f6031c4e48499256e321224cc0c7190e106e213867317510dee641851d06f654c42dd922b19290dee641851d19263254305837b1e2a2e621bdc4a70d2a019caa3427b8a4631a2092c067024a320c635869910f22084af78c76824b049434c837b137e31d413d90b118e1100634f95da86f71a6403380c284f7019c9814125824a019c6378c970a3a325434a84a711c248ac2dd953119261bd4305837b2a7904965fc8bf517e2031e21386992c65031625384270a3a0a04411881d10ca4a3c29496850b11030e28e963a812f29fc2d14067812e1c6406280c304f6031c3768c3318e6019c8ef85bb0b9a323c3118125159d019e38c80c518660eac0338c8f012e030c06386ed0c462b3c13d8c73241e2eb2033c0c70e02030c2e6823900221c644ee80c70e02030c2d6806684af0e84ab041258d96048c09240c78802030c2e685bb0e32327413d8c73012e095c09181190836031a200c719193a09ec63980c3012e1b2c5d69213110e207c29f90930801106e56782072af510060918ace87cf31d42138c9687730e84a14427b84f6030c2969731286e15dc06280970e3230cc64e8c7f191e3b7c44783e710960ee44248acf2e3e16ec95943b98772025a1f3c719192a327406185af0de2025c38f87952a4a2d021dcc0110a5a16bc2ac90e70de245b421b96a106b200bc3758197121909ee4e6827a856f16bc2e685711f1a17ea13dc11904af1c6438f8ebd193908e62e6873284133744ad995ee824b14fc951971e818b1c6438d80c5024a173464341258e36049438c8c86824b004404b83bf2aae3fc438c8c9d002203142eb85d50b76025c1df9557073a49f41f78207018f1c646478fef18fd031606180972be606540088097077e1ce4aab839d12ba0d2c11683ee81871c6438d8c86816b5aa436b86e1077e1ce41ce8ebb2be616b440485a2814f17342fe40978e3a1c645fe40678afa4e02031c0111e76289c16192c880c35c440ec40418e3648a2008c52500220dcc292801100c60184a1782570b76010411c87170e26477c1df857f137a27044b8811f023255f4111816680cb1b04365874a80af05cca02402190aa41ea00ec69920f50046008801d2b9d007e25b84c51f65007600f801d002208e44de89c11dbe221c40f82390a4a571c46783a50b6a5684af789ce803f0074008852500c60184010858104723b7c4de88870a36207c29f8119003e05a2010c0110801007e111957c803b0044200801d0b661494378806500c2029ca21401d802208e449d80111dbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfba908c04d00a20762907c6ad0d6d2fbe38e871917dd48362da9276934f269c0b8520787ae1ca28f1d3d70bfd173e2e785fe95bb2b7429e51d5ae264b6c31d51a385920c7493a50db88665a5a4a0d0db1282125a59ec4330aea2cf28cdc15d02b24dc282cc6771965331628e8cc495bb1b4c28e851b20b22b728bcca1f0d6d45be1059540a28f1a7454b512fa74e18da890c5450dd5440e53d833ca1db4dec1804b3dae36006c31a86e50c2e2cf2866c6e727fe18da861d7211baa292c6c750bf8c2e2b2a845c5b30de204c41128571018e4ed430183a10f2a56fc0ec506dabd2221a2e5c575286e172ca29505f96aa16aa828c5ad0e513ea633e96ff1f51317633b8c5c84e300b400c8270a07f059c248816aa053005404d4ff1846229b27f4ccd728ba32e275ec71d1d793f967f295c91fc53f96ae48df49fc719dc66b4fbf8d5e3cca7dec20d09e63e4a6fac7070cde37d27d4c67719e90b1e01682c6992719f43408c92808b05ac0b780452b8936c62b882311b613e5e9e38d789f2714b42d78f91a376041c2d44f8f8de214b43754f8b82f223827a1c019095d3cf600d8f3b8ed21afa799c50b0a26033a796cadf2b8e327a039c221019e1da40394f1b916e1ada78bc5e90d6d203e06790ed101d258e333866509ee258a78ac2fd20da0c02788c50d019d3bde00192cc9de317cc35b4ecf9c46145435f4ecd8406033a765c22f13b5393634e8f328a1315ec72e85091c99172e2168aca8957172c2d18e7d095655c275ec71918390ace15882b286c7146c09183630a7d3ad665c95c715e93ac634c87209d2b15c42d985fc9d2308ac6aa425f877e5aa420d923f03fa232485140c584be27340624809875a2022742c5d723be07ec10648d38bb239b22c2c8d314290dee37c8908856f1bc49a8425f87e2097c1bd8c97018a019c39087c9056e2d0cb0f8bae856f0adc0338897251e0e7c8fe8c89192232042de8fb119390ade4f280670b660adc2b88e6b1902322473081190a461c142c24e6b8b6615c4b9886e11cc1097e1bd8c970d322ffc033825e9cc74ad40074e619cba39821f8c69907e139865b489fa9cbb174c4cb4d1b8742346a1bdc37b0d3249c41bd4c938cee324a72ad5390b1d2146428885d1fa939369c780ce947f019c51f870a9c6f148cb9d4b45968a1cca719c52d131d38c65ff8c35075a2eba717d04d060138ae7cb91bd098a469a706c1a91105382e1138217247e343c0c78eb29aaf04546ab4dfd87c22ca26cfcd9f1ba3374425d84b71f1d37468d084c51f21367e7c991b5097e468a6abcd570e6d35de742898098df4fe496085d30e6d01862db94370aaa156c298852f087a31bc02780609ae71cdcb6387349aaf16849fc4d45a58235e268dc1310b6e08942b881d90c0656fc9da4c6fa63a10f2335ce6d1a961cda063c5b7219a0edc0988571044a4ed430185fd009e04547d140c5818a031c1df95570cd62e861b987e491d7174c475972312b919ae06380c5077e19ac6378c75024231c41318eb506a22e82475c34b11d527d61a58343043e25744fa80ce9907232491b8dd498570efcaab8d55228e30ac10b8849185f257439a4c2b877e555c6aa9147042e2574a82873909da50aa475c84112ba27d220dc3bf08365aa23a5c7350dc64d321abcfff03360d6cb5540b58b9a02d2062c0c518de019c34c887924fe098cb0e8ba083ab03a404e40c58cd607541ab8c2f018e019c34c8427018a2aec0919438818b1bb43118c2b018a30ca1abc1d506ae320c03386990e9621e443588551042211c64588eb2a6242c42dd971f11a1322e33995f69907019c63d8e0b0a360fc449143578cd61bb40ea80c70c46075433586ed1906019c1ab851b2c79320e0638c8b18f6146c64a86232d76320a008c0112185343e0088ef6994f004479e4bf98022478a5abc01127252d5600892c89693004478d4b4580224e0259ec01127291f9e00887e69653004481f4acb802245ba561c0111585200e00888028fcb00443f24a4b80223e2a520c0111aed28b60088eb0942b00447964a0f8022367a503c0111e2d27ee0088d7293db004496e49e78022351243bc01110ed27760088d0e93b700446ab468580221a124e9c0112b011a460088690939f004481449c1802247524dec011262926c6008908a93330044b68433f80220cfa4c0c0112e4925f6008973492ef0044b99468780221a1a4aec01112b925c6008925491bb004446e42218022088220ac011082925960088ef091ff004447f494d80222d521acc01106b1251e00896ca9147004445149418022545249ec0112a411ef600887bc92770044a45492f802251c248fc01128fd245e008905e8ed300443b448f780224fea10cc0110431239600889b091c70044a0148d380224d0a45fc011248922de00893b0915300449a24841802249f23dcc011248d033e00880ce8a130044284402f802200ba360c01124211a9e00892168cd723dc45f441badde1cd21f8c6951929075652483f103aa502c20d8c808b0b326cb098bae88370f9c28d8541104e1f24a728bae83ab0fc420d80670d3221ac43c888724fe20840ea95ef158d0fc620d80c7074252c42c283f12c861a641f386c087e3004406383a1296216d411280670cd61b7436b8ccf16d25cac067959702321a9c34c95c907e119ae22182e68b0b) (ReplayFast.packedGroup 6 0x143c0c24191804606422e7c5ad0b9d35de1df8d769927324c7d64d4981a6389243ac0db10e9172e87385ca893316d424c4407880e490a341c6832161340601590ce98bb01ec7a64b5f87162d7a421c38f1085306e38c94328e9b1bf43a648ddaaae237259ec0c921c9128e20f84a293d70e8cb4442d98d2a0b624e9c0df13d526be0f18d48928b251482049998e3a539a48fd35913a522d69548c1c915b0eb459147bb813a224c37c95a28e1b469c8d8846523791b1604e8e2115b11b0e8e78eed08d24722353cf93095e032ca2b8fbc8a931bac20485492e7117861e383c5123d0ee643c870b10aa1b0c37b86f90c522f0a083c22b0b6a4fbc0838d7880c716c4abd83b9040e02542f085bb00c519f638e8719171505be01584ae828705bc0a18a748cdf0efc737465b89da13bc399437b8dee1be45e1414382e204140b7409d82860dec59e92a3013a19ba0c2c5d3135d0276951809d028606141cf91fd0cb622b2337c18525f63f9232dc66f2b910cee219863a86330f343dd422186b23e120c2c6990d2a19dc680414386f610a40a1837b013a006c1108ac30632375419d8f3d0d7e4c643538185074e5684b8986372e0e07340ff433b86b6333c79e422186f610a404e83192546375462e8143074e1b1418c92a30d7e006c04e87690682050c1d38187078e4dc41cb870d04420bbc44381cf103e046433e86771fd10c660a1809d06f6144c2858dcf0286266419d837b0e0e0dd404e83a72b421ad4b89801b1586142c2898eb5030a0c648268301039a07fc31a9231091659220ffc6e50dce1b7c08b820103fe1cda19dc09d13325c4c1bd814300362b0c285870706ea0cec14586b906821da432d86a7a60e509232dc63b246227c219dd7130dde184ca8e95b5067648c445a86a720161ad432d898493330dec2858513028602746e7837b0a16143c27e809d02860e9c00d92a318ba3cb43b48e350d8b306c97d89990d8a4e9c12a870d0d2a221c44893930faa1fc454f4f2d86f6143c951870706ea142c28984fd0286027435c8f2d04aa3ad471a89989e5b26248184e35999e0f1c37193710e6e16ec7d44dcf80363ad44c092809333266434c96ea933326643e488910e1a320e37c86f517b9266697c961d170d050e04e837b028602dc05d85131e79050e0a1842906f5150e1d190ed03a1050e04e837b00363ad44cc8ac3002a4b646418dcf02850c661e3819082870dec04e801b158600ac25790671fc6027400d90b126e20e7c386888f1096221c40f870706ea5c4c1bd8ac3261e050c18c86b90d7e3cbc12a85430c6a1b7c79687371c6a40fc08c95269e5b13f42dd90b30bbe40fc82c93e51e59150e38383752462261218cc09d003642c49b8870d11221fc4447884b110e20cc40f839f057a5054383837506f60ccc17a863b0c6e105c36f8319075638d41e7926302321a542a18c3e8633105c1bd801b0e6e2ca42dd92630232150c82c83192e3e4bd2641c6ef1d6a006c1d1898119063f8a6e7c50f0ba608749f34999803642c46e74191873e00ac00a8999128e0b040c880ce9fc7006c56195a1005612bc83385b89d6b006c3b48df592ba1ae26e7c6770cfa3ad269cd6c50bb10c462eb85a0813b0dec04e8b3d062122b66fa8fe286234a8c04e837b0aea4e5445686f90d9a0c4433748adadf651ec9ca466f8e361c644ef866f19dd02761bd809d115a10a428792a3278e15ec7ef48ad86f64ec404ed2a3115a02749b886ef176619dc9f84319863230fa490c35b078e06441cd409d86f6248404e93ad01d234e204ec921013a34e695193710e1a221c1bd88ad08521c1cb5e83750cee4d44a0a93131b9e12fc69c50678a6a175c0c985aa9eb3397c32385c99eb241bc2e49066924322b437793fb1766560c2d892a326e219dc15e8920a7f7006c1bd88ad08523fec4c086ef27f6428ca9985b9032a165c4ae8738a7f74a8c33b937127e34e04490d351282922b61bd88ad05c24a8c9b888ad001e248497dc71d0e324bec9c053e38ba61ce29e3c01b0d7e4c6496689fea763143c00d880304624f9caff88eb8e6223aa9d3d4150d8b1b1437c86f52dbe58f45ee48adadf622b49ca53718dea4dc260dc67d0cee306a62ec67d18b94e56b7d93948b9f087c2e7445788ae1762456c6f90cfa505438c88aca72b3d6cb7553938cfa2f7a9c7d69b12ed4e0638e871918414dc637b86f917894d4634e869516e94c4e40f886b0d961c6465f437b8d024a8c989869506f54c4e951867719310dee1bd9312a68b587412a8636a6871c6437c95faa6770d1c61551f18b5a47c298ed0ed05f94c5609194daa3e31b7c8f853138cee2eaa981c0e706014b7677e9578a5b73e4ca1b51ad8d3a1a545a051aba9725b6a7f9c39d0e0a0efc85180b52d521cd41abc1fd06ad3bf607583008117022c7f98eef08e23bf276dd5f51db611bc8d54edda35a11bc76e52d1a31a066a964c84111c61af2637cc6f03121734736471784ba2b52365c7170d9614f2802d0050d6d4ade34f86b88a030e7c28082fd06021b74221937aa547006c8585281842e23224a6c22d129949f61f583ed0436210293bc0c92d5944863778633224149d638e8719164547c637285cd23e208e292ac3a72b41491e50f93a30e65491607493b6a4530954b755217a31a4b1413685370491484e19f82330746)) (q (ReplayFast.packedGroup 6 0x1f0444482252af62dc404e896b16ca046eb7d907a814f1be404e8709110e1f0444287cb115900f69a1801d012a5bec053800f0079029eb7d809d293a1be438488910fe2221c3ea87c1116a027493a8f1c80c716b4053401d8df2027438488870f82018c9a18707293a095400e811b027a28e4b8695b506ea0a2c4998cbe827b4d0c031801d02360274a4e82550e0e5c34ada8375051624cc57d411b8df2027438488870f821b1451c8748803b046c37c8215013a1c2444387c12686539408c949d06a2018c38386f10ae216cca8797310ab6146420b83b30df2027438488870faa214c444801d027a1c7c43d87950c4230749a58cea827b027409e83b8803b2bdc00e8aea8237085404e9343293a095437c8709110e1f04383811b03de096c51c8cb5260a5c34ada833306ea0a2c8204291a0020c1212dc25b2686018c37c809d0e12221c0f7871f0236527412a881f15b229ac57141ef82361be410a809d0e12221c3e0934329ca0464a4e825500c60fc404e949d04aa1be4384888510521f2c4468861110e1f0420e850519a6323cada8cfb052209fc22681ef0756541c75645058df20274384888f1096082c9be971f2a8216ec63f8bfd12c24acc643441d813a527412a86f90e12223c42588850f962b8c5788acf253256d42dd85bd15f62bac4aa92b3156d096e08d80632686085412d86f9013a1c2444387c1111e212c20e8a39196a082c4809304883b02743508ad884b7085404e9343293a095437c8709110e1f04a72811902360fc43778063111e212c4468805111241ec12d94a71e3a0edc6728f93182d0ede10583b687e315d421986390dca155a1dbd54100cd096e377809d11ea2b8c5788aeb2b9216bc29693dd0e3a45b48258417086e2adc7a68359159e065c451920915f504f66ff89de8237018c9a186f9042a027438488870f8200f434c811b15ee28e465d411ba686018c10a803d0df20274384888f10961a6457b8cf719b2082c9be8961183a5954675403d8df2027438488870f825394a4e803d110a1f2c1a8899511221fc4447884b10a6222412d86c5023628e45048cb5197604f4651425b8df20274384888920f6221c3e094e50232223c42588531e3a1b241db825b27ba50dc20b85750c5203148b78cf684b71be404e8709110e1f0408d8f1d111241eca72949d007a22143e58351132a22443f8888f1096214c66596f119d6291409ec13d04164a84b8f8dff04b617941d885c1083a14121dbcaf715d63ef46ff4215842a0254031934315821be404e870706a2572c08c8123076630fa10ac06326861be404e8709110e1f04b0e8255111e212c446886118b22b04ae38c3f012a312c7d495b51866318c94c81ef04fe16ec34f96092355074e3678540812b4d0c62f8c4b0df24d0c04e8709110e1f0442988891c4230fc34c95c929ca37fcb5c81191f79018e81886f9013a1c2444387d500c64d0c3e08d29270e05cc913881f074e02547a98699183a3d84170818f1e5e0fc444a8cea812b018c04a90310df2027438488870f8234a49c381d90df2027438488870faa05cc91393430f8234a440f88890e0e074c83d82150d963c7420f8066812b40c437c809d0e12221c03187c11a524e1c38380950df2027438488870faa05cc91393430f8234a440f88890e0e074c83d82151c421b2c20f8c94842b30040c78cac80c7085450586f92062027438488872686177c38f8063076e334a031c6f9013a1c2444387c11a5222443f8888f1096207c3ea83a7293a095454f899114d630246658a2b00c529ae28d900b24d5177e50582150df202742ef46a18df2177e3848887103e5274a1686ca842b1be404e8709110e207c5059343207e388466c945d023249ac447884b074e29ac26191990bbe1a842dd85b12126085439486d71cd940fe66995ef19ed29ae37c809d0e12223c4258887103e38845358cd928ba0464ae48ebd00c6277a505c6f9013a1c2444388332686282c95a8cb519460e9c04e95a10b625b84656920b233212e4ae44a0ba6864ad465a8ca31e5e282c37c809d0e12223c42588870f825394ae481190e3a5b840318c00a0730464443881f14b6074c6195031a6861c1c04e92b5187e15a462f85e318c60dd49878932932314744c8900bac62105c7f4c6050c713f968008e9e9fc70954a4e4f538dde4382794c27f19d101ce799807295a73ca43b492f3019d2b16a0d873894ab1b8c8268b5f0e6915963938564934f2b4c56b844d158906b6b8f8a5503590ece7a98375134d0db63488636812b04c40e98094827b0ecc09e836c9f7b105c9ee43b786a20eda4d3c5b30ae2156c7de9337134d3ef62b88e2902e205b4298821d02893eb683687089f5315d42198d6f2cda5c6c8cd91be9f2716bc3ca43b7903e146c935903910f507667c983a1018d025611285b5074e076404a83b70ae254a49da41d38b6a08942bd92eb28ce074c0e785fd0c06080480e801502893e4e2da8225026215c482581d3276a519c21b96c32dc93d362969641041922b604e82912cfe22b25b8d67f16e13cbe34c8cba8e934f6c65d42918df258743a482912db504d618f89890d7504b609a812d0d213cb62db95a09c6b129caa288229c4b55045b648b5ac3e22d2362c6c515ed1a8604e856919d5193e30586a108a2193a6e7c44d22e935e634e8b22830b) (q (ReplayFast.packedGroup 6 0x22143e595b50df2568c08c8b7504fe5b6c1d583ef16b641942b24a2582665ba22adc25d2dd504ce19d85b3003a04cc1b6c3a32b4104ce58d81330b6603bc0e280750ae2156a099c5b3003a1bbca99811d144a04cc095836c963756d42d9801d1b6215c428a8b1b038a01d42adc1330ab52c6e00e86ef0b6654cc08e8a25026604ac3488639082e36c47b784ed2d7a04642b892db1c8213f42dd809d26e24ba466c8b23163220fc58d46c5843e1b126f8c3ab2735348e0338d231be211b47004f498ba6033a797c72706093c7e0fe80ce9e170974a4e4ef582e205b40f981449ddb0714076816a9dd71a74b7e82810d2a2d926bcc6951af13b8e2d685a49dc3023c5a84edf853644b276dc0932b713ab6045849701893a4e20f907696af1a445ab4e5f894e304222bc6a908ad394635495fe9c874d1c8644e2d89de13b439c4e258f9e463c7524ac5a4ca2b12546ca8d151e296c5454e2199da129c6824e0f9e3e2c22428c8512b6d37e650d93470115317e15a8fd929de306a331cc5f1a09115e382952f0e6a198c10184568e8b1a543a24dd987ce469a6e5d4a508011ace1e086b29aaf02e41a08327263935360bc852305b11f4e10587d297f30f041e18f33284128b65168bc90df62f92516c6fd0dfe337a4a6ca2d07863f9c4a68bf89a5305142eb85aa99ef023c5ae4ce599f22be41058c6099b31d0c1258f6a999703dc28b4cbfa01e285265dd32d041932e62268f38995b058c0b288a0994b2574651c8410d7132561e1819898bf19cc6834c5984fe05e48434c53a8ba333260ed6430a81305e7c884af14f6032ca2b85a498033294660844d18e90f9e4b583e6932b26546824bb19e923f2c3b54b838c5e40d43038d06827b0a24b37813c82df05bc32e4b718e561682599ce5f08de383a578c3ad16492bae38e8719184909de91182770e692b660ce81fb158307f439b43f98bae0fe2204c4091c592ade6a68e42953f582c6fc8a2b81920b245154a6b90d61c843f487dd153d29166ec80ce94570e4c0fd83989417521c82186b68d871b0c5058ee308de4712505c47508ce3b9233ac96b083e19d2504d29f08bd25564aa91c6932b307c15a8b728cf72d542d244bd998612f460146758cea19ec65c4175a0ba05d48f0846b23b5264677691d308da473a1aac35505f925ae210841f1979258649682b513390256b0385aa80cb019404a49559dd611a48e6494b8e361c7460849338a525984344490199f609fc5ec48f5a6ee359246dc41f196122d6047910e8b93172470748ad852e4602451cd65271211c2450d2e511dd08ee72f8e0f08d23d243b588a1034e3f220e0c1c10476400a450cfdb08d23f723a4c02b087d11c63a488a108e211cc78948a19e1611d48ff48958d720fcc52583ea91234bb493393d0911319fc5b9487b8c2e18e2429c9811f0d172645082930b911a8635095928f771eec74f47f18b664962322c7f10c8a191c8d947f1a26e190c8a147bba26e11b489d4749a3ce478423b8ef48e871d0cac38e93052e43ca3a1d12d27964362365c053087d1b16119895c8cab10e432a46a1a98e430a314c46922b117961e086848bbf44a4234912a8b8302748df456b85da2ec2109c0db0425022e04588da8ad33b6c77091bd08da46c2282d3a1290e2e62261c5ad0e8512f615a8b50883b46cc8a1864723850fc65dd827f197d0ee63e68494876f16c4ad043b38a62355a10ac02b033107be2968f4d080a16a204acdcb0e1500f625b84c51f5d00760f7803d012a00745ce81d9155a2f64ae38bbb042a2f1a12dd54124da485210ac20b04f63b7c5e88887111e16bc2968791109606b4aa0811920962eb201ec095003a2f7c04e856917761a6401e96b70b5e14b483e41ef812a007444941d9812a00744498095003a2f1c37b809d0e12221c40f81d9175a07bc52d8bba83df025400e8bc703b22eb45ec81310dee0274384888f109622344028503253246642dd8bd127ba54c420b920917c5076600e809503b22eec86d8e5117be5adc2b541d9803a025437b809d0e12221c40f926b082e15a45ef86350c76181412a809d17b215a45ef86ef0dee1c24443881f24d6146c44296eb1396130c25e8b8b1406188c5e8413d865a1cd208dd2f91705025600e8695013a1c6401ec87911121c2437b9371129642c200ec09d293a09749a18351013a1be400e95cb0232046c04a803d0e0e2a6409183b3169d046e9a1801d0df2027408d8709110e22143e087cb115a00f404a86ef168d046e04a9343007a1be404e87071896076461f87bb20721c22053cfe910c5025604a9343003a1be404e8709110e1f0444287cb115a59fc5994095a686007401e86f9013a1c2444483512b960464443880d0f82587412a800f012a223c42580a70d3a2db454c95c704162d3c1f88e252359029e9a1801d007a1be404e870911120d44ae58119110e20343e0800f012a223c4258f1d2cfe2db454c89f92b8e2d3c2d7904b076d02565998c591582571c61f869d20f6023c62985af27ba412c20b964b186500f637c8095013a1c2444387c1111200749a18351293a572c08c803d014e04f457b8a391976543c08d8cea827b0d4404e86f92b96046438488870f8225ac54c8a39169e15c42d9950f2e62156c4fc8519082e21ec31083b8814f029c1a8809d0df2572c08c8709110e) (ReplayFast.packedGroup 6 0x3d16515819b2c153cd605c93c09313420c4c492929e234e84a4387329b9f44dc271913e92c303040138461003602145408a3113ca373c4b08a869137410c22f948711353bb663a823b15b53bae93186349d931bec83b4e8d9ec641d47b18f4f1f9d39f6b379585252539de30b82690c711b06372936f0d813976981931c899b16f42664d4d8c163532712cc9b19be296c6604e0b8c1613326b7ca5d1ade5c6c85f4e018c16306a592d60b0e4e16a2512cb5116ba2a6c5128b249b63421496386349ab30f9c21c91089a8b19cc57e4d1b95fe048c6614cd99982048c57e4ac9959231e45fb8a2518d92c8e2128b228ab70d4c2ad4bf9a6ea29525e8c67117a1201e21088070e8d2f4628d90629647113437d926b20ee208c2dd886116461cca5b6c04d1ab12d3e28d86fb20452d2e07b8f1096471a7c7a2416d9dda05b258fc6dd21c12c6e1ba8ef48317062c1cc4b0f9aee1cd254cc4f709f21ce254ac7e7152700b4a4043b3a5fa3eec3f141078766041c96049df89722a44a5d834713be26dc61583c107862a543968bf915252a561a386851cee09142004a93868e55e486b8e76952309bc25c4a8d86a20d8a544d3db1559295621385408c4f048c1b28627233d291625c801c947f023c2538fb280cb048c0324a2586a60d8a128c25114a927ee2d78f4c8c9f1bec327480f8106203a4f5c4fb1c1523ae38d93d2908739744fd43898712210a417c0b32425140605b850080c30e9c030455b8e3620ba2a1c3470a85085610a95708973027425c855b068e531c88b89b707862574b90455b814e027425c855b2df649c400796fb06f63af438546cda77a1cca2adc09d09720c9e2ad94e1074a23ac193455ba9c21b341e083c3064e17449644327a9c208ac1d28e7d0a2a0c9a25cc4b90ab5277ea6397210d5a1b1446489810a2a37522adc55b014e5bec93846cd8e7217442e98ca28ab7029c2ad80a70d9a1be45878f5b170e1a744cc46cd814e5bec38586cd1449156e1df81212df6320c4ef89eb0ab5277e64189df0e1527ae1ce91fc8ab71c2444387c10ab627aa514c60b0635289638e8b1e89730d1c0e890a9049612e2255d4e10b6a12ac52249f9871623fa4f5cb4b152a28e458749b784463552484c0f12af1236e21088da92035704aaa470d8116059438648858106021c2d3487b874e0eda422cd1b018d1bde37b86f5145107be2d781ee901b15c41f841ef832e07ba3e7c71d0e3230223a1c51b13951c1e8d6870a8d8f11343e78e251d1904b6372812d216914ee21b802e87e34b6ca1b9453080a1a9a083d029020d0ece11585b5074a3e5a12dd40123210766b79887a820f08ac2da81071a8904ce37083b2814f0fc409981d9074a1bbcb869561014e0d1c12d81d0814f029c377813303b20e94ab096b7013a5c148c240a78a7604cc0ec80a70dde4964854970d039227aa29dc13307e2029c99d81d8814f04cc0ec959f0d8e0fc4099800f057a1be404e8709230a568c44396fd1af2207c77584170a76029a363c1330b62560c0ec43f182663d4c1d281d884b742ac61582ce826704cc04e95b504b65b7c1f88fad1775159613f8f6687e3007436390a914360274ada813304b65b7c38488850f965c3414589b7068e0fc43a188452db6058c2b246c7ab6a04cc12d96df013a1c2444387c12cfe57a45a7425bab6a5c34145801d04b60d1c8548a1b108a1d0c0b1941e8a7b048c363425b84b656d404e970b0a791b1ea6e91a50e1114f629e88870e121b1c37a9315155514f63e0881f1e6a14f4b408a88864f1434429425bab6a5c34145801d04b6027437c8709110e1f041a895cb024659fc1938347215212e650d883c864f1a5454c425b826612e437c95b52e1a0a2c00e809d0e12221c3e0881f14720c9c1e5809d0e0e096c1a390a9200216043a1425b9e161be438488870f8228e4545825b15250c9e31b8ffb0c7610a436f841727ea0a0485483271aee58bc39a8737100b175c4ae425b9e16096a25cd5b502665c34145801d0972027437c8709110e1f0451c881f2e1a1bbc7858a8d068e496485481d120021d0c2fa94108acb0eac46444b9813a1be438488870f8228e440f850f0c6e18ec6ea8417050247c4193425b883e096a23ec123284628e2193d67f152104ce19d801d0aca074412590a920020d1c4228dfb07460b44099809d0e1e1d0c44381632d4a0fbc193847d2bd22f1c5d68a2517a111f6af48bd8864f0eac04e870f110a1f2cb6d8ec9013a1c3c44287cb07565b6c13f83272b6a4dc4443801d079611f425c890904b6105c1df887b059d12e634a84b919ba4664677447dabd2240212dc70f111e212c4468805110e203412d8503253211f426881e300d627e471c4a258a0646624fcc6f90e12223c42588870f82539451f81ab2a81159604e8a250aca1c3c44395e91625159604e8a250aca28fc58d809d0df21c24447884b253216ec04e89f91e391596512856502665ba48d695b5063e027437c8709110e1f04a7281d504b61a545ba8a9904fe06ac7bf4a258d3a156a366c709110e1f04b4586cd0e1515962b2809d147e289458d809d0e1e223c42592990b7602742b28a25230a27e638c871d16464acc4fc4b1b813a1c3c44381332bd22db2512c55b0acb46b434e869516260274387888f10962234402801d0d3a2894aa082070d2a)))) (q (q (ReplayFast.packedGroup 6 0x3d546608a81158600549b583490dde143c8288cf10a3a3f3c96c8e730abf11f45f244d1874e16d4ad082e11936110c3788ddf087219d46ed424f8d72000c1a084d1184607046328a8108862bf42af87690ba62f9439c873303f61b847718cf102f2093c08c973119b1157e06585d1205d13460e0839f1ec2330426880bb0a1a1aec001905121c233c457e851d0ba2341c19e8cd9094e2f941ba847d236a3ff420b93b71ba1134654084d10ed20f1c9f144d1873e3d8466086bb09fa143c64d841f055e3894411882710221f242688089060a0954b0e8be48383070461183bf09822324111821b09820d1c1d18dd52e4226c472e44e18322033c0cd82c11d6507060e084c115fa0e8c3468cc11ec247f467e8cf102f213843ed88390abd13861a3941d09c21f8a346c1c115fa1956091811f19bd157e2af8cde838313040e082b719820e8c37790e119fa21ec6788223150223241e083c30a82326c2908d068a833ccc6ea41c19a061a640e044e187560ab47dd44cf8e32341a0e9c82503a513065bb8be50d3a24e468342af8d2a341a0e0c263133106ce06d938282bf19540624099984e0abc55d40058bf616b499c8601133e17ec2da8005148a026426081b302be3b3c0e08e3f13ae008c4ae415f898206cc30085fb0b6a0014522809902be16b44cf92511bc61dac80c84bb20291306300815f000a2914990899f0982015445144c182be18040028a45264211c20d9c15f0bf616d44cf84e1137e048c4684005aa6a0012010c8f508e100164cf815f000a187c1f384c104aa17ec2d685b5099e00848688d1a80431a646578021036513e655781231779133e34c944f099e295436788f10c5d133ea4881b3a06a330a002c99f098209540af85fb0b5a16d430084f9000a06cc4eb8a130246107c56841b3898209540af85fb0b6a267c30082070366057c26789e509c318044eb822f12b9133e20f8005898217ec2d685b5133e00146578aed024615044138c1c800b1c6c4cf84c102be17ec2da8601040e1a7c3b0823113ae138450981230a3a346c34a84a710d6225c43f88e10fd2217440883d507a21a3400284ce942708bc509895c8ec309542da82070a82209cb8a81b395b631d41b287c70f2e06cc770826b2642228a2a0c2551a2513e61f38af919da32f428e81232a3513060af85fb0b5a16d4393899f0c02081c34f84c12a6a0f9c27c8af919da32f428e81232a261504a9b808910462dcc1818865055a488468244f9933e17ec2da815f098254d427c867f04c6356227ccc9700ce2b4463a869904c64dca260d449133e057c2fd85ad0b6a56d434f86bf0c7618dc20b88bd26ee18146b2861115a231d46448c9d0246150434a8e3482bf18041178231098218042fd822f13ae057c393907912b913069e2936a826f004c01188fb142604dc157c1230381057e2fd85ad055e378c4eb860104620abc9b58e230bf616d44cf92e706464a34260849b02be4f3400d895c89830b4423184f90906329c0678f3d004638fc7dc84c1203642747068f0e898312ec8fd42afa6d617ec2da92e706461804249849d09f2057c11889d7251a3cf471542598ec2130426f807f01aa4154058820f04b20abc9b2921c98fb13b47664c7b8dca1b9c08b44cd8a46133263cc07d278531de39383db0bfd281e9438a4e844f281c11380ce98d309bc6c88c2984c62e8e12e8b729673503ca1a432d8c261c0cb438e75019a0cb492b954e854f09fcb3f8339054d189e40f87c10c4e21aa1b8c37117452b1e34b96e286e32b1c1b892bf18512b1e64083711852402c63e86771fc612e24e1cfdd1b1d202612a80a686e3019c63f88091672270c63492b5158e31dc63c820b18f6320434a837098f731fc8058c7d00ce57e263bc3cb18ed270e1e589c318f231de00e8a491901270e4048b39205231ec63b8ac70246402c63e89c30416571c6408701137a1abc38a95352e260a240ae81631fa609fc5d14c7790122ce48058c7d18fe182c8148c7b00ce21ec63b851d0d2a225cacd8ba297e70ce4801480998fe1a5c168902918f6402c63e860b07961bbc4e18067174600741a88c810e0226f434f880917e62ecc5638fcd18d2404463c903184160dc2404c697101140a630f80c4a017270c858500384ba3a2248fc26b123d3fa61e991029fbb0dd411688c89fb71134752426984d609a40174ed59daa44cc14d919c9fb30d641cd4fcf9f921adcaa484f52b553cc61d4895f0735091e1238f309d8f1e2c45088ef131a00ec9cf90549d4b3b1c7e58f0305323a927e5c2a3052e4562763d18b1d8e0a6c8954fc9aae22804b384ec3a2fa3b0c151829b224d3b0e76182991d413ef62e48aaf15362b945688afd04ba113413f90d49f5f56b47d74fbb91920e8c72e4faf895e29ecb2f4fad81c2141a7d4c05f00fe13749704f9d80aa3e6e02797069ce739cc7cd8f9c9cf733c413f8bd2916345e424b42cd9cf616d416683a12b4222c411292109cf7003c1664e799cf2119c23a8e7a9f2f063cab086dd24b93e1e026901d2ac24d1a7b7c0b9016e0f221c6c38d28d93dae03e94de801b1de43fb856309c6003423c4f63abc60922772c1f503ee477a206c40d248d2c661d68b189cf343142378e7888d711dc2358ee49eb71ad44e04f53aaaa55c27a7d25b2b751d2600a87489e9b02e405b83c91619) (q (ReplayFast.packedGroup 6 0x450402081571ee604140d181a7226a200c23181cb226e0fdc89e815b1d3e2964441875105a21fdca3491430d6a0b3489241cb890a44f20abc10503960102097cc490ce6311a082c0410576041495e9570820b055c7b982bb025e041402081571ee6072e7eb8d970395041608287fc82af069c33a9134825f40f489c913d0082200c231815b090a3a7c89b81570ff2192c7b987fb130a27c4929812f25cd055e0208803090a44dc26e815b1d3e450402d807f034e44d42318563227e055c0d189bf037313b401c91370036016c07280db03be2f2c992958d0ea219143c1884d0e620c1c89980cf075e07f4a3c908082af01044018485226e13740ad914100fe118c0dc87510fee298c32287312266055c85689d312e106e674f8a59130a27c49738f72834f0104401848b227904be0dc899e8083010489e40af89f6033a029ca590eae1e8c12040379d3e000644581e301c2205c40c80010eaa1e8c52c803704263dcc19b90d325ce4492020d13b1006118c0ab815b029242b474f903d008244dc2409135228204bc89f80af2102014c4c2412fa8261d5c3d180e10bba3b9c0d1847e815f364c3e94053a8261d4c3a88779003600e489b81df00b203840728d971b3201ec081814125ae1bfc02989af109a44fc26d84d5228644e445f8659081644cc1b380af0e7a08dc017812f08fd02be1fd83fd26ad014ea0987510ef24b5c3ac881b0072039418380af00a644cc7d685dd227e13dc766405381ca0ec41898bcb0346069c7b982ef2c0901060ab90ad029240f40ef815b1d3e016489d80e11006118c26b88750ac6158489f8a5500a6450400d8a95210201ec509878725c22aec89289d71ee6069c2638da70976010255dc0e51a7a0c348a188bf2265275e0ad89d694273a7c3aa8a12952b450474f80591006118c6c981fd22722a543aa8a591ee626144f881b925cd2a5600d84d701ca3ea418380cf09f6450c63c830f0976446c89294931ee529560ad8445092e200a23fc0e508fd284e52c8f73130a275e9d789f0937f055c8564803a27a0aec4538580857744f42a79135057644ec072813108ff4edc40142bb857644d423f913901ca04c49db84bf1ee511fe07284e92e6e145a15dc0e508fe26fc246854f05761ad44c249bf81ca11fc2a7851709de0aee8a0923b0cce191404e82ba933f050484047f98ff229624b8c6b52249255622c9136859b0b5416d911b059a434a0a9c153215923d66cb93d7130923c648b86bc91cb52ec54a486b829640f2307c4db09b2450c4b8913e81cb0394435860e91c312ec202913891a3195c84048a3829244f240ac4c52269090684484bb2102090489c40e59ee6039407489848c1f44e4307913b01761314b519134828f051c81e400180b2205c40a8755135e0004037486b8c1e3992411c4bb227120360d592cf1f69200e2628f728fa712dc89c476b829e40f23b0c46f22811cfe23a91408da312fc89a46cb83c6078489f873122651a360068149207919d625f91388c1f03dc89280f1221a3a7a2dfd0530b7d157e3808b9927721cd2267cd5b0e51130628c85a90c210ece00e8c6717ce0eb461242af8a3a048cad3407380e60aec66c82af17ca133c993424f849e130215dc3b3184613041cf8f6119fa0aec678871b1a0e1a542538897251e570a15dc6f109820ecc7c98c22838316cc8af4073838233f41d98c231cc633040398d030dde095c678851d1a0e48ac2de8cde80e70ecc611855f199e07047318cc107422a04683800f0e321a4c43f885705761b5c001860f0d0a02ec0398ad31936095498d42bb8382341c34983b31846398c660871910f2208431182bb050233c22afc1c10766308c7318cc10dba0aec34c86232c6633c20e0c1c10abe33c41d58cdf0a460ecc61183a10cea0e540b988e11a0d19d61d98c2307422c7a2afc3ab0766308c39f86488383157c67885b50766308c1d081c118ca093cad08b77115e340c13384cf26461c8410387c91d0255ea2afc1c118ca1c6c2af8d030d324c8c3908879040e1f2442a824f177e0d7c368862f057610847e38c9a8cab0d441b5455f8b6a0eccb4c8c228767157c0e08c6507662f941d682af09a1157e0e08c6517ca0eb457e855f19fa082c3e983d102e605e43f487ef19e21f0442592fd197633622afc24f0765134638e87210fba266412a922d27360ccc15689d487672ddc0e08c6517e6341a127cbe51a0e0ecc1cf8f611982093c1d584d10e6e1b8c36b8395088641440b98afd19e25bd4a478a3889a3337c1d9839f1ec2330428d8d070b7617349158cf08767093c0e08c6518460eb45f2424f849e157c66083b315fa341c5f281230e321a5499343b387660e7c2688a81163e1cc466788e48767308c38e8655074e16d492a8d03044a1a6444b872125de1f241d946558abe330457e86551845157e37885b30f2a308c2218afd19be157c4068cf08abf05e429187e30fb620e42888d0689a313442af8cc10de216cc3ca8c2315fa19d43df92fd023215c4a87973119e214c40bc819f213119d697787e302e605e47198cf08abf19d464d84d115fa093c29c81230caa308c2af86ef1b8e354c95e815902ba1b2c22d89548abf0e7c8288cf10a3a107c2af46758cea340c0e08c6526d60ccc001868d20a233c438d869924591a3654088028ceb2a0440184d115fa) (ReplayFast.packedGroup 6 0x7ac0a3913724c2492caa985830912420432b8e9e828f0004081913d0072051c74f8a1b217a0aec2f382371b690aee0a38e9f217a286c00081030072364c6da85b125d9051e0c1913b09ae079c89a83f700be00042dd8103215a038401c8feb007e127c6cc94132b1a1d443fb8783181e1bec0a385db1b26420403d80ff03ba06940c092410e76574c29183530c1a4a220a3c1832276079c89a94130eae1e8c26b805f0002040c85680e1010e00e47f580e5028e033c18382bb0ebe420215dc07b03ba06940d94001820642b40c1913b01c2079c89a913f03c617740f882110346286c74f8473000107c60f39135227a1e843aa94131d3e07c461c913683e3079c89a87a10eaa504c74f92df227e06d460741eb83ce44d42318465249644da0c1c103215a44f453c8040820703946cb81031ee6060c274931103e1060e0f39135227a021c072913b03d23a7c02c80dd28261d443c182bb059a44dc278840b2282052c81e81eb019e283c65381db03ea44fc84092cb2266136445283b5030507ae043913d227607a4166913709e226840a5903d03ce44d474f94130eaa032489d8e9f01ba01640728313226607ac355860f0f7a25d488d4313865e23c2166d13d10d6135c89e82bb03ce44d40f48e9f28261d443bc875501ba01640728479227e17bc6c98a0f21020c1c03d81e525c10aee01c8feb01fa21aa0f4c1612279040e89e81e70206058404381e8820701e489e80391fd6052c81e80fd1a6244fc0f680d90d0e0c1c15d91371b9e158c3b280d302050aee53c913c856311e42b187810ffe4eaa0f3c2bb1ee6036489e82b109d2122c0f342bb880a44f402782bb059a15d422042cd81ca4f7cb8989e72d46013c07292d909e60634b3542bb809e039496c93df080a4ad421d42378b3e499a0f9c0391fd607cc0fc88d1215906a602a849b0875036689e913b102a0364072848f0389036689d80d900723fac74f84c5226a08dc52c87510eb212ec3c1881b2272021c158913709ae141c2ed82bb227e364c68690810b0615740d490ac8577222c006886b21590ac6240924a846f44ec3dd8a191045079e0208ea7215906a601c8feb035203fc3a887530f061d740f3818083d300e47f5908103523a7c07f9135098a44ec89e8a79226e437c1fb8a5922821d443a987f70f061d7469d81e72286060435a858328b5079e01c8feb035203940f481e7227e44cc279893d122e08da12cd03d0086081c368816ba07a00e422c816b226e0a14528414181ca4e44add8a528087077c01c8feb01fa016c0d580d5007601fc0728d991f6a20343bd877d24a6176c3b987a1024e12fc29c91350092123421d95bb07ea44fc12c8740808344dc27480e51b2e05040208e9f09220a1428b913f05763dcc021809b0886286a020c141226e13a401c8feb01ca036c15887510eae1fdc3d18041034606ac7b981f19e864b62020c0e5059a44d48a081f122861ad43658313224a27b406f8040859b13a40728405091634b428b913f0bb63b62158c0db00723fac01a91370ec201ba0a0d137040e00e47f5908101fe06940ee82b11d3e00d406d81410f421e7c3aa878500de060416690de8283081c89b82b11d3e036c01c8feb006a42040ee81a509d213f424f80e50422176c28b8463091601bc32b91350ea21d5450187f70ef20cdc0a093ab207a08046e742b1a10213a401c80e509220a1428b913f0be60ac47b980431f464b6219bc0e513da13a401c8feb0f0e490419b91250f7a0c841bc433780723fac07f81dd0f0e06042c180e513da0c4c8a1833724c244da19bc1dd00f6017c2728d3c86270c8c197912501be44ca166c5830959037e06f9340858f03f42e342bb8bb60b1c15d90ac858f01e4271805f00723fac07281e301aa06ac9c18211060e1e844f6877d03f240f42b19692856300e47f5803b00f2138c02f85db01fe07a40d4913d0bf242b406a908922a64e0c3cf82d1060e1e140c092410b060ddc15884b5058e446a109d03d01fa11e20dac563034f1dac89e415b8d7e4d7c31b4153897610ec0278f72828f00e47f5820103ee07f481e90ad21020694773410382c23a7a029c7d32275012e25b913a808307ec8994039a27a00e40818041265644d2020c0411ee619d401c810324950106072804b276d00e608180392276014c89a854f00a644d402580e527ea5ce44708f728073040c0258039226a153c9284039808217e485685ed227e056c74f80db226e11a401c806f0d1a1d42081c57b0081014e23f804b9b2e01040298f7301ca012ca2040538082068c2ed8153226a084c74f8147215a040c89d81b501a629640298757227e1e8c76c4103820642040dd8153226a01042da913d0a9e122c0d34237a23635248924103828e42b41098e9f02a644d402085db21121e843aa877d14b2118c0da913d0082153c2f69739227e0524201903d226e040c23c41b58b6a180ca918ef30f75051e1098153226a068c02081b52102051c11b82bb8bf244f211bce9f0bb644ec11b9140848307943bc8783109a4b5ca3c8307076a0ddc1e49132846f0794069847714b212ec3a8875922721e0c40d8da70b061d8c26985068427056c89e41a7ab4210e20a9c1a701a603540a98e9e834f010489e88a3207a056c0d185db1d3e131489d85f9215a3b9c3d081578eaa041699291408083))) (q (ReplayFast.packedGroup 6 0x56a0b0cae5089a2b420abd6b1259a1ef20a9c6e50c6615620a3d30f21b904164fb90b1028e32c45da8cb30ce604120a3c14704aa055c0a94147828e2ed4ada86370c7632cc98786df254e31b49638cb9193d055e4fb90b082a732cc0a38bb50dfa5a7c1a8961d0f8a1efc43087cb06d60eac949869f2d6a31b465a867925e1052e25391ec828f051c65889e1196d051e65b809d196e029c12a949d176905061a388c9027f08b410d8df4820b28dc65a41039e663cea072d0b11311038662d8cff16de2fcc60c40dd8b9a08e4197873681b7287cae096ec81b320f479080d901b63c6414e911881b70a8c14f8e9881b3465c76982a121ed02966a8892c8147006c0438375003a46dc52784a7150d017e95c83bd033501663bb841c809741ac8ce4043849218da006c0bd03fa31ec0174001a27a010400680012272121424094b48083012c89d800d0086495c00c8041226a000489c80e51b2e12fc02c8f728097000489c804122e1010e0209135001a000489c84eb00950106006840324ae4b1c00684f72a61003600690ad006e052c89e4039871e59ca01bc0391fd640f407e8001227244dc26e800d215a365c01b913b008244d425f8f730086437c158913f09da17c491f8f8713e1014e01f93ab0ff61ffc929875901465a4a021c00d03d242b2020d03d006e44ec89b80431ee600348568041227a000489c800d215a122c2fc81410ec21fe2021d03d006e44ec00690ad21d656fc0e481c7227a122c75384ef289a199c8a095a1192500de0009139001a42b407284bb096e3dcc89a804f211a4f7c7fc81a30392420401b80dd008307a474f403783ca00e47f580fd226e00348568001227200dc3bd877d0f0a3ea40c083070b0e44fc0fb88f709f6450c1878315224a0bbc88d403789fa00e47f580fd000244e489b84dd00be0034856807f08f244fc89e81f702c23a7c3dd803500de23d41208750801b00e47f580e50082078c006913b01b203842ee8f73008644d49fa81a304221e843be8037226e014c1094037801a44ec06c8f73008644d407293f5009e026c1d38037000244e420181531e5a10f2029c00d226e014c08187ba80a7000489c83ff0eaa4b7c006913b01c200e47f58453014a58dc74f4037808644d401b913c8087000489c800d009500de231800d01b23dcc020913b0bba03840f180e5091e284c3d080530421003602081e3000244e401c8feb006e44d401f800d227a010c2318491090a3a7c89b80db00de03fe3aa8fa880b34e4496c901d21c1010e0068037226a000489c804109be078c03f80ff1ee604140218e9f00b2055c970410581b63f9207fc037226a000433a4043a27a000489c90011ee6053c12c400d81ca010c0068e9f020a02947fb9136814b06d4020400d814a00e47f58037226a00fc00091390082137c07f846300de1d440e5800d226d03fe01b91350e7e00dc0348307007244d4020820701ca03fc89b84eb272e009c067813f02cd03fe01c8feb007e02940378751000244e426f8445001b5634006903d01fe449435a8645228104fe000913903f222ac0f94043814a00dc89a80431d3e04fc39f8370827f00e47f58037226a00fc00091390082137c231806f0ea21fdc9d581cb226d0416248913c8087010c0d34103829e44f207fc0e5061a0c2418791332236450c042935c8087000489c8037226a00e47f580411f6a03fc74f80431ee6400401c8feb01fa000489c84df08c6121c158913681ff494c3ab80a5006e041489a4037806e48c474f914108de255201bc103227a03fc8408083027e07e401b80012272010426f81e300723fac0728059006a036c03787510eae1fdc3f98d370f460c1c10880cf09de13ac8a1913707fe192c53185bd0d4612a209fc04100723fac81e813f1d3e00d406d806f0ea200344aa413fa27a122c103816b06e103fe89e8041000244e401c8feb01fe161c32b855d1d3e1e1c3be814f207a11e44aa410380723fac0d181ab21d63dca029c1a327e9010689e913f0082040c029814701b204fc3dd4147a27e040c0728282827f40047b94053a27e040c072828300723fac89f81471d3e00d406d806f0ea21e0c3bc875500a6000489c8041226e137402f807f01b23dcc02781a5207a03f40ef813f109a060c0fe8203210244cc1da9240834b44fc02980d91ee6013c020913700723fac0a38e9f006a036c03787510eaa08040c181dd28ce42020c1c081000244e426e805f00fe039442683071576033c89284fb228631e4a49911a828f014c08180e50389014e072805309da040c28b9135000244e42f6804a8207040c23180012272010489b83ff09ba017c03f80391fd60394245848f22763a7c8a080e1006a01bc00d8a130ea21e1c3fb877908aa191445f913303c2274c4ba911b1a1e07f41009081207a03fc0d2924117961d3c09f410388c6000489c8041226e137402f807f00723fac072913500a613b42488e9f2282036cac69325003619143a886cb109a0c1c06781fd0402420481e81a50371014e89a800100a50106000913901ca3bcc89a804b09ee17b49994001a27a00047b980d914f200047b98103215a0364020913c806f053c74f4001820642b40f39135030644ec070800109e213cc89b913f03e211940f185dd0422068c50d8036800300040c1913b020642b489e80391fd6) (q (ReplayFast.packedGroup 6 0x367a02fc087043a01042be86e70c2e0054027863b04d60144309804d00be05c4900817d210a104c2b880370dde0aec15e83a90efe0bc4199808b235a026439b83ab24590aee10e808707360ace53a95e082e304340cf81671e8a0e741ba405f810e1bbc0b8404f802a1854020857102fa021c3779739009e017c0b8cb47241a31bc0e7405f808215f43098055014e013c30a817d0ae25ce400a90850c2e1b9c10e808702e242a490082bb00be067a0b8c0410afa184c02a80a7049e013c30a817d0ae25ce484284130c2e0874043817102ce043414585c9029505c602081618afa0dd20a5caff15da2b440b0867902950106020822f0dbe4a2c020822f006e05f400c861308ba021c2fe80170b6616d4300821d0566029c31d90eb2e7205a40b8810d06ea0aee854828b1f790ace0208037010e17f439380130c021434767821d00a205c44298374845f5acc31b404182fa00dc04385fd0b6616d43008ecf043a53d402086352a6a5bcc136925102d205c41178374850738c40f84041810e05f410e80370bfa16d42d994f50dbe185430b928b0c261174319907106e218047e4828b0082093c6448c9d094e3f0435a8f06845f531cb90935d1191010604e8911008108760be8037010e1bbc10e86370c761b9c36f80491d2a4f6210ec17d26be011c35f851500e907ce57f8ae515da56c4557417d806e021cb13417b852a384a09bcf6d1efe0a4c713404198e614f45674037806e01042e985d10ed21ae435f808d8a2a257201bca4903e604dc02080370b76021c37786830ba6093c11782830d5e257447180d1011a2d9c6798bf304ba0ce46088b4715da22d43d9927f06ca048c4f98cae811b1a0c12782bb0a465a743778e0b150a2a0c5bc825d06720b34ae9858b0942129418787c50f6a22d417282eb15fe12ec25f808d168e08740bd817d05650c3e12e80870dde0d94b148c25168e27cc68d42cd84ba1bbc41a883724fe1ed4b1488b5184a2d1c57f42bbad3a456c6668ce116ba382c30586d30d1254fcb454283826e07cc01b92670506456c1ba91b8850757fc2dd8037026e1a0c12782830c160c6c6448b670cf219445e942838d0657fc9d08037026e093c64e844d0cf247e2117cc6718aa28a462641f38082174c11786bf0d721abc4714137814e010400e81e30d0617442e9822f0d7e14544ae8d77255a033a020c0b3010a020c02094e10a8601668518904808304dcaff80410d06004c01281f3262e09b402c41f3808204dc35c95ff0d0616ec04381f3073e0a0a0f9c6ef057504de05e8041004a1a0c0598013006e16ec04386ef026e1cc413688c926b2110c00e8a81149e28c4543899d1a9a23ea020c0bd0166004c3779535114e179c32f856f0af21ca435b86bf29ea0f8c0f940378d3e00dc35b85ed2a6900de02080bf004a03043418289004e1a7caff92570046021404182cd039629d41df8375003a25a401b827f15010b3602092b7059a0c2608e9316859b010495b86830d3e57fc2dd80870dde0aec141c2f5014e009c06092570102020c5408a4f1462279411e899d0a4611347a5842a80b302fc0128289004e030492b80b3002601d40538a8114621b1c4f2404180820b32022c44d1d25010634f92b7050601144de850d0a2a174c99a95ff0d06093c9d0837500b20102022d2b70dde1a7c1a195ff010e0b3445485ed0bd208049e48044859b1a7c35b4283abfe0a0a15dcf170e510a0e141801c8563583c35b42838686029c9af80870dde1adc78b88a90bda4f24a4d422f8ba2174c420421d984a302c41f8c1084270f4c92441f9977259fc5a6415597fe32745a180978c162b1a043c0870dde025c2fc85f50d7e4c640aa928d05ea1ca20aac0970bf21afc2fa85ef0dde478a04bc0870dde025c2f885eb142a1afc9eb872905ea4c5a04bc6ef0426143c2fb8fc9012e08740aa81f5089e08bc525832f03f22d1c1e442599332264a0fcc6ef089e0eac043936903f2095410382590f2a1a0c14182b1047a281c4ce42b180361bdca1f428392de233494389aa84b30074120c01b125a23ec5438a3f149d08be10985f70dde08740aa844f010e3b3c35c82f528e9087637792368427001435b42119cbe30920aac231043a089439385fb0a1e025c04381550d7215ac17a92d11e61055639385fb0a1e055476780870d6a4d242df898482ab1cdc0aa821d07ca021c39385fb0a1e3f3c76786e10dbe168c71486350422015435c843b004e25720fcc1f90bf254d2108c6e30ad60bd496693cf231a08946d683a883f354d42fa85ef0d7e03cc35b80870dde4e148f181f385ea4f12043c0870afa5122052c3a92b41021e052821d045e021c2dd85cd0d6e04deada869f12ba029c1278a87149e28a45184087814a089405394470e6e1ccc9e88ecb000a004c0138081010e15ec2b8843b026d029610e822f044a17e42f885f7288e029c28687370e662d1449786b523aa020400d80a4812f3e347e4809683e32b445ff9287191107ae1de956c83d3463431b41e78bea17ac00241e58c8a45420f1c2452401077657f8af9146e2aba0e5ca0d0735071e6148d808373227c64841b5831e16c43ca88490dba000c7f390930c9217843988edb0d75069e33c8b9a820f1ccc08386e10955069606580bb01821ee20c1c99108d6472c2378ee8830309fc000416ba462) (ReplayFast.packedGroup 6 0x20a415d8bd7075a315a15dc2bb2b2a0eb45e042cd859a100c22c9178859b105c1d5802b053e0dd4b89828b139a5ad48ef81050b760b345eb8cfb19a20d4438c86ff24d6146c41390230f9218149a242cd85760b3437e8351075a4c5405a839f061e334c56f87190c1604ec6629022861f41dc2268067191e0b963058b4e859b2f049a98ec885772e5c6168cb918890a7eb89828b000200744538239a69e2f6a015d713036e1a841b98239068e4eb40154191802a13bc1a383a3119206448048e2e836f5c846ea84ef113a5044046402b836e26dc01541b7ae42375427794c7130100ae6ea83472e42475413584ef2e26531c1d195790a862b0c194802b019e06dc10d95a1119216e463e8a4120bd08e6b898347298e35bcabc808d26c6270a119d0a1016906ee2a5843883334c3c757418d9c96396c14f82991c8e39d472441898d2a1a3a0a3c673028d05f639388ec82df1bec33c93f682c3483c79e40bbaa863ec205ac17d182a02ecb5a80b4820f095452240b582c2041c0b780b5182905be5fb86790c7a05bc5fb8c05141611348fa91b102ca3c0c9878fcb170a43f4b0e416f831209540c6810702de0e9cb86863b1f3653d20c4c16f020a2ad40918188831b097458e418982de04145fb841f02de04149ad94da82fb261c858416f939a058660c8bf70d02041c5c286f90e12221c3e08086820f2fdc6098b8501bb108434c867f04c618c49ed40bb8176007460c40bb983219dc5c280bb1e162c7205dcc19170a09fc37c8677296e5b6c1d58987028102d69b0951d01f21204201832d2b6902361d1834725ba3752043c8092c39013e55b804f097634fc71e405b899216b402d909f02de543c083952d0376130c0c4819301ba1b5c0be405b80b6041ca968f570119018e58a8af11669016e01b85cd0e7202d411c86e1131e07ec0b78107033255ec1e4832b060e51dc0c680630af6543ca3294670b5a168c4d08b992a5a176c2c180c504663f141d3801d00e6280424f84fd2ae20f9c13880870576139c166816100b6035474580bb22fd0b3685d8e8b1eb90aee8778b72846708e4370898f0b5a06f4a394199820e173439c82390dc2263c0fd8233033200ac2d685cd0dc2168ca9681bb095d08ce2e68b9902de041c39c80b504721b844c781fb28ce16b42d1952d078a27b407895e0843333dc57241bb8b9a16b427484ef119d05be0b785ad0b9a42dc083952d037608e427780dd098506eea9680630b9a16b437085a3037655c206ec1070b9a1cdc06e8218837715c495e416f8b5a05bc370898f037651ca112cdf308d237a20b7c1072a5a08e427780dd0b9a1cdc2d690b702de08660fd880e82df041ca96823909de130a01fc03b007e386a083c10702de041c7ab86ad1d9505be0fa80b50b9a16b411c86e10b46263c19e83c9019a0cf4112816e820f3d5c2e685ad0e6e1ce437086ad0d5e168c4c78219067a05ba05dc1ed09c6158c51785c4816b3d5c2e680bb016a087c4be82332e5a033a05ad52d0a2a018c2b88f57017617344e785ad0dae235ca9680b502f902ee15d85cd016a16b406680bb019608c4a9684e909de041c3b642bb8b9a02d42d683a32b420aec46b82cd0b460b9406584e909ea0664a968739005200547fc83e12ce6002417f42f1813a01ca172c8d71eae0b92175d0cb218e11a474142e58b5a173405a82bb059a168c1d184af0056066432e80b710a6173a166c6e10a6a325439b42bb8b9a16b44c782af8b4e1b3429981b68507175427a85a084db098c676424f84ce266210ec6ad12ba175c4e74215845e485a0bec5cd0a1a130c10a89970b9a54c4287857d02f9085610a93e082fb00dc649817d24b209bc5228c291ab105f621c801d06ea37620b0cfa11f4a19347bb4087a29a47ac32691dc806f021c01b85ad14da058401b85ad02e217342d14161ab5a05820b8c52d14fd058601b85ad010e29ecab885fe8297259400e410da5060d9204cc123277d017e66e84a71991013e80b901308ee38ea020caff094e2bb201bc17d008200dc2b886df0c6a5bcc11782af006e1b7c31a80410ae205f4117843b0c6e1bbc02786b91de21ca417a92c4809f00dc38280410ae205f401b86df0c6e18d4934822f0876013c00e84032de60954a2586e30afa087404386ef0e5a093c13684431c7e052c0b3810d0f5a18949a385690505013e043805e806f05f40208571009e18d411796f302e200da02fd593258900de0208161006e1cdc0278635008215c40be822f087618dc53f817d24d2087404386ef00be38fc0b391d10dd5017e3778b471351013e020857102fa185c02794f500be16d492a826c80bf185c0be8041009e087402f8087013204340b382af82c205c62b894f50dde09b498483a30efd017e020857102fa013ca7a8617010e057402f817d009e184c8428413003a01040ae81190ae205f4a7a82550afa184491a8caf1986300425391a8813301042b8817d009e53d437786e727b2184c84286050afa08740438099003a5afc1278a2d02e231d46448ad1055e2eba0b8cdf904763bb45578ae5083e0d445a7411792f6231a04cc6e729ea185c30a8a7f013200bc72b89048133045c0a8805fab2609b2027c05f009e18ec0288013009a00dc39b821d006e021c04c83d718ee0f640b3851526ba1ae204cc04108261bbc3bf82f107ba))))) (q (q (q (ReplayFast.packedGroup 6 0x45604981150dda06f40df8728822b1c0403f807900fa09dc7c1409380fe01e403e809308d60b0c08a82cd1f0631748ef88b327f200a416742cdad9a045423580930dda0b344e2870123be0cb428f42cd822a0b0c23595a917310456161846b012601ec03c807d022a07f41018c5d1e8256a4949411588d60b0c049852b0e021bb462e92c128da045401486eb0bb201e403f807d1f06033427d84f70c360b3411442c3812601e403f83d700fa3e0c1618c5d0072061c2358b0c859b3e9c1448f7a812711ac04982cd256a01ec03e82ef063240ac4c1431980f601fcb1f42ef80f601f48158978859b024c03d807f059a262c51d8f0d0fb64ad441c93fd13f90b3604982cd2e261c0403d807f00fa5b3c200908e81270b341bb870101260e9c16886ed014202a403b807b00fe01f40da83e12d9e4c44847907305de424434283c70632425a166c1bf2899031e2da944d0932143c2be94090742031c1dd847926c20b321ddc07b00fe243c4818f0d0fb620e49fe805b12250b361d0897312fe01ec03c8229141211347d581bd213500fe166803f0afa1042115c03713f900fe166847f150a0b34a0b886d07f224ac115803f14210cde9fe8831286908ae11588f900f601e43cb943484572a142408337059a16d411583a5091229c4a0b886f0fba3c344cd83bd077649641a386dd11fe548c39886ba891300dc166448192562a1416683f908ff00dc53843f980f201f4a0b8a771d6d0cde166822b11920cdc4cd82cd1d220ccc11583a500ee01ec03f807900fa24ac12e82e31ae21ebc369834f251e0e5495c8649030e0c745268b4b09fe164219bcf0d0fae49fc19b962912550cde166822b11910b3603d807f00f20b3419b83f9149a11fc50893fd106a20ec93f87990902266c1df8967286a23e4b3f8d631255120603f807b059a0cdc1fc8a4d08fe28449fe883b0fba3c3223fc2cd066e0fe4526807b00fe01e415b88f908fe39542918a2e88ff0cdc16683f9149a01fc103847f241628ba23fc2cd066e0fe441a883b24fe1f74786899b077e259cb3f88c9125511de5328f0c87f3104403b83730afe15dc1fc8a17138e27bc3f289831e1a1f5c4108a5a87f301dc1b984110afe15dc1b0883b0fba3c343f28361106a20b44bc897f12e616f4aca94d304510d8603d807f27fa482c4f44337859a297c51a8a1d0a4601dc03d807f0b1e20ec3ee8f0d174202d2166c07b00f20d84166899b1e1a1f643ed88110f2e0fe447c94350362284408c93dd066e1bc42d7925912550cde20b807f066d0fe6166899b1e1a1f6443283f908e329c4a0b8a8487f30e941db42cd873a0efc2ce8a2f08e223e40c78849144e0fe41cb87351a1e0b3481b447180f601e48fe8a1102465764a1a436186c211dc240847f08f21c04389807b00f225e40919435252a11c223fc70108fd12063808479118a11fe1b98b4888f33c341a987f50fad11de376916486c31c04376807722ca0d8423b88ba86c34aec03d807908f206c41b0879288f31c0403b8123121e11de1b983a312990d86410927f29ca0d84369853f128511c63808373169225e4a2e897e88d716c4a264227842e089a22bc3c3068e179222ac62500822b4457985032369114e98f8304888f47ec7dc84bb23fd11160c0896888570dd46cf40a58b720292070c89f01c110765a88c03012e330a209c81d104e4a3c3e48589182258a45b3415582aa01ca205c61308ad096679f801b014e095438586f504b1085e10b8d54815f07dc057417ba3ea455414d8efe826f04dc0bd8e1105363d9a0bdc2a102f51016125831f05f9100e37687010819017602e8a6e87ff3594963847087fb01549cc43fb802a006425791ba87ef420c18f83ea87eb245c5944295a9da0a541498ebe87cb177c74e43e186821abc35c43d7a89a0cf42d8926687735b3425743b59a020ea21d8c60727b6098c33994f2875f5a04b15438f8c3e098c1379110871b048c0e9c26306ca36cc0e987c6836f5c4c01b81b686f3511493542eb9cf20baa1b5c12322de107cab440df83c2037a1b3c05d1ed50d5e3388806866f1a74b0a403f8de21fc201ac035007d0cbe9b88a2c865b07ec1c6432b86ae4cba18ac15d19590c4e3868174861f1bbc5ab42dd8e4e2252166c22b13d50aee04e8662853f1a54223427d816e20ba0ffc2db05ba59e20d9c009033500aeb5a802b01f35474ada80f908060cb2015c02b053e0dd450582cd036627345eb8cd10dfe00ac52b81050a361c04a9a91df1cda05740fd827d0c7618d413581ff0d2109f608280b50e3a4d6c37784171352408c302912e836700ac14f837514160b3415d8313020a06cc37d86fd178106ce05a830f14160a7cb89828b03661c745cc869f04fa1b3c7f083b884fb19e43a641b3816a0c3c38e895312ae2f049a986790a3647dc8ac91f51fc209f40a8816502ba058c42f90332b161f848658bd90246193c0d9431380560a7c4e68374859b02d415d802b053e0dd4166830f974e0dc46468c8f0dfa125430587cd0f82218c97c851b04aa48bc08242cd80560a7c1ba830f05765c4c145953502ca0b32187c731040651dc35c42cd83064a4c35a8ec2857700ac14f83752e260a2c37783ab059a18ec31a825504d61b9c36f861525164a9c6fb81510aee057408291df0b760034586887b123e02d456492f90f7e) (ReplayFast.packedGroup 6 0x70636b91ee837f47f409f83ef0dae0ccc46486f3013a12e412a826f231a3ebcab08f2b0e1222343d4818902d201a415541898dc2519c694413f818e58bc1f4813e818f58bc37083ed07d603cc063818906863ebc0df87390b561ab465341898e0a0fdc00087010312363c13784b904fe01ca0dfc5d51275062606386d722ca06220c7c07317c221c45c64189818e1c141fb800107d60fb4380818917c22f2413191fd037d062602d80f3040e1c144f0818917862f745548fef0cee14f42dd8bb70e7208341418323194d031e1f583ed2c5e27d4063418999ea09fc5ea40c7818e16ec39c962f0d5a49f20a5c0731cf608e42de8114818f1c1438083f70002031c1f682071b1e1bcc0a5818904fe2c5412e81bf031e09bc87f923f0e562a6473f41bf977a06c411184f8836345cc1b2418f8e02031c1f6870507ee363c58a86f3040e052c0008e7b0a46567c557808f2a7605cc0bc90a31719031e1f682070e0a363c379870102963fbc1f682070e0a0fdc6c786f30e02052c0c4800104fe27840638bd483131c04382807313c206245eb827b179d0626382870100e61b7c1a8818916d659fc6af87c7191a209467a8a5d0c6a041420b94d6831309ec38b8b6282970fdc0a5817d80e62d6438b8bc48297000408a827f2bae2f0208ac1811791031e00087050dbe18d40638a9903ca1cac05640c7a47e4dfc056d1c10c8e46ba055cffb1f9e02ac214895d043a49f42eb817c81571ce42ea85d719450286b54841b073a3e12049c4ed1e3d01fe01b874480fb5b24270407b953658a43df92ef07062bfa03ccc89193a13346484077889611441b8403f84aa18dc36f861728920a2c38a920102ca0a52003c007007e0f2c00e403f807e001c03b90b125fe08a201fc03f110e024c05587b100f201f403d8dfb00fe2474b7d825d05d101fe43387b100f201f4a0b8eb7124d01ee3ea879100f62784003407b800e01dc03d807f00f201f405089fd286a239c2d8818f2a6634ac84986dd1ada35ac27986491e0a052c17991168157221c4198867000e278403d807d147629a428886cf03110286786898a8127024c05080ab015a031c00380a7006e0454179808c822b1bbca9981af022a31720d7c59506790456003809d0dde54cc03f80790b363eca063c007013a029c03b807b00f23fec561937b032e3d42056c347006e30aa055c887000e029c12a88330f8201ec03f961d129e56f42c740a9806e16e2050c0071fd202840f180a68143001c04e807f00fa45da049c8870faa3c343e08007010e24c201fc007148a09540038ad5126d001e003803f126e06bc483807900fa59fc12e87c50f6a23a2003c1af012623f40d780930382001c48c940d0f2649fc08a961d14724f6c12a890f245e2472003c093035e045405080ad015202ac01b891d0afa23f49b0835104524f6c131867304fe1bf430387c50f7e215c3d488610f9657dc31682a90ca60dbc38f8469000e15842b3409384ba0ce40e0809300f601e403e82e30f661edc93f8797281a06fc103943503620d944ab89430232543c06341bf8f6a1fb498541b186a201e403e833904ba35c20d7c115139a06c40d781bf007e08ac4f7810513460d84418940c845701ec03c943504561e4c4a7927f147108ae03d807f00f20cda0d8c1bf012601ec03f88df11aa1c6c9fe8835107249fc1668898835f045438081bf0dda024c03b807b00fe01e411585b30ade1e545a285bb036220ec2c688df13063c3423b87db02321e5c0d78207018d06c611581150dda16cc3ca81bf01261e643ee8f0d00f601e446281af0362081c167422b80f601fc11587930f1e49fc94782ef037e024c46f89ef024653944a7422b837e024c03d80790456237ca1a89ee8457024c03d807f0456235446093fd106a49fc9ed82c2845701ec03f822b05df4ff42c7852313d108ae41a927f05de250c9ed822a85df01ec03c9434859f046406342c3806e239a0dfc1bf007e01ec03c81c1059e0b0c4b6839f23fa268ca1a812324050b0e0e082ef022a503410587990f2e213c3f783d107560b0a177c11500b60b3c0e0807b00f20bbc3e38797286a041497b81b085df016ca728a3925ee0412167c05b12ae04540df86ed059e16bc3ca8930859f070401f8937128650340918793104251744a441c1812601dc858807f00fa08a4a9e88f2837f024c38e81bf1e1a1f5c3ee927f0382235439082cd9182587446c82551042146ca51926b0c0a188420b863911cd070623b811925c604520dfc115037e4bdc23b41bf838201ec03c805b037e04120e0c1c1022a01ec03e940d0f1e4bbc1c083ab281a1e6442782c3a65a477a0e0c115012600fc03d807911963c343ed8797286a06c497b89a2837f2ce47864115812623e401f89b9022a297ca068799150a1c64b004115822a016c5264115812623e403d80790b0606fc41d8799036206bc08c8207018e50d450840c78b6627cc2b881c12e6243ac25685fd1ffe3172049c093018e04543d7885d006e11c208ac093022a24ac063803f137201e401b951114e106fe03d807f145e148c2c740c78126259c04980c71256045604981a3047a01ec03f807d150a461c53886951f320edc52640c7807e024c4dc8d69024a266a049c0c70126003c3768701022a5b3448084ae822b024c380807b00fe01f408a8277211d)) (q (ReplayFast.packedGroup 6 0x7ca0a1c34b0d7e03c42a8854f240e050a1b7c0cf12ba0af632d86b68257036c01b805904be10c421b86ef0e6a1cdc35685d904021fac31b86170d2204ac00640598106016214ac265016603048738d771ae509966fe86b90d7e1abc9c7425f886600dc37786e502e214c42a384070a8a56840b5825f07b635ca12fcef502d2481c5108736842757f41ec8fae83e310c44fd85af1f1e3f9c08996a31d51036e15b86ef01b616bc29693dd2a663e441e986a682a701443f5411da29e18a475740db8c7618d4372861710e6155c2bb8153023a099431d803704be1ab46bb8ffb06c24fa410989052d5e0f0c9c78635056e5474078861710e62104302895b04aa390437780db0e622b6434f81f1057a027459981f284cb00dc1b0811d0d5a4fa4109890502a60f0c42086be82a7097c01b8737023a0adc13286b51e9e0a5431d863502a6185c4394265806e0d849f4811d0d5a084c4828d6f006e0d84a8e825f0e6e496c08e86ad27d2084c482869f0dde521c132863b04aa4634962863501161b943f385570aee0af60aa832f056b02741b74265a69218ea12fc6df0c69084e9a686e304bd047601b836127d204741df874a83e30eac19782bd06da01cc0f88265089a0ad410983811dde3bec70e4381889a0e0414b8f7916dd084e8bf8f89097e460a08ec6350dbe1ccc10987350786047401b8361056e496c3428c7d07ba1e6c6cf42b5982233cc73d8b67056a447a132cae522b609921c0c44d0b7a3c048c4829722ad0dbe15e836da14235e48c24361819203341e086af2a090d0e6ea89772e41096e377825a867b2a6c55c900315fd0cde93496f306b901763c68fb6800f001c02e4335800e1d92058c00701610cb631b95b50c2e0a2a18cc11500e50bbe72c8404854b09748c942658346333431e83c3077e420c5e4819d18b2302a0b0ca7502cd046e73b96728017187c0db846302c2046c137800b04c60a92005c7010dda0484190826500162734af18788854b046c95f8161262e06dc33f82a5114e3d6c380928b06320e3a152c1b708c6141208dc1b7054a19c408d92bf02c2098c177885b0f920cb4596967f17290cb60b08263036e0a94338811b0c3e09bc87a84630a0a4444226833916a50a9608d82a5257e058430f8c5116c6099c137833921e90a9633f81b682371c04945811b2a621aa432f86bc82370a9408d432b8d36099ca79961c823706dc33f816104c60cac1e3811b05dd0cae0db867f02c2098c30f826f1dca4afc2318505214e43d48889105079a31442268c428633444c0b2846d1d2d0bbeadb8cef1cd22d92174c3c311910b8e0fd81fd23bd099638095310d52258a0b0c1b702c20a9413182e304ca0f1c1cf885b23be1f24b488f8485c7098c132811ba9e2046a0b0c2e302c20ba44a88a37148d0ba6171920f1e760b8e0db861f139a0b6e23182db14925a6a16dc46308721bb45248f3505aa02cc07b80f501e203ac8589043161a41c4453815d06e60f243ca85b9219251940e742d58a2e56ec70f42658d32108481a826519dd0b3e4ee89c0859b2f3c57488b919550a9e33c82a6854b12cca9841b7854a06dc06296b504a7094c67642cba61a55ba0bbcce702ee3152129ca4f216201cc67986932d7e21fc42b8c8a836f06dc12989c9191242c4a9a8c850aee321c6358ba506e20d4428d86951ed10b0e34b835318bd094e01b840b261e5ad4039837503022f4a10ad71304a641341a086b8836f06dc0c882ab120a0aac2148ffb1aee08546528217066652145b38cf32006304210acd6f058600dc155840b042a181495382c780e62bb46668c11195e184437d81231396207462942158dde085431b42c38dbe1c0431b8a5d15da2f4c6668255151a32ba155c429006e1bbca99800f0b72097c36f8a5c836f00dc37789c9191242c438089bd190a1a7c0db8c871676025c5fa83bf073a003c851832b2d510a961528283014e095456a8ba4855314dc3778f6312810a9600e8283032229140f18255013a257c9a6870f110e1f0408d429588523fec0c88d770e4e16e41f78a5d0dbe35ca0c8c4291ff60db4a6397211baa5c4c4c0819115850a0e4f0809d148a0954a4e8bcc84f72f340c08ce88237587408d422b84560b5c16d8dae845735f416a8d7e8203040414b82a322cd040676f9194812306ac3ad8771012245ec39087c904560404b45422b875e049a0e0c00703be03f47da87650ef61df43ae87a101220cd410741bf84c634120afd16b22ba137c0af41a9833635d4063415fa2d6411485c91591fea458c0f685dd058d051e6798aff184a38dc670413f8246047ca2e8b8d271a209a086d04502a2459a063c701018e58bc36f86d7027e23241f78333069608a439c872912ba16c40a385af02a208140b98195021a095425c86371851043638086f300f6027438488870f825874850810c80f728940af87c50f6a22d403d8ab8828f04fc46486d707de0d2c382962f04521ce439485b10d6a257434f8343018e0c7c19987010dbe1b8c0df80730382051c562825504de4b1495c8635143e06a4034822b0f4e0a9413f8b1517ce2e345638641055508ae3e0815fac3a13e41b241478dbe18dc39c86ad0e021c1437088af028e08142d5814d13425a8c24e815e828f1c04614870500e6519c0ca82cb031e438c13f8147132908a62ea85d71081) (q (ReplayFast.packedGroup 6 0x10c01b86bf0d6e125c04583330d3e46b41b88067029a1cdc2d593b3075607ec4208111022a2e3c5d38599154105368d686b70d3e084c1fa8333045204a412b81cf02e60382094c11100ce04545828e4d1541045613f80e38df60d44b0e87c50f7e21843e580e282232eac5668c71191a527c61840e1815604440708b3f20062fea088cb2720062fa2070c06701c22df44f18b1681c34cf45f98b0481572ff45d68c99267a30ca050c0a10c6a1b7c08840a1a4624c6435f86b701de22f4356834d1aee58bc05080e101560f8c06340e1a19a48c498c86bf01de0d3405086df0c6e078c9a682550d6e1cac3568d772c5e27fc10d88bd217a5af4231869f0666105c02189d901c2017401b81b7022a05341028173025201cc308813302b23384b7b8cc282b3182c16c413399fe2dbc74480b4825302742234115a19a48c498c86bf01de0d3405086df0c6e078c9a6804303d21adc3568d772c5e27fc10d90bd0666276407087672322067c31285c10679028691886bf26321adc35680ef069a35dcb1789ff117a120c217869f00920ccc4ec90cd0172017402180370e6e087410080a1025a18dc053970d001a1a4403981590252045419e813f083904b68c682a882231bbc31d86350dca3d1a070c0370b02123c03896650c75036e0b2928a81b30ac435c40b9a0a60174145409fa0a639f202ec1c32161012eb5a8375003a010c987807300ba012c37086e30dbe18d4117863703d24dfc0f1818903ca1cac2d593b30b464764393926307261972025d6b5003a4c3c1ba8073088a045402e969d00861cd439b869f0d5e175c79986bf02b627fc2158417085e10d49bf804b013e2bac1d98e012da612f204fc7370e6a1abc2eb8f33142a010c01b800f06b2027c0b3825b23b2399a04fd467028a04440148b2480bb4c3c00e803700860dd4039844500ba02e405b93ad1ede4a344ff800f13e24634795816080bb0dd402194750d721afc398895d13b64d7483381fb0b4e16ac2d886e523223baa01ec043006e1bbc53f8581007a029c04e918d12be09243f591fb10ee01348f384bf1f7100f601b80590086160453f90b11e221bbcb4e809f0e6a1cdc357895d0b76017435f815b13fe348c6b28c7506e2324428d889f007a52ba02ec7370b765a7427e889d01e2017403381b880bb1cdc2dd969d0b0241c402e825715d6038204fd69d00b216041d5809f0172036435c86bf0e6213f444e80f12766036c838805da4d2051402e40db98ea0dc461a8c9104f22b4206cc3332c1e27fc6918d65245a30d204fd4752af1016605b92cd2af1010e021833b29a235bc021c13301b6016401b86ef2e3655e405980d90a5a47f400893dd086e027c3488043005d036609986bf006e55e407886b90d521a7c06d86ef025a18dc37280d8825b04cc35f80372af203c406d816d00b21bbc8c6895f025a18cc8908549163504b6099895f231a016406d80370d7e3d3cabc80b7016618d43728617025a1a44b28819b0e4e582c736413381b600dcb8d8213026659b42199247028615d424941438d6a03dc39a873304060c8463e90e70bb104ce099814301b6016498b8011ae362b2c30b8010826704c409940118c6e004431a41338482056c09981ce82b74ebc07493df0c7504ce01b80db02da084cb8d84af19964c6412081ef03e2050c796815b081e06840998167117a595a0adc5b70a5a16a418881bd13fe5c5a0a1c05902da5c6c06d8213095e09040f881430b5e14b48fe85a927ba027c1d48387086e5a841874143806e036c1098ccb0d6e1aa40b6971b095e495c12081ef03aa096403981f10d3e050cb8d80db042612bc01b8ccb03aa096435b931908aa15a456c935f02b627fc31d861724f2248429d4259813a4f320f8c08121ce24a40f89229014d090601b80db0426332c35b86a902da01641fa90e712523824207825912c108669af88bd0c75084e35682bc83e3020c0e7824083df01641ba816d81b6411a0aac37500e60454000823902aa113413f8bae82ab373482784cb08462eba06dc70500b2007436f8a5d006e5c6c31b845d01b604aa0a1c371193a182c03c412b8e0a1c0403983751cb20794000872b024f052c05640db8dbe2974382971b08ba18dc11786350e02016400e807321ce47f404f802f04860dd4b0b8b7103c9027e0f783b480b30adc06d8433086204ac37086e30dbe18dc0f1934d013e01642d791fd13f6084c8c68ea8813f18dc01b935f1212056a02cc12b0dbe18dc382803706c2528415b80db0dc6078c9a6825508664b1c38086f30dc210dc04f86ef231a067c15a80590d6e1a7c395815507fe15a42a78151024d016615b82b500e6067c1b08059258e5a6c7a78145028615442a7816d03ca25dc722416d80e60adc90393c90e721a7c4c68ea502aa113410c41439e9e050c093855502d226cc1ef8e2c824f4b1cb3583cb0a72152c0b19207279255e4068831514fa23bc4c6878b0076083c3d0879d0eea049c80680fd204e409482b8366828705b40b3854b113a113c716412b81b6097c15b84310dde0164858812b0b5e47f44fd8fe72a66084c7548193108207c41f880290d7218cc3578289128904ae09583bf0dde036c21b825f006e10cc14a805921620d8409583c306de050c1a586bf01e21ae434f82b715b2027c3f58d410c6e029c30287130b92) (ReplayFast.packedGroup 6 0x34c0378b7f1602588c5c040d3978e2eb49428bba80df0d4c5f9806e814b2e245888bf317c501ee069938101b201ec052809a80f70eb403d40d9967e32645f98bfa81a70d440698cb900ce036404d82e517e103661d6933d1d4242bc32b8fec81a70dc433c82a71632452204bc0d3012e2cc491e8c6317da400c74d82a32245025e1a88bef01b22fac59580971895036665c8c3305ca309a069cb8f034e2e6cab38b9281234a4c34f8091016a2e6c5818b7b012e2e7205ac27f06a231245988c3d08f65a2a048d1df0b76024404d80b516fe2e245be9285170102d638c827f014b4fb4590409b97fa2e2c6048cb9184102468ef85bb0122026c19c825d2c521efc41492d3175a2f8c5e395951775026e5a08b5b16ea32e4589409186a61c745f9806f04fe0eb459f807b9f863b0c167818280df2c1c7c082e51611018e00e837500e63b5400083b300c609fc5cf8bf3171901360268033003a007c866805d008600dc377918d258a18cc204812b15321182026c033014202e401b86370dbe1cd439b86af24b60d3441e4033a57e013400f841700ba010c01b86ef012210a47fd8d772c5e00cc24593190d7e1adc06783330d3e0294037809d00e6107404d817303fa1cdc36f863704aa01ec0999165036e4a440eb85bd22b5026e00f80910066122c35b869f008610a47fd8d772c5e4c6406780a500ba01bc04e8073083a086c0ed86bf066610d404d96bd26fe10bc02683cb082e028405c80df036e1844140881d104e4a3c3e480b501b2081205ac15102921d9c312833c80df02442148ffb1aee58bc00f803309164c6406780a5008600dc10d86b70d3e1afcb5e805d26fe013420b80a1017201bc039841d016a034c06fd067043a175c0c4820481a700dc02e80b90142007c20b804d012210a49bf8ffb1aee5af4019804309161afcb179319019e01bc35b869f00e6029420e80b50436076c21a809b085e0f2c0db861105022074413928f0f92034c06cc5bb0e56104c2c5812d042205e449281372c52098471c40d3840a0544000814b238102d6039821b02e6519c0fe8737146605741f1815f018e08e413f81b72dee2f22052c2ab032a428a037c01f012200cc24586b70d3e017419790cd0e12029c446825503c621849a6836d0d924e044e8867c806702447fd8429003e10d404d96bd00ba4dfc02680a101723f7c6bb8033013a01cc0bd86430c8e45a475586b5020100ceb17817b1e26459c8eb91fb1f72040418b803301a6210403781db01fd0246021804d014202e402e80371b620dc42c0817b0122019c04e807316862ebc323863f0c8609740714091803e028405c80430121013695f805d003e028405c8043006e118c2c08463009a02469619114809b027433c8072807b084c067895d0d720c8439a401f80ba18ec96286350dbe491ca68918d0d22013437786e502a6084c05080b9008600dc01e801f08c641c404585812d36332c44e88a706e6430405a83151d4a11344d382cd15de148457d401f807a18eca688635231a1a4402686ef0dca1b7c0a9821303c6433402180370122037c052801f0e6e36b40fe839a803f18d436f8043007a00dc04882130dde18ec372815329a24634348804d01be02945b4860504aa028405c805d078e007c79980aa803f18eca6880910c6a1b7c021803d006e084c37786e502a64634348804d01be02945b480e100ba036486686171e8a0e1434f96bd258a491c3028255014202e435f849706660dc40ac81111d1a2ec47ac801e81c303649468a4b0d7d037e00780d51a96234a06ac7371ae634e2048c03d0c76534431a918d0d22013437786e50dbe054c0f190cd006e4d34048826501aa0e9486081cf1f8a2b0206ac0910c7600dca6886350dbe099401e805d231a1a4402686ef0dca054c109860504aa028405c80430b7202acad086bf07b20f8c7608736812300dc01e8361219a18ec0f1934d079606dc31a86df04265af4a68918d0d22013401886ef0dca054c30292c504aa028405c805d1162144c79989cf1aee024c0ed81f704021cd40e7869f0d6a22840488ab1154a2a3c8248ae281231c6c477898d0f1603541078da90f4206343be88812b62045457d403d80ba18ec96286350dbe491ca68918d0d22013437786e502a6084c30281e304aa028486680b9008600dc0a6803d269a45941fd80910156144c10e8b0e8157332c44e83710d72228434f81588123118c8388ccb0b020dcc16e403d829a13f431a86df04265af402e863b258a491ca68918d0d22013401886ef0dca054c3028255014202e401b804b00b200f428b8ccb113a0514453928b137a394c34f80ab012202d418a8ea5089a2aac57d8a97228e24e205ac31501632a9455e8a8f054e2b82048c2eb0c6a034401b863b29a24634348804d0dca095437781a304ae4ecc0e78f6f0b7605cc36180910f9e3a9406f80b5079a02c42258c48816b0f9405a8e0e81bf30245e38c4b267a337205ac6971d12227c05a40918c76534431a918d0d220134018800783c23a94477898d089a11249c080b107ca001c04840b183c20c3406f87a3016102ae1b891ad11de2634450878b02b2095c0e78f6f02e63b0c07080ab03c20f3476b82a517d105660338aa1022a2b320a6c6350dbe084cb5e805d0c764b1492394d1231a1a4402686ef0dca054c30282550142)))) (q (q (ReplayFast.packedGroup 6 0x18d431b86ef07c20e7cb8980372a6202841098733004e1ad44858685020603ac1808b5f0dd61b049ec4027aa6218d401b806d003a017c31b809f0142084c1e3822f0d7e1da405280270146273421d40a5a54e028a050c12b0e5a48cc35b409f8c6a18dc1f0806d006e048404f87390e6e1ab49bf812a813f0e7cb64822f0c6a18dc01b925b012e251c1cb842f05da55e204bc09303fa1ee202fc05f0dde1e5437386df012e1eb42cb8736812f1b7c1cf86e721d2018c7f386150dca21ec1e387310ed2025435f819704d24752031c6b90e6a3c6c399405f87c25c4c3c4863500be1aa4802405f8c6a105c31b8255045e0f84b8986ef0f2a21ec3c4839f23fa06bc1bb806d05a20134a9a96b50e02229c4ec815102e2494421d8fe70dd6058c013834f137a017c03185ab2042175c3988769072e1e2c76188ef05e641bc4c69055007638e43ad83cd0f0641fca3c903a80c74d541c893f280bf5ad401b809700be018c1af87c7104a212c935810515ae45bc638409784fe58345568bbb06c62f1a026c01d06ea01cc0c08097177a13e438c86950099025e0c08be6812301cc12a8e5906ea000413f8b8d2c8e2f9a043cf850bb101ee039823904fe2e7c1058aae80ef4c74826801725b2114a037d4c71baa5a6c1a1406d8746531c01b806d00de2324063819104c901be03683bf00ed01b6a638141077e3754a63806d006e1bbc92c82b702820d8403792d5215243ac08d406d80f6375401b8361068e531c0368e2d044d01b6a63803706c20f0c2a0933b00da00dc046407b8dde02a492c4077a98e0f041e185410dde49646fd887b1baa01b4037c3471c860742036d67325aa0762035d2b50085017e66e86950e32017c12a887924fe58745e2405f80d6017c570406b80da32840358cd70c76105c66e86950131017e03d8c49010e01ac66b86ef074e337438c8695178a29ac603805f0f2901b6043806d256a2b82036c06b19ae01ec624863724e6337466887190d2a40c2035c69913c201cc380808700d62b841d3813b256a3324650907b0a3a2084b1c807680d71a640378cd113c201cc38086ed00f631245e28087041601b49278573180e01ac3ca406f80de016c6648bc520f649fc9ed408796b2007c66b80870d362f149ed832b0f9239c2043c17d003e335c33f96b506e101ee95f807300f6335c5e2832f29f6021a03dc9e100e501b6650806d0e021a6404c842500ef4a9c1b8406dab8e01ca035c37100d61c6c66485af06d63282035c37110fe20440358cc90b5e4894650406b86e2140c210829f19b9017e035807300da3344b5a8371139a33746508719244a128c57085b100bd01be34c803719ad01b62d98ca10b6a2b842d68cc90e364eec5e2406b814e095456a8bc480c7013c6248363157d01767cf8f750536386202ccea1229247948a2404f80b230f402e8c3b00c65ad40274063803a310202ec26300b230f433995df187d01664d290b0809f18f461389a5137a027ca438b91197230da026d29d0da6248a01fcb5d05ca2de2019c3510c1640b4161851d1821007e02c804d007e0eac019801f082e433405c805d0086018c3e0881f24d601ac5c88b07009e2eea035c27f00020dd420196b5197259fc59b4063809a016437d803f075600cc00e801f082e028486680b900ba010c3e687e9100220ac031929700d6229ca9a84032d6a058c0368b8f1722069c2269595240a1774865406d879e5b5c1998fdb160901ae58a96d7173d018e42f87cd009a016437d803f075600cc00e8037252e2f643058bdb006e2564b5a8ba7137a1a7c0b74059809a00fc1d58033003e105c05080b900ba010c02c87cd0fd2018c5cd96d71621018e37f8063016a1952031c3cf2dae44741bc8b4c80b31f0440f926b03f1013601f83ab006601740268c49178a2d641a886a4809b00cc02e80b9003a012cb5a9535219a100c453803f0756007c050804d17262c245e3804f86721a5c3e1404d86e219e40b1815d04fe3ce40cc810d1fea42e403b806b08da01b407e81df066a458c18395bf2c1e3dfc18a81c12261012e1ba8318807f00cc00f80a1219a02e402e8043006e1bbc0268063001e3fa47e8950d009636c49288a7f2de649a402c9201028a0e4c39385a30b7632fc03d870110ee249409b883d059e00fc1b8804f016100fe01b805d017200cc02680631fd2012c6d8801f008649a402c814514fe4334b79920107261c9c2d185bb00f63f440078cbf01421bbc037803e80f70074b4e815480df49a4b7992512a1a105c38086eb10ee18144928137107a0b3c027806f15562b5c57d86ff228e146c38c830a80df1bec2268cb920ee2a8a027c1ab009d00fe02680631fd2012c037804314fe433400f96f324020e4c39385a30b7649a401b803300b2051402e8db1001e54347e880b9003a02843778067235a055438092930dd621dc34f8605026e20f41998129007e0b5c593921b1515012e019805d0852012a037c03700ba007c20b8063001e010c08280330a3601bc05c801d24d62074414804d2dd23fa486686ef1b6229fcb79926900b248040a283930e4e168c2dd81550e021bac302959500ce566c5d3406f97ae11f457740638086017405c8033009a007c20b80a1219a160c0318701114e54d420196b523be4a4c13b815d0b76175c34f81630122025c03d867d014a) (q (ReplayFast.packedGroup 6 0x1cd459e80ae80130024036802e8013277c0044023a4de1c3a006c95d28410026011800913c2320c083809d0e12221c3e0803480132a44025800d148a01341df9557068e508446482cb0d5a1b14004404d877e0e7471683470a260b2c03e4009a47e106c00481a92be5012e54883a31baa53e41a3972107c213bc01d804b1192260428a8a4521ae552a025ca912e420f841d194f90d8a01ba01dc3bf11ba55bc16589b080571ac435983bf0cde555c13e8f48804704841df89050d521acc3828a4515224b541d1834728423bf422b400d805616ec011800d00b6291404e8255005e27841bd82332baa1c24103888f1192212c398823e806b4be456a8b86805f0034548402b93c200340178173041a00ac04e8a4504aa52745ef8aa9176e1a54032402f804600344f08ebd013a00bc3798a4504aa00d4385402f80462784006873707560274522802f04aa00d6a4e869517bd00be75e87210fba027478e87e3170d00ae2d882af0b49008e0068a91073a0efc7e880c72d52175c2ea8735067e55b4116821c801b01b400f4007803e00dc03680350dbe4a2c013800d000e15fcb4d8e6c800f00d436f87150046003435f8219000e5c4c309828b251600ac0b1891a804700d436f92a6800f001c35f82f7006a003436f8715251601b40ae866a800f00d436f80070d7e0bd4ad0928b006e15dc2dc4007806a1b7c372887b000e009c10a954b069200340118083005e064c01e4007806a1b7c37386e50dde1c9c00388850b4a168c7a986b70d7e13d41718768806b5c4c31b8635045e009c01a8727074e0bd435f804b0076020c0268b551402168a026c2e3033900ee025803b0c6e00d417a86350d7e48c422c82fb074e1c9c0138417045e5c4c168804d00b254d435c863704aa16fc4e680f90dde261418a8ea50e22269c3758add069e50f441340598d7e48c435c84170c6e095437786e10dd25a34203928b0e2a10240b180fb0b7e3b1c18a8add104e1f2497c961d15390136442867a8097001c01a403b8c6e00d417a86bf0c6a122ca9a4035806a009c31a96b5045e1bbc21d8701135100d601a9473208d00d631a854b2a6900c637d8742805f1854b898269005e3e7431d402b804e00dc0154011804e01b4006953100ba0042011c0952b5a16aa008c06d004e0dd400e800d2e2600dcada863700e60a2c37286df0c2a000439b8e6d248e07ec04a8126801b178c0138215000e0034008863720f20bf436f82130ed1004600680072b420f84008808105ee1afc799893e8023003401b80230022176427681a48023009c00395a1002201b437785930dd61c0402e4023804e0854003830106920034b89828b07c2004403680370dbe18cc109803d0bb23ad4873887b299600dc11a80231c7e00c435a83c90e6900c6377840d0d6e1cc402e96b506260ae2006c0272e26085400395a1002201b405e80cb0bae07dc0fe8201040656bc00e803104d600d4180803b0dbe18543198063001a1ad4215953502ba229a01dd71300da00dc377863526fe04ac43b86eb28021b0406a85b8806b568403682f70d7e24fc7eb96b515860dd463d8eea8063080405b97130c6e18ecb8386151f3a4fd40e6800c800f009c01b8727074e085400386370c761b9436f803121d60bfc1a486b5006a02f40314031800e18dc36f803700da1c9cada86e50c2a4e8c19683a70b761adc35f869f0e620ccc1a482f9006a02f40ed85d703ee07f401889d9043235bc026403180da007431b86052b6a00dc01889cd06760dd4025856900f100c601b863b0c6e1814ada802700da0b4402696b5005653d492880310b92249409b80591c7200ec1d68aa7154a2a842ad8aaa8077026c558831b156500d610993290079001e7e782f50d7e13b401d8613010e5c4c14586ef00221b7cb76806d0c66185430286e5006e1ae439883a7201e0bec12a8727004e0b44add8f4f182e034407885a927d6394c05586c305d6078447788a1131a00d476b800715620eb4552403b85ea1ae400886ef0c6a00ec39586ea80770bd435f923108b2105c01d806d074e403c27e86b905f609ac12a80110b76009cb8980370dde0b4437086c116aa042c43b927701f61aa41448087003a017c048802a807700dc17a86b90e6201b41d386bf201e13b417d80270e4e5c4c1688083004602f405f85d90d52439cb2e82891c7e1b9431a9231299629f43c588ef11422634761811700763b5c1d688c280230044373863705ea1afc393863514021ae43988121004e021cb8986e9006e0d7408985a91e9d024676392a515b9021e013806d2d6a017600e809080230f8404f858500ba009c00886e7048e18da02ec6e70c6a01b44ec816b06ea021a008c6e70c6a027c37183e10b0a009c050805d00220cda02ec6e70c6a56840b4854b066d016602e81831e4a2a84088827f00b102861f086e3042601b4b5a8ac302060dd408481f702cd027e013971300460d72043c6e7158604240878eea80bf0dd42c0852700e5009e1cf971300da00dc37783e10f2a007402f80270c0a1b9c36f86150c2643a479b821300c61a7c0438737078e178408187690d7e4e3c0758305060209a4a32809f256a27340f983751f2a052c000409f806e4abc2dc4087873e00dc043402780be01b400e8037013e0f1c013872f04261762013c06d003a017c04f83c7045e) (ReplayFast.packedGroup 6 0xfe37786ed0de2028c28780671bae10e46e4809d12d5008e02a8023014e1b6436b803f0cd2118c02985bb00061c8c36e87250dda1bc436d80a30a1e43c4044839500ca1cd404f807309821a7c35785a90b0a06dc1f780a11c160eca050c0890dae1bb405386d9007e19a403280731bba366c3238dde813f022402980230146143c87885130dae1cd440292668113014c01180a30a1e43c428984ed00aa000c39186ef0dae1c9437686db0406179449785d900ca16a4ab8802d06ea3c5404f405580a608dc05386d90dae00fc33486ed00aa347c68a80871a4d0156050803f00aa0222050c03f0156029414b80a11b3902960018dbf014a36e2055c05303fa008c06280831f7d021e32382f0807f1bc401180a30a1e014c00186ef0dae1c94376806521e242c409e828f00e6005c12182fd2662021c58a8b5116e62de41a884270e3200fa054c6ef0dda026a053c003014e008c70a86be814f000c35c80a71b8a0a8414d8d7f29fa3652053c0030d720a8c06340a19b4212dc6d140238162014c01180a1014e4e746f340a780a6000c3d285ed0d7d008e03380530b761bbc37686f10872029cae880a908e611a44b58ded0bda008c46d40a980ce1bbc37884392ba2014c37680a90bda1602029c0530dde1bc421c8053015602d4033847508d2000c05c86b91be6031e14b829d1b5653f46c840b98006371205ac0031b720a8c6f44053816a02ac05180030172014c6e182a31c0d014e245848508c605440ae80c705461c8c3928df31bd2359c02984ce818f000c6dc8dbb1ac2353c029c4e30ac6014a062c0030d7102e670280ab00060a8c6e040b58156000c6db82a31bad02ae6908d250156342c0f680a30162118c242848b1a3e34742b184e327561fec929969314ce3422058c6f10dda1bbc21c80911a3902ae68c81511a4102a66f08de508da3472052c4b71b79028e00186be811302240518d11052e35ea051c29d01ad02260018d171afe0a4c6ca4087800608ac69a8d2f05a634ca03ec0f5127901a6323807280ab015437786f12861000e03480a5010e019c37786ed000602744444069810e01f4034876f1a4d01f603480870db21b5c03e96871a4e006491c407d80fa021ca438df30d6a028a03ec069010e1bbc376807d1926290a03ec069010e1bbc36c86d70dda1994b16807d1a4e0274001826f1852344203ec0ef00ea0064330406980d2021c36c86d700fa4e5c821802d0d6a0a1c332407d80061bc404386ed0dde10e4137807d0112170c5228c2880d3021c03386ef0de210e403480a70449029637782d104de0292053c0a71ebe347a053c46708de347203ec08700ce029c7018d47200253fc6938a2300f9029e04380670dde1bb404e8c291a5e362c8008cd4814b0b4404386ed0de21bbc21c8a4518520f9c6c240a380ce1bbc3788e0308ca350a050c6ef0dda1bc4048c06507cd021e04387250dba43a40408013010a00949558308810f01940488065010e1bbc376800304de30a46c390b10dda01cc9878ed08123000c048408780ca1c8c37786d70dba1c94376808700060d2c7f8826f115e30a4109803d1aee018c85887370fbe360c0bf8f851aba35ec1b4818e810f021c07b80e92bda1bbc376800304de30a46c58d89097634ba043c0871dee1b5c067832106461cd2043cef7019a021a04fc6ef0dda09bc0e3409b80ca30a204ac0f30469024637786ed18d1021e43e8e1680fb11cc6f4406780ce001c062406780fa021c04e8067003a0f2c04886f90e0d02460048b8e810f2ebc03e8b4300ce1a7492683512d162d0a03ec011018901e603780790c3e01f406280870cfe1094025838d06e62b8ca698b2315f5021e30f80c5084a019457f81bf24bd01f603e807900ca346c6708263036101f6a42806e80f301bc03292bf198501be0378bbb00ca330c30f804b254e0374062406f80f201bc00d861f21620aea03cc06f2a6a187c2bf867f018901be037871f00ca012c03c8cff18ce2bfc10586270fd2211c1e883ab265a1cda03cc61f009601e4091813921624a9c57d8ae31646031203cc61f00964a9c062842503a501be03787c524fe215c2138dfe80df01bc0918a8880df098c1b24059874e416c342404b80f21c04032806f00b2012c5f04059809a1b5c221870100ca016c382807300de017cb5f861100b2566c3df8a3915f235140ee40798e020194382807300de017c026805b2d7e184461485250e020194026805b00de1844382807300b2224c5e48be117a22fe45d782e109f101be01b804c80b3013401b804d00b61c04382806500e618445de80591979013602680658012007202fc6070c16341202ecbe719c2346c9d2404d809a007c3808010809b1c040268cbd0e02017c66d851b17c20d4438280730de6019468287190c161b543e48a3900b901963808be106a2336c6148b73115e0d8cb3f8af924fe212483d8cec80bf1c0466d813f183e017461488af133101763808af919b6146c67c86d7047a558467685bd19da48ac682404d809a1c0438280730d320ec202cc5670e3e0ec2026c70100971c140398607177a2f243398208806b004400f402f8dd22454ae09640801b0efc9869557045a30bc1df800d073a031a006c3bf2aae08b41118231261a00bc371934d200e42ac0cd80cf005238b400682c8805f0efcaab839d2d52))) (q (ReplayFast.packedGroup 6 0xd4c575803101462de43a284d080d71a945bc405980d64ad4032806b044602e405781a3150e012c0628347119203fc1b085e500b24b5488b406b80ca2f9cb4e806b0d5201cc1d8801f006101ae032806b00961cd41d58be719862de40578c252c521efc3e387cb104a125403985e3006257bc670406b80ca5a745bc80af184a01ac1278030817300dc03280af184a02ac5bc803104ce4be43e48aeb1d6102be05785b5011202bc01b806505ce00c2057c06501f2002400796bf004e398c01887450186330a04cc06708b61ad40ba408f88ce11bc75182991d89015e02b806701163be42f695bb01d6001c4c6883d152655c425f8f0880af3a94033883d08de11a400383fd115a047201cc3010072073a018c05719f200c4069800901ce336a018c057006231840478c1f0e3a038c0188af919f231843a28598811f00c4630805719f2026457c8d052bd2211c05c87450e3216641d58ce501f602240578b730232023a05cc57522de019a057c555286e146437080e10011026665e809915f2034c004851d0e36012c5398d050e8a3884915887f0b76219485887330d3e24ca04cc745197a048c0188c6100ae33e404c96692aba131413c8cda80af015c57c80af00b6002465e81230e361d149938be0815f34140578c1f00b6002466d85230b6615c438d8a731cc239ac5f086f30e0a0464039860b2b4d02be02b8af900b6002466d85231f15015e0d1805701ee211202bca7300b632f40578e210742012c2da805b00123984170972b07ce10e4976929100ae4682057c0e5183d023e07983452cf100c601888af011e307c4ca80b9015e2be205cc031017102be1a98b7317465a2c3e287b52a05023e0188b7307960efc090800d01762f84039956f15f2075418f808f174609bc2b24031868e00c4006956e80632f8460f804514e6341466d90b100e6182c07d8cbd009600c405787bf275103ee66d85af0b66002467c80e78b7a03ea057c1d1055a42a41a9871d0802034415f851929461f5c1be83ab11921cd439b80e7015d03fe10d82e881fb0efc75940fb9a0a336c291922a81a7068c06280d301f3016c05840d381a6307a07bd2b515f103ce16f955d0f261e5c93f87ef06ca07fc1ea40e9811222ba072c0e5064e3182072c3cb01ca02ac5b996351a09034e4578ba3133102ee63080b9874a02e467c800f183e265466d8d05056e034c02580091c4216f4ae980bb10761a7c3ee8df10e69039663080e3875a2f82070c1210e6e1cd403985bb0d3e382a062c23d0189006600c835d0a6e008a052c52f0c32029206fcc4b01c2311c38c80df025e18aa06fc6090e321a6406f870301c6098c9b340e3884e1084027857300cd038600380df80ca3132001c003120103760018f2681b3000c7b140d78006103206ac00311c9034e001916481a3000c6e540c780064142062c0032ac102e600190e0816b000c7f940b18006188a055c003088502a6001921e814f000c43b40a5800619b2050c00313510186001838880ab000c5a3405380060932022c00324b100fe00192368067000c394402380061baa00cc0170032187200ec0032ca24de2005cedd237d002600480070016008c0198c4e8017002400e800b00a5007601f8067083e14e40048055074a088c1b983f3003a10e41a394d304de0fdc13d826321f100fe23181b68047008c019c00b0011008e004803f00aa008c84581b708c6008c02a801d1cc601540118131001215dc0308c0d024a2d82011c033001201540db800719520284671857d20c24d8401185bb19d21bfc02240a18012001c0db803306a202845b082a70d4a1f4467440a18012001c6548a3d08c60b6c21c80e52162107c2818f29229500ce01f8008803b001c004c033003a0024019c2530022000c02a8bb31bd6304401980732b6a09544cc403380aa028462a959f195e2d9c025803317a5028e34d8418814330441a98b6717a60eb4352405580aa00dc03280a119da15f401f936119d209fc0db870113125cac231845f004611348aa40a1801601945e993db24fe019405096bf10f1028603280a300aa1a6405040a3800e002c34a8cea814300dc676408980061e5202ac0550112001c0508ae719c6082c5e68351000e28f40db90b119d21bf433c827f1e460eac949869f19d64bc4af4885e8143002c04440558112001c02a800b189d022602a80a101123152050c0550142007467340a1814a022457680a118220154b5f8cf3004e2d9c34b80a2814b0224b5f8ced19e62bb43498599075604840db8f7100e5028e19c81768143028412a808913321a5467940a1948a028c050899919da1a4c67940a3948a09b4050c3772b6a01cc679860b058e027e00880428113015400e4033806633ca02ac0890506022402a8252813b1f4403940898012000c02a803700da2d9c5e98deb00d216e4a99894b13c501a6036804280ab001c0058053198e2f3445c8ae680a74aec0038ca8807f001c5e64023800e331a001c023007e000c02a8165064a0194051848700d1000e02a80230006014c03280030dde1c9437680891b1a01a4614824b05f9022602a8023090e028a034cda51c0a1b6436b86ed1bde19a403440558046000c392808905220152044d43b00450156011803f02ca02a46c6403f8046000c01f8dd300a7124435f403f807e1bb437885811ba5) (q (ReplayFast.packedGroup 6 0x432417f8045294239b4838806700ae00fe0478ea4807b00bc0158701002200fcb5a8047007900be0158701000e004495a852d0b5e3a14054890d0b4a00bc7c7404781ba116a01fc02b28421aec1a0855e807b00ac003843900561c04003928b0e2a00de0b28eac806b00ac3808fe723d209dc2008245006a477c2eb80850ed21c044a2928a806b00ac38080d104ee100415f8085048a00d42af873128ca3dbc00b801104a2100c2968533000e0ee422085a70e4e16c403b86b5254e01d475640358e023f9c4c090a901d63752019c05d06ae01ba015c0350062098c0188699002201cc405803127b64be402c40118d521ae43828011254e0ccc09083ab2162000c38c86952ad648b403f4011824254c400888b72a15004635480050166030428b86b68017012c39b40058016012c52480370062016c00480030c12129c06180050e6616ec2c4883510aa00440338747203e4a8c039401180b600245248003094e002c061804b000a1ccc2dd8589106a2154070972b006e00c400882632b6d0046287801b1e2e1af41908508800b292402d80090006002c02584a70186038401b80310d3e1aa4398852900e621a442a874700ce143c2bd80048017016c0048a49006e00c42d9800b0d3e1abc35480730006181c253852910d221543a38067126a15b42dd872b06360274421400b9492000c524802b0022002a015c05b0012129c5248037006200cc38280732bfe00aa019c05b0012292439a803d00663f1c9e789b4806701cc2538032807b1cd402d88912e56002452480371ca200c40338421094e09bc04d9107206a4e2c42c80a52216204c21e829f009211b4747400b80b600245248003094e00dc018803f0e6a002c7e38067007a10849518ba8807f29243828073007a143c49a8185136a174409a8375018a1da201ec073006700dc018802b80ce4a6c8774005800a1cca00ac00b00220e7c01f802b0006009c1e392b500660bf418183551436491400a82b280670e7c8fe92b50062095401986e90dc60d6c02a84170842019c2ba80d50aad00ce1cf804e80570e7c01f802b05fa0d2483c8033007900ae01f803300160eac0088255078e0134001802700d61c64015839f002201947cb814501b209cc1ba8051008e059a032c35b031500ae01890d10055013e0d98398805700ac082403d878e013401e403f807e0d241c5839f009e019c21485e0809f000c013803108422ea423192a3192500ae02785990055015630486930e324d9a01fc003004e00c43048693055a000c95b8c1a8077129c004403985e609cc0288038806700ec0198055073e355caa589f90d7d00ce01d839f018e002401b80311ec2140415680030d7e13f428780910d721a7c7ea803310d900ee01b839f078e0194a7c876880170eac0fa800b00760e7c044806d007e3d840f385eb00961cca036c39f0666081c00880951cc6009c0da8031016a000c035936d009e54ac06f4065ae563d84025403b801607d40089476801700441ba86bf03ea004400580f5046a0e9ca7b8a4b0d71002e35f800b01da143c286807d26920bfc4ea8a1a80171afc287850d0bf21ae40338a4b1d72002a008c3a3002202aca6383471baa5c84aa5850d0a2a0ca4067821f03d601da019c813053d00461a386bf007601b4019809100620d1c00180110c125c8404695790d3e0ab4075868b23e642a201dc3a31ec20d1c35f803b00660d1c1df808d2af2435c07590a880772324019822d068e55e2019d721068e1afc1d194c7068e142c2898981119200cc72e8077058200ea019c3a30066085c0e489b1219100c6032803081c30194070405f80ca017a03dc06500f5034e032814a818b0194222404180ca0102039c06500e5030e0328610817701945c140b980ca22ba05ac0652d7d02be03289688147019447d409f80ca298204ec065146101fe03289ba80df01945e4406980ca24b202ec06517b501660328b8c8057019456d401180ca01b43a2400380ca000c0088c6700d2019402c805d1985000e0328031037e000c67f807f00ca0044633805900de30945f383b100e600ac05a406f80ca016c004805915fe0ddc97c81790f8a1efc3d58857251e051c1d58c8b0b7639bc039400380ca06fc018805915fe176c03c806b00de309497c87c50f7e215c9778c8b00e61c14a98812117ce0eac1bf817302f200242d7852d0b52000c53d406f80ca004463383bf024201cc1d88be680d701943a2401180ca016457f8be700d6330c68d8a390f8e20940088cff00b60024b8a8065006e109c018401180ca016457f8be700d6330c51c87c70f2e082c0088a0516f10046032805900d60f2c2ed806f002200c2035c06517ce0d44035809f19fe028c67086ff01120194670805915fe16bc00496bf0a46004401887450b32540404e40a380ca0d4402c8aff16f2010c01880af014616bcb5f40af80ca0d4401888af0146099cb0f86c92d7e1f143e3852d10ae1e5c425862f082e4f7408c81ac813f01942d9806b006e03a40328be7006e00c402d96bf0e421f249ed406b80ca309402c806b1986346c08f8ce080d7027c032806b19fe019403f806500b22bfc02d8009184a05e4575889725de489c5f3406b80ca016457f820b184a2f9c3a2924e80b3019402c8c67015e30941a983b30172004403540b980ca016463380af184a) (ReplayFast.packedGroup 6 0x32001c0078089005e1adc35f86ad0ed20f1c00085af0bae002a000c00f000e1adc01380890022000400680030a963ab42ba8a0a8007001c007802f0d6e1ab435f8769078e0d2434f9319004e0e7c008804b0042005c1a78097072e0ab400f801a8003003c01780070d6e1ab435f8769078e0d2434f9319004e0e7c6ea80110002012c0108017003a0d3c04b8715072e000c15680088003003c00386bf073e0044002802f0d6e1ab43b482ef0692375473189cd00e6000c1ba8b2f1436000421580d3009242540e2842d044202b2007c00700220014009804d0e02010c0398031001e00542ba80670ce205940a780330d6e1afc396876f260100560078013000a01342ba80050026013402180070022005422f8ead00261c040028417002201cc02680430062019c33880030e3202e48344015800e483a007c007001e1adc006c0110d5a0032007c01100261c04002804d008600ac00393190d6e1afc35689ff001e0e74966400f80261cb434f800f000e001402680430e0202e401880030dc600445158393005a0ab47ea886910aa005420b809b017500562498098801f0014009804d0dc61b84003800f0022425400a94530aae1c9c54f86b7005a287a00fd28b0e2a5ad4011803480272da400382130d7e00e498b92cd13fe0014003800f16d2004400986e9006e1afc01c8029003e3ab401180248073001c35f8b69077e428cb54834b2aae025a014c01f04de0044002928d0052026c1ba90a500f60002014c0112d6a226a012c26f06ea27c2009c01101ae2da4003801323464d3435f834d01de007c1378011027a3ab4011809b06ea43ec88080870001008e4e696b50871008600b8f8512b9005e3998737078e2572009c02d004a005c5b4800700220a3400f80132d524f4439b83c70d7e27fc0108375251615dc953843f0069008613789f0803b036c1ba4013803e2da40128005000e003c00e83c7077e1cc435e80952d6227fc009401d800a003c39a801d005a005c1c98061128d007600386bf003e2da41ce834d259a03bc0128a15002700b4014801101ae0514756955125625ad4af0400d9fbe00840334007800e004498740078022001400683c7000e0e7c0138013199e02c473181872d360d3c37183970e6a0ab434f96b50037000c004c0090e3601cc018805f065e030c99f8fd48027001c1cf800d078e032c00280132d36006c35a81430e721b8c7c2401b873e0f1c01380b700221ae498e869f055a00748ef801a803b1a7c008872b0ae6006e039800300be01ac60d4013800a00341e380070112012c39b85d70b71001e00d80230026001a00dc01f0022003401186b9078e004c00d8727000a003c84f80390e560cbc05b80bd0192024c0fb85bb001201cc001860b0062026c41e941916da09c41cd92471fb21ba41a78051003a030caef88eb1eb2010201cc0050e6e0134021803c8037032400d94191079008e00683c70d6a1ce405e80630dc602dc0648022802700341e380b7019202f400986b500c61ce4371802381260e6c8038156802700341e380130e024a2c14291de80370f1c064916103fa3aea009c00d000a0f1c064801b0e4e45840fe80131d75006eb4d8487092212341e380b7019202f484f84b10026005439b8093073601c420a40158dc2154c026401385960324a0c8e4e801b001400980bf019a1abc5b483c525261b7c02687390bb2000c2d78f35001a022452e80150d5e0f1439c9293000a0c740e5826f01360dd46c98b0a802b2da4002804d0d5e0f1419882c50b95004e008800500263ccc033800d0036009c044803b2af21ae407a80eb01e21a7c7438f2f055a095400a802300e6000c018867110a1008e12a806700220014380928b0e2a477c9d08039037600fc0238597004500e600280b11619005604480052af203ac79782551d0e0ab41cf84530d721a7c07880f5004e019c008872d002a51941c5928b0e2a1414023804f007200fe0228695007d013e4d680a6807f00fc7008af4807f00fc428404780ce011c21c815d0475011e2a6854b047500ee45486b51eb6005439c400d877e0034ab78e2d1081006e00d801300763d6c003404595ee15dc03c4007800e00f6137883c8047066c90c8113004500ee0098f3300ce00440398003003e00c4338809b2bbd006e00280131e660044078895d13da56ec9c882d50e6601cc001804d1f824acc01d4013800a020c04280810166006c07e802f001e004c11a89d9000601a404f807f015e028c38c869706a24a741058f7d1ec900be013839f29f1004e042808301fa583c009402b803601cc001803100d202bc305832a8027004c012883d04aa09d4003800300d202bc38c86972b110066015870125161c540b2802b0e020044003802f007a00140228f4d2d6a019c282804701421d2421f96f30031011e16a808a807b00ac380803d2515011695f802a804749ec011402f80561c04953802b0e0200bc945403d8aee00aa017c02b0aee00ba01bc053027900be008802b0e0200bc7f38007000a26241378715006e0594665883c806f00ac38087152516001c21c8011006b141401b402f80561c04008803d006a00bc06e93d4806b5ad4015402f807a0014017803500561c047f380070022019c16a969b0872332c79a80f101d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40064 : (runProg 6 (evenMask 217) (s40064,get4 s40064 0) p40064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6439 := (m.poolC false [18, 46] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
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
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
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
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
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
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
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
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h44 h46 h64 h76 h84 h90 h91 h102 h107 h116 h117 h118 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s40064 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3653,Z7145,(R u1 Z4 1)⟩,⟨(R u71 Z749 71),Z4570,(R (R Z7849 u44 44) u116 116),(R u71 Z749 71)⟩,⟨(R u1 Z1675 1),(R Z5547 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2505 u128 128),(R Z6675 u44 44),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3841,(R Z7322 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z928,Z4704,Z928,Z928⟩,⟨Z1846,(R Z5678 u107 107),Z1846,Z1846⟩,⟨(R u20 Z2686 20),(R Z6789 u44 44),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u1 Z395 1),Z4198,(R (R Z7529 u28 28) u116 116),(R u1 Z395 1)⟩,⟨(R Z1126 u118 118),(R Z5208 u91 91),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2035,(R Z5853 u117 117),Z2035,Z2035⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6866,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z621,Z4390,(R Z7710 u116 116),Z621⟩,⟨(R Z1471 u30 30),(R (R Z5422 u91 91) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2289 u107 107),(R Z6362 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3430,(R Z6972 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3710,Z7173,(R u65 Z27 65)⟩,⟨(R u76 Z795 76),(R Z4598 u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u38 Z1724 38),(R Z5577 u117 117),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2567,Z6726,Z2567,Z2567⟩⟩,⟨⟨(R u7 Z302 7),Z3878,Z7399,(R u7 Z302 7)⟩,⟨(R u20 Z986 20),(R Z4954 u91 91),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u38 Z1873 38),(R Z5756 u107 107),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2837,Z6809,Z2837,Z2837⟩⟩,⟨⟨Z458,Z4234,Z7572,Z458⟩,⟨(R u71 Z1163 71),Z5230,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2093 57),(R Z6014 u44 44),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z6890,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z651,Z4430,(R Z7742 u28 28),Z651⟩,⟨(R u126 Z1536 126),(R Z5444 u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2339,Z6426,Z2339,Z2339⟩,⟨Z3471,Z7009,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,Z7220,(R u1 Z45 1)⟩,⟨(R u1 Z827 1),Z4631,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1763 u102 102),Z5615,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2617,Z6745,Z2617,Z2617⟩⟩,⟨⟨(R u71 Z326 71),(R Z4063 u91 91),(R Z7450 u28 28),(R u71 Z326 71)⟩,⟨Z1051,(R Z4987 u117 117),Z1051,Z1051⟩,⟨(R u38 Z1934 38),Z5781,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u57 Z2938 57),(R Z6829 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4330 u91 91),(R (R Z7595 u28 28) u116 116),(R Z515 u12 12)⟩,⟨(R u120 Z1212 120),(R Z5254 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6082,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3323,Z6920,Z3323,Z3323⟩⟩,⟨⟨Z689,(R Z4478 u107 107),(R (R Z7766 u28 28) u116 116),Z689⟩,⟨(R u127 Z1588 127),(R (R Z5474 u91 91) u107 107),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2406,(R Z6518 u44 44),Z2406,Z2406⟩,⟨Z3564,Z7055,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3789,(R (R Z7288 u44 44) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u26 (R u20 Z878 20) 26),Z4668,(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨(R Z1817 u107 107),Z5641,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2658,Z6770,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z343 7),Z4092,(R Z7502 u28 28),(R u7 Z343 7)⟩,⟨Z1095,(R Z5024 u107 107),Z1095,Z1095⟩,⟨(R u7 Z1993 7),(R (R Z5812 u107 107) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4354 u91 91) u117 117),(R Z7623 u44 44),(R u76 Z590 76)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5286,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2204,Z6190,Z2204,Z2204⟩,⟨Z3376,Z6940,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z713 7),Z4506,(R Z7808 u44 44),(R u7 Z713 7)⟩,⟨Z1640,(R Z5497 u91 91),Z1640,Z1640⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6602,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3609,Z7077,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3661,(R Z7150 u116 116),(R u1 Z14 1)⟩,⟨Z768,(R Z4575 u117 117),Z768,Z768⟩,⟨(R u65 Z1695 65),(R (R Z5555 u107 107) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),Z6713,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z247,Z3860,Z7327,Z247⟩,⟨(R Z966 u84 84),(R Z4922 u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1853,Z5685,Z1853,Z1853⟩,⟨Z2740,Z6795,Z2740,Z2740⟩⟩,⟨⟨(R u65 Z421 65),Z4206,(R Z7544 u116 116),(R u65 Z421 65)⟩,⟨(R u7 Z1132 7),(R (R Z5213 u91 91) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2061,Z5958,Z2061,Z2061⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6872 u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z629,Z4398,Z7715,Z629⟩,⟨Z1481,(R Z5426 u91 91),Z1481,Z1481⟩,⟨(R Z2316 u46 46),Z6378,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3446,Z6985,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,Z7179,(R u65 Z31 65)⟩,⟨Z799,(R Z4604 u107 107),Z799,Z799⟩,⟨(R u38 Z1730 38),(R Z5589 u107 107),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R Z2581 u58 58),Z6731,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u7 Z308 7),(R Z3915 u91 91),Z7411,(R u7 Z308 7)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z4960 u91 91),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1897,Z5762,Z1897,Z1897⟩,⟨(R u127 (R u120 Z2856 120) 127),Z6813,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4240 u117 117),Z7580,(R u76 Z467 76)⟩,⟨(R u71 Z1171 71),Z5237,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2100 57),Z6031,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z6894,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z657,Z4438,(R Z7748 u28 28),Z657⟩,⟨(R Z1547 u90 90),(R Z5448 u91 91),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2346 u125 125),Z6439,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3512,Z7017,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,Z7232,(R u65 Z65 65)⟩,⟨(R u65 Z847 65),Z4641,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1770,(R Z5620 u107 107),Z1770,Z1770⟩,⟨Z2625,Z6751,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z330 71),Z4070,(R Z7470 u44 44),(R u71 Z330 71)⟩,⟨(R Z1072 u117 117),Z4995,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R u38 Z1945 38) u46 46),(R Z5791 u107 107),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u57 Z2942 57),Z6833,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4335 u91 91) u107 107),(R Z7603 u116 116),(R u76 Z576 76)⟩,⟨(R u120 Z1224 120),Z5270,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2171,Z6098,Z2171,Z2171⟩,⟨Z3333,Z6924,Z3333,Z3333⟩⟩,⟨⟨Z693,Z4484,(R Z7774 u116 116),Z693⟩,⟨(R Z1600 u91 91),(R (R Z5479 u91 91) u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2427 u63 63),(R Z6538 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3570,Z7060,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z141,Z3805,Z7295,Z141⟩,⟨Z897,(R Z4679 u117 117),Z897,Z897⟩,⟨Z1822,(R Z5663 u107 107),Z1822,Z1822⟩,⟨(R Z2663 u116 116),Z6774,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4100,(R Z7508 u44 44),(R u71 Z363 71)⟩,⟨(R Z1101 u30 30),Z5031,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2007 71),Z5823,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),Z6851,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4364 u91 91),(R Z7629 u44 44),(R u76 Z594 76)⟩,⟨Z1358,Z5292,Z1358,Z1358⟩,⟨(R Z2212 u44 44),Z6238,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3385,Z6947,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z720 7),(R Z4555 u107 107),(R Z7815 u116 116),(R u7 Z720 7)⟩,⟨Z1649,Z5509,Z1649,Z1649⟩,⟨Z2482,(R Z6622 u116 116),Z2482,Z2482⟩,⟨Z3615,Z7096,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,(R Z7156 u116 116),(R u65 Z19 65)⟩,⟨(R Z780 u12 12),Z4583,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1703 65),Z5564,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2525 57),Z6717,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z268,Z3864,Z7347,Z268⟩,⟨(R u20 Z971 20),Z4929,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1862,Z5691,Z1862,Z1862⟩,⟨Z2745,Z6801,Z2745,Z2745⟩⟩,⟨⟨(R u65 Z428 65),Z4222,(R Z7550 u116 116),(R u65 Z428 65)⟩,⟨(R u7 Z1141 7),(R Z5217 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2074,Z5974,Z2074,Z2074⟩,⟨Z3107,(R Z6878 u44 44),Z3107,Z3107⟩⟩,⟨⟨Z637,Z4403,(R Z7725 u116 116),Z637⟩,⟨Z1490,(R Z5433 u91 91),Z1490,Z1490⟩,⟨Z2321,(R Z6394 u116 116),Z2321,Z2321⟩,⟨Z3452,(R Z6995 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R Z7198 u44 44),Z35⟩,⟨(R u76 Z803 76),(R Z4616 u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1746,Z5593,Z1746,Z1746⟩,⟨(R Z2586 u58 58),Z6735,(R Z2586 u58 58),(R Z2586 u58 58)⟩⟩,⟨⟨(R u7 Z317 7),(R Z3939 u107 107),Z7416,(R u7 Z317 7)⟩,⟨Z1025,(R Z4970 u107 107),Z1025,Z1025⟩,⟨(R (R Z1921 u102 102) u117 117),Z5768,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u127 Z2868 127),Z6817,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4315 u91 91),(R Z7586 u116 116),(R u76 Z479 76)⟩,⟨Z1177,Z5242,Z1177,Z1177⟩,⟨(R u121 Z2119 121),Z6050,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 Z3257 127),(R Z6899 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4451,(R (R Z7752 u28 28) u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨Z1558,(R (R Z5464 u91 91) u107 107),Z1558,Z1558⟩,⟨(R u126 Z2384 126),(R Z6454 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3528,Z7024,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3775,(R (R Z7253 u28 28) u44 44),(R u65 Z69 65)⟩,⟨(R u65 Z854 65),Z4650,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1782,Z5627,Z1782,Z1782⟩,⟨Z2635,Z6756,Z2635,Z2635⟩⟩,⟨⟨Z334,Z4076,Z7490,Z334⟩,⟨Z1076,Z5000,Z1076,Z1076⟩,⟨(R (R u38 Z1950 38) u46 46),(R Z5797 u107 107),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u57 Z2946 57),(R Z6837 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4340 u91 91),Z7612,(R u76 Z582 76)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5275,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2180,(R Z6130 u28 28),Z2180,Z2180⟩,⟨Z3351,(R Z6930 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z700,Z4491,Z7782,Z700⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5484 u91 91) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2435 127),(R Z6550 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3579,Z7068,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3818,Z7300,(R u76 Z182 76)⟩,⟨(R Z913 u84 84),Z4687,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1830,Z5667,Z1830,Z1830⟩,⟨Z2669,Z6781,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z367 71),(R Z4106 u117 117),Z7516,(R u71 Z367 71)⟩,⟨Z1107,(R Z5038 u117 117),Z1107,Z1107⟩,⟨(R u71 Z2016 71),Z5830,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6857,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z598 76),Z4374,(R (R Z7650 u28 28) u116 116),(R u76 Z598 76)⟩,⟨Z1367,(R Z5299 u117 117),Z1367,Z1367⟩,⟨(R u76 Z2281 76),(R Z6310 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3412,Z6960,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z733 71),Z4560,(R Z7823 u44 44),(R u71 Z733 71)⟩,⟨(R Z1657 u128 128),Z5522,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2489,(R Z6639 u44 44),Z2489,Z2489⟩,⟨Z3619,Z7101,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3692,(R Z7163 u44 44),(R u65 Z23 65)⟩,⟨Z788,(R Z4592 u107 107),Z788,Z788⟩,⟨(R u38 Z1713 38),Z5570,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R u121 Z2547 121),Z6722,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z295 u102 102),Z3874,(R Z7366 u44 44),(R Z295 u102 102)⟩,⟨(R u20 Z977 20),(R Z4933 u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1868 u116 116),(R Z5698 u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6805,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨Z440,Z4227,(R Z7566 u116 116),Z440⟩,⟨(R u7 Z1148 7),(R Z5226 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R Z5990 u28 28),Z2083,Z2083⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6883 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z646,Z4414,(R Z7734 u28 28),Z646⟩,⟨(R Z1498 u125 125),(R Z5437 u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2326,(R Z6411 u28 28),Z2326,Z2326⟩,⟨Z3458,Z7002,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,Z7204,(R u1 Z39 1)⟩,⟨(R u1 Z814 1),Z4626,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1759 u102 102),Z5609,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2611 u118 118),Z6741,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z321 71),Z4054,(R Z7421 u116 116),(R u71 Z321 71)⟩,⟨Z1041,Z4977,Z1041,Z1041⟩,⟨(R u38 Z1927 38),Z5774,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z6822,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z493,(R Z4321 u91 91),(R Z7591 u28 28),Z493⟩,⟨(R u20 Z1193 20),(R Z5249 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2136,(R Z6063 u28 28),Z2136,Z2136⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6906,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z683,Z4463,(R Z7758 u28 28),Z683⟩,⟨(R Z1578 u63 63),(R Z5468 u91 91),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2396 u102 102),Z6502,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3534,(R (R Z7032 u44 44) u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3782,Z7275,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u26 Z869 26),(R Z4658 u117 117),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R Z1813 u107 107),(R Z5634 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2651,Z6761,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z338 7),(R Z4087 u107 107),(R Z7497 u44 44),(R u7 Z338 7)⟩,⟨Z1083,(R Z5017 u117 117),Z1083,Z1083⟩,⟨(R u7 Z1986 7),(R (R Z5803 u107 107) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),(R Z6841 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4344 u91 91),(R Z7616 u116 116),(R u76 Z586 76)⟩,⟨(R u121 Z1279 121),(R Z5280 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2187,Z6150,Z2187,Z2187⟩,⟨Z3359,(R Z6936 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z704,Z4496,Z7798,Z704⟩,⟨Z1634,(R (R Z5490 u91 91) u117 117),Z1634,Z1634⟩,⟨(R Z2449 u107 107),(R Z6566 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3594,Z7073,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3833,Z7307,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z919 20),(R Z4696 u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1839 u44 44),(R Z5673 u107 107),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u20 Z2676 20),Z6785,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z386,Z4115,(R Z7523 u28 28),Z386⟩,⟨Z1116,Z5045,Z1116,Z1116⟩,⟨(R u71 Z2022 71),Z5841,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),(R Z6861 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z609,Z4383,(R (R Z7693 u28 28) u44 44),Z609⟩,⟨Z1461,(R Z5308 u117 117),Z1461,Z1461⟩,⟨Z2285,(R Z6335 u44 44),Z2285,Z2285⟩,⟨Z3422,Z6964,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z742 71),Z4565,(R Z7832 u116 116),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),Z5526,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2498,Z6662,Z2498,Z2498⟩,⟨Z3645,(R Z7124 u44 44),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3654,Z7146,(R u1 Z5 1)⟩,⟨(R u71 Z751 71),Z4571,(R Z7850 u44 44),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),Z5549,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2506 u128 128),(R Z6682 u116 116),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3854,Z7323,(R u71 (R u65 Z231 65) 71)⟩,⟨Z932,(R Z4713 u117 117),Z932,Z932⟩,⟨Z1848,Z5681,Z1848,Z1848⟩,⟨Z2729,(R Z6791 u116 116),Z2729,Z2729⟩⟩,⟨⟨(R u1 Z398 1),Z4199,(R Z7530 u28 28),(R u1 Z398 1)⟩,⟨(R Z1127 u118 118),(R Z5209 u91 91),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u38 Z2041 38),Z5855,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u121 Z3046 121),(R Z6867 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z625,Z4391,Z7712,Z625⟩,⟨(R Z1472 u30 30),(R Z5423 u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2295,Z6366,Z2295,Z2295⟩,⟨Z3441,Z6976,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3712,Z7174,(R u65 Z28 65)⟩,⟨(R u76 Z796 76),(R Z4600 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u38 Z1725 38),Z5579,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨Z2570,(R Z6727 u44 44),Z2570,Z2570⟩⟩,⟨⟨(R u7 Z304 7),Z3879,Z7400,(R u7 Z304 7)⟩,⟨(R u20 Z989 20),(R Z4956 u91 91),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u38 Z1874 38),(R (R Z5757 u107 107) u117 117),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2838,Z6810,Z2838,Z2838⟩⟩,⟨⟨(R u26 Z459 26),Z4235,(R Z7576 u116 116),(R u26 Z459 26)⟩,⟨(R u71 Z1165 71),(R Z5231 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),(R Z6015 u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3205 126),(R Z6891 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z652,Z4431,(R Z7743 u28 28),Z652⟩,⟨(R u126 Z1541 126),(R (R Z5445 u91 91) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2342 u125 125),Z6430,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3472,(R Z7014 u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3757,Z7224,(R u65 Z62 65)⟩,⟨(R u65 Z840 65),Z4632,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1764 u102 102),(R Z5617 u107 107),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2619,(R Z6746 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z327 71),(R Z4064 u91 91),(R (R Z7451 u28 28) u116 116),(R u71 Z327 71)⟩,⟨Z1054,Z4989,Z1054,Z1054⟩,⟨(R u38 Z1936 38),(R Z5784 u117 117),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u57 Z2939 57),Z6830,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4331 u91 91),(R Z7596 u28 28),(R u76 Z520 76)⟩,⟨(R u120 Z1217 120),Z5256,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6087 u44 44),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3324,Z6921,Z3324,Z3324⟩⟩,⟨⟨Z690,(R Z4480 u107 107),(R (R Z7768 u28 28) u116 116),Z690⟩,⟨(R u127 Z1589 127),(R (R Z5475 u91 91) u107 107),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2408,Z6522,Z2408,Z2408⟩,⟨Z3566,Z7056,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3792,(R Z7290 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u26 (R u20 Z879 20) 26),Z4674,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1818,(R Z5643 u117 117),Z1818,Z1818⟩,⟨(R Z2660 u116 116),Z6771,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4094,Z7503,(R u7 Z344 7)⟩,⟨(R Z1097 u30 30),(R (R Z5025 u107 107) u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1995 7),Z5817,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),Z6848,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4356 u91 91) u117 117),(R Z7625 u116 116),(R u76 Z591 76)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5287,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2207,(R Z6194 u28 28),Z2207,Z2207⟩,⟨Z3378,Z6941,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z714 7),Z4507,(R Z7810 u116 116),(R u7 Z714 7)⟩,⟨Z1643,(R (R Z5499 u91 91) u117 117),Z1643,Z1643⟩,⟨(R (R Z2479 u44 44) u64 64),Z6606,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3610,Z7082,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3671,Z7153,(R u1 Z15 1)⟩,⟨Z774,(R Z4576 u117 117),Z774,Z774⟩,⟨(R u65 Z1698 65),(R Z5557 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),Z6714,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u38 Z265 38),Z3861,Z7329,(R u38 Z265 38)⟩,⟨(R (R Z967 u84 84) u91 91),Z4925,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1855,Z5687,Z1855,Z1855⟩,⟨Z2741,(R Z6796 u28 28),Z2741,Z2741⟩⟩,⟨⟨(R u65 Z422 65),Z4208,Z7546,(R u65 Z422 65)⟩,⟨(R u7 Z1135 7),(R Z5214 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2062 120),Z5962,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6874 u44 44),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z631,Z4399,(R Z7716 u116 116),Z631⟩,⟨Z1484,(R (R Z5427 u91 91) u117 117),Z1484,Z1484⟩,⟨(R Z2318 u46 46),Z6382,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3447,(R Z6988 u44 44),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3718,Z7189,(R u65 Z32 65)⟩,⟨Z800,(R (R Z4608 u107 107) u117 117),Z800,Z800⟩,⟨Z1736,Z5590,Z1736,Z1736⟩,⟨(R Z2582 u58 58),Z6732,(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u7 Z309 7),Z3923,Z7412,(R u7 Z309 7)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z4961 u91 91),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1908,Z5763,Z1908,Z1908⟩,⟨(R u120 Z2858 120),(R Z6814 u44 44),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u76 Z470 76),Z4247,Z7581,(R u76 Z470 76)⟩,⟨(R u71 Z1172 71),(R Z5238 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2102 57),Z6038,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 Z3254 127),Z6895,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z663,Z4440,(R Z7749 u28 28),Z663⟩,⟨Z1553,(R Z5449 u91 91),Z1553,Z1553⟩,⟨(R Z2347 u125 125),(R Z6442 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3519,(R Z7018 u44 44),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,Z7240,(R u65 Z66 65)⟩,⟨(R u65 Z849 65),Z4642,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1771,(R (R Z5621 u107 107) u117 117),Z1771,Z1771⟩,⟨Z2629,Z6753,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z331 71),Z4071,(R Z7472 u116 116),(R u71 Z331 71)⟩,⟨(R Z1073 u117 117),Z4996,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R u38 Z1946 38) u46 46),(R (R Z5792 u107 107) u117 117),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u57 Z2943 57),Z6834,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4336 u91 91) u107 107),Z7607,(R u76 Z579 76)⟩,⟨(R u120 Z1228 120),Z5271,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2173,Z6114,Z2173,Z2173⟩,⟨Z3337,Z6925,Z3337,Z3337⟩⟩,⟨⟨Z695,Z4486,Z7777,Z695⟩,⟨Z1606,(R Z5481 u91 91),Z1606,Z1606⟩,⟨Z2429,(R Z6542 u28 28),Z2429,Z2429⟩,⟨Z3572,Z7061,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3806,(R Z7297 u28 28),(R u20 Z157 20)⟩,⟨Z909,(R Z4680 u117 117),Z909,Z909⟩,⟨Z1824,Z5664,Z1824,Z1824⟩,⟨(R Z2664 u116 116),(R Z6775 u44 44),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4102,(R Z7510 u116 116),(R u71 Z364 71)⟩,⟨(R Z1102 u30 30),(R Z5032 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2010 71),(R Z5824 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6852 u44 44),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z595 76),Z4370,(R Z7630 u116 116),(R u76 Z595 76)⟩,⟨(R Z1363 u28 28),Z5293,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2213 u44 44),Z6246,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3386,(R Z6955 u44 44),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z722 7),(R Z4556 u107 107),Z7816,(R u7 Z722 7)⟩,⟨(R Z1654 u128 128),(R Z5512 u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2484,Z6626,Z2484,Z2484⟩,⟨Z3616,(R Z7097 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,Z7158,(R u65 Z20 65)⟩,⟨(R Z783 u12 12),Z4584,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1704 65),Z5566,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),Z6718,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z287,Z3866,(R Z7353 u28 28),Z287⟩,⟨(R u20 Z973 20),Z4930,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1865 u116 116),Z5693,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u62 Z2777 62),(R Z6802 u44 44),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4223,(R Z7559 u116 116),(R u65 Z430 65)⟩,⟨(R u7 Z1143 7),(R (R Z5218 u91 91) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2075 120),Z5975,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z6879 u44 44) u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z638,Z4404,(R Z7727 u44 44),Z638⟩,⟨(R Z1495 u125 125),(R (R Z5434 u91 91) u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2322,Z6398,Z2322,Z2322⟩,⟨Z3454,(R Z6996 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R Z7200 u116 116),(R u1 Z36 1)⟩,⟨Z804,Z4622,Z804,Z804⟩,⟨Z1752,(R Z5594 u117 117),Z1752,Z1752⟩,⟨Z2596,Z6737,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z318 71),Z3955,Z7417,(R u71 Z318 71)⟩,⟨Z1028,Z4971,Z1028,Z1028⟩,⟨(R (R Z1922 u102 102) u117 117),Z5769,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u127 Z2869 127),Z6818,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4316 u91 91),(R Z7588 u28 28),(R u76 Z481 76)⟩,⟨Z1182,(R Z5243 u117 117),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z6054,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6901,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4452,(R Z7753 u28 28),(R (R Z678 u30 30) u46 46)⟩,⟨Z1559,(R Z5465 u91 91),Z1559,Z1559⟩,⟨(R u126 Z2386 126),Z6462,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3530,(R Z7025 u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3776,(R (R Z7255 u28 28) u116 116),(R u65 Z70 65)⟩,⟨(R u65 Z856 65),Z4654,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1787,(R Z5628 u117 117),Z1787,Z1787⟩,⟨Z2637,Z6757,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z335 7),Z4082,(R Z7491 u28 28),(R u7 Z335 7)⟩,⟨Z1077,(R Z5012 u107 107),Z1077,Z1077⟩,⟨Z1977,(R (R Z5798 u107 107) u117 117),Z1977,Z1977⟩,⟨(R u57 Z2947 57),Z6838,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4341 u91 91),Z7613,(R u76 Z583 76)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5277 u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2183,Z6134,Z2183,Z2183⟩,⟨Z3352,Z6932,Z3352,Z3352⟩⟩,⟨⟨Z701,Z4492,(R Z7789 u116 116),Z701⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5486 u91 91),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u127 Z2437 127),(R (R Z6554 u28 28) u44 44),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3589,Z7069,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3823,Z7301,(R u76 Z185 76)⟩,⟨(R (R Z914 u84 84) u90 90),Z4688,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1831,(R Z5668 u117 117),Z1831,Z1831⟩,⟨(R u20 Z2670 20),Z6782,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4107 u117 117),(R Z7518 u44 44),(R u71 Z368 71)⟩,⟨Z1108,Z5040,Z1108,Z1108⟩,⟨(R u71 Z2018 71),(R Z5833 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,Z6858,Z3018,Z3018⟩⟩,⟨⟨Z599,Z4375,Z7654,Z599⟩,⟨(R u76 Z1439 76),Z5301,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2282,Z6318,Z2282,Z2282⟩,⟨Z3413,(R Z6961 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z736 71),Z4561,(R Z7825 u116 116),(R u71 Z736 71)⟩,⟨(R Z1658 u128 128),(R Z5523 u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2491,(R Z6646 u116 116),Z2491,Z2491⟩,⟨Z3620,(R Z7103 u44 44),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3696,(R Z7165 u116 116),(R u65 Z24 65)⟩,⟨(R u76 Z790 76),(R Z4594 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u38 Z1717 38),Z5572,(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨(R u121 Z2548 121),Z6723,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z296 u102 102),Z3875,(R Z7379 u44 44),(R Z296 u102 102)⟩,⟨(R u20 Z980 20),Z4935,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1869 u116 116),Z5700,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u62 Z2790 62),Z6806,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u26 Z446 26),Z4228,(R Z7568 u28 28),(R u26 Z446 26)⟩,⟨(R u7 Z1149 7),Z5227,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),Z5994,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6887,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z647,Z4415,(R (R Z7737 u28 28) u44 44),Z647⟩,⟨(R Z1499 u125 125),(R Z5438 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2330,Z6414,Z2330,Z2330⟩,⟨Z3465,Z7003,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,Z7216,(R u1 Z40 1)⟩,⟨(R u1 Z817 1),Z4627,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1760 u102 102),Z5611,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6742,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z322 71),Z4055,Z7436,(R u71 Z322 71)⟩,⟨Z1044,Z4979,Z1044,Z1044⟩,⟨(R u38 Z1928 38),(R Z5775 u117 117),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z6823,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨Z509,(R Z4322 u91 91),(R Z7592 u28 28),Z509⟩,⟨Z1196,Z5250,Z1196,Z1196⟩,⟨Z2145,Z6070,Z2145,Z2145⟩,⟨Z3317,Z6909,Z3317,Z3317⟩⟩,⟨⟨Z684,Z4464,(R (R Z7759 u28 28) u44 44),Z684⟩,⟨Z1581,(R (R Z5469 u91 91) u117 117),Z1581,Z1581⟩,⟨Z2401,Z6506,Z2401,Z2401⟩,⟨Z3545,Z7037,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3783,(R Z7276 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u26 Z873 26),Z4665,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1814,Z5636,Z1814,Z1814⟩,⟨Z2652,(R Z6762 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z339 7),(R Z4088 u107 107),Z7498,(R u7 Z339 7)⟩,⟨Z1088,Z5019,Z1088,Z1088⟩,⟨(R u7 Z1987 7),(R Z5805 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),(R Z6843 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4350 u91 91),(R Z7619 u44 44),(R u76 Z587 76)⟩,⟨(R u121 Z1280 121),(R (R Z5281 u107 107) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2188,(R Z6162 u116 116),Z2188,Z2188⟩,⟨Z3372,Z6937,Z3372,Z3372⟩⟩,⟨⟨Z705,(R Z4498 u117 117),(R Z7799 u44 44),Z705⟩,⟨Z1635,(R Z5492 u91 91),Z1635,Z1635⟩,⟨Z2454,Z6570,Z2454,Z2454⟩,⟨Z3595,Z7074,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3835,Z7308,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z922 20),Z4701,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1842 u44 44),(R Z5674 u107 107),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2680,Z6786,Z2680,Z2680⟩⟩,⟨⟨Z387,Z4116,(R Z7524 u28 28),Z387⟩,⟨Z1119,(R Z5047 u117 117),Z1119,Z1119⟩,⟨(R u71 Z2023 71),(R Z5843 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3032 57),Z6863,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z615,Z4384,(R (R Z7695 u28 28) u116 116),Z615⟩,⟨Z1464,(R Z5418 u91 91),Z1464,Z1464⟩,⟨(R u76 Z2286 76),Z6350,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3424,Z6965,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z745 71),Z4566,(R (R Z7838 u44 44) u116 116),(R u71 Z745 71)⟩,⟨(R u1 Z1668 1),Z5527,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2501 u128 128),(R Z6666 u116 116),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3647,(R Z7126 u116 116),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3656,Z7147,(R u1 Z6 1)⟩,⟨Z754,Z4572,Z754,Z754⟩,⟨(R u65 Z1692 65),(R Z5552 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,(R (R Z6694 u44 44) u116 116),Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3858,Z7325,(R u71 (R u65 Z232 65) 71)⟩,⟨Z935,(R Z4715 u117 117),Z935,Z935⟩,⟨Z1849,Z5682,Z1849,Z1849⟩,⟨Z2735,Z6793,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z415 65),Z4200,(R Z7537 u116 116),(R u65 Z415 65)⟩,⟨(R Z1128 u118 118),(R Z5210 u91 91),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u38 Z2045 38),(R Z5858 u117 117),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6869,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z626,Z4392,Z7713,Z626⟩,⟨Z1476,(R Z5424 u91 91),Z1476,Z1476⟩,⟨Z2308,Z6370,Z2308,Z2308⟩,⟨Z3443,(R Z6978 u44 44),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3713,Z7175,(R u65 Z29 65)⟩,⟨(R u76 Z797 76),(R Z4602 u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1726,(R Z5582 u117 117),Z1726,Z1726⟩,⟨Z2576,Z6728,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z305 7),Z3881,(R Z7401 u28 28),(R u7 Z305 7)⟩,⟨(R (R u20 Z991 20) u28 28),(R (R Z4957 u91 91) u107 107),(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨(R u38 Z1876 38),(R Z5759 u107 107),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R (R Z2849 u56 56) u63 63),Z6811,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u26 Z460 26),Z4236,(R Z7578 u28 28),(R u26 Z460 26)⟩,⟨(R u71 Z1167 71),Z5233,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2097 57),Z6018,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3206 126),Z6892,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z653,Z4432,(R Z7745 u28 28),Z653⟩,⟨(R u126 Z1542 126),(R Z5446 u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2344 u125 125),(R Z6434 u44 44),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3473,Z7015,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R Z7225 u116 116),(R u65 Z63 65)⟩,⟨(R u65 Z843 65),(R Z4635 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,(R Z5618 u107 107),Z1765,Z1765⟩,⟨Z2620,Z6749,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z328 71),Z4067,Z7461,(R u71 Z328 71)⟩,⟨Z1060,Z4992,Z1060,Z1060⟩,⟨(R u38 Z1937 38),(R Z5789 u107 107),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z2940 57),Z6831,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4332 u91 91),Z7598,(R (R Z545 u91 91) u107 107)⟩,⟨Z1222,(R Z5268 u107 107),Z1222,Z1222⟩,⟨Z2164,Z6090,Z2164,Z2164⟩,⟨Z3326,(R Z6922 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z691,Z4482,Z7769,Z691⟩,⟨(R u127 Z1594 127),(R (R Z5476 u91 91) u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2423,(R Z6526 u116 116),Z2423,Z2423⟩,⟨Z3568,(R Z7058 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3801,Z7293,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u26 Z881 26),Z4675,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1819,Z5645,Z1819,Z1819⟩,⟨(R Z2661 u116 116),Z6772,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4098,Z7504,(R u71 Z361 71)⟩,⟨(R Z1098 u30 30),(R Z5027 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1996 7),(R Z5819 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z6849,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4362 u91 91),(R Z7627 u44 44),(R u76 Z592 76)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5288 u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2208,Z6202,Z2208,Z2208⟩,⟨Z3382,(R Z6944 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z716 7),Z4508,(R Z7812 u44 44),(R u7 Z716 7)⟩,⟨Z1644,(R Z5501 u91 91),Z1644,Z1644⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6610,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3613,Z7084,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3672,(R Z7154 u44 44),(R u1 Z16 1)⟩,⟨Z778,Z4581,Z778,Z778⟩,⟨(R u65 Z1700 65),Z5560,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2522 57),Z6715,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u38 Z266 38),Z3862,Z7331,(R u38 Z266 38)⟩,⟨(R (R Z968 u84 84) u91 91),Z4927,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1857,Z5688,Z1857,Z1857⟩,⟨Z2743,Z6799,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z424 65),Z4214,Z7547,(R u65 Z424 65)⟩,⟨(R u7 Z1137 7),(R Z5215 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 Z2064 120),Z5963,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6875,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z632,Z4400,(R Z7719 u44 44),Z632⟩,⟨Z1485,(R Z5429 u91 91),Z1485,Z1485⟩,⟨(R Z2319 u46 46),(R Z6386 u44 44),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3449,(R Z6990 u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,(R Z7192 u28 28),(R u65 Z33 65)⟩,⟨(R u76 Z801 76),(R Z4614 u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1740,Z5591,Z1740,Z1740⟩,⟨(R Z2584 u58 58),Z6733,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z310 7),Z3927,(R Z7413 u28 28),(R u7 Z310 7)⟩,⟨Z1023,(R (R Z4962 u91 91) u117 117),Z1023,Z1023⟩,⟨(R Z1919 u102 102),(R Z5764 u117 117),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 (R u120 Z2859 120) 127),Z6815,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨Z473,Z4248,(R Z7584 u44 44),Z473⟩,⟨(R u71 Z1174 71),Z5239,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),Z6042,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 Z3255 127),Z6896,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4446,(R (R Z7750 u28 28) u44 44),(R (R Z675 u30 30) u46 46)⟩,⟨Z1554,(R (R Z5450 u91 91) u117 117),Z1554,Z1554⟩,⟨(R u126 Z2377 126),Z6446,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3524,(R Z7020 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R Z7248 u28 28),(R u65 Z67 65)⟩,⟨(R u65 Z851 65),Z4643,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1773,(R Z5623 u107 107),Z1773,Z1773⟩,⟨Z2632,(R Z6754 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z332 71),Z4072,(R Z7481 u116 116),(R u71 Z332 71)⟩,⟨(R Z1074 u117 117),Z4997,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z5794 u107 107),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u57 Z2944 57),(R Z6835 u44 44),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4338 u91 91),Z7609,(R u76 Z580 76)⟩,⟨(R Z1229 u84 84),Z5272,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2175,Z6119,Z2175,Z2175⟩,⟨Z3339,Z6926,Z3339,Z3339⟩⟩,⟨⟨Z696,Z4489,(R Z7778 u44 44),Z696⟩,⟨Z1614,(R Z5482 u91 91),Z1614,Z1614⟩,⟨(R u127 Z2430 127),(R Z6543 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3574,Z7062,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3808,Z7298,(R u20 Z160 20)⟩,⟨(R (R Z911 u84 84) u90 90),Z4685,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1825,Z5665,Z1825,Z1825⟩,⟨Z2665,Z6779,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z365 71),Z4103,(R Z7512 u28 28),(R u71 Z365 71)⟩,⟨Z1103,Z5034,Z1103,Z1103⟩,⟨(R u71 Z2012 71),Z5826,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6854 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z596 76),Z4371,(R Z7639 u44 44),(R u76 Z596 76)⟩,⟨(R Z1364 u28 28),(R Z5294 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2279,Z6270,Z2279,Z2279⟩,⟨Z3388,(R Z6957 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z723 7),Z4558,(R Z7821 u116 116),(R u7 Z723 7)⟩,⟨(R Z1655 u128 128),Z5516,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2485,Z6634,Z2485,Z2485⟩,⟨Z3617,Z7098,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R Z7159 u44 44),(R u65 Z21 65)⟩,⟨(R u76 Z785 76),(R Z4590 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1706,Z5567,Z1706,Z1706⟩,⟨(R u121 Z2541 121),Z6719,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z290,Z3868,(R Z7359 u28 28),Z290⟩,⟨(R u20 Z974 20),Z4931,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1866,(R Z5694 u117 117),Z1866,Z1866⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6803,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4224,(R (R Z7562 u44 44) u116 116),(R u65 Z431 65)⟩,⟨(R u7 Z1145 7),(R Z5220 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2076 120),Z5978,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6880 u44 44),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z641,(R Z4406 u117 117),(R (R Z7728 u44 44) u116 116),Z641⟩,⟨(R Z1496 u125 125),(R Z5435 u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2323,Z6406,Z2323,Z2323⟩,⟨Z3455,(R Z6998 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,Z7202,(R u1 Z37 1)⟩,⟨Z808,Z4623,Z808,Z808⟩,⟨Z1754,Z5596,Z1754,Z1754⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6738 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z319 71),Z3966,(R Z7419 u44 44),(R u71 Z319 71)⟩,⟨Z1032,Z4972,Z1032,Z1032⟩,⟨(R Z1923 u117 117),(R Z5770 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 Z2914 120),Z6820,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z484,(R Z4318 u91 91),(R Z7589 u28 28),Z484⟩,⟨Z1184,Z5245,Z1184,Z1184⟩,⟨(R u121 Z2128 121),Z6058,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6903,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z679,(R Z4454 u117 117),(R Z7754 u28 28),Z679⟩,⟨Z1564,(R Z5466 u91 91),Z1564,Z1564⟩,⟨(R u126 Z2390 126),Z6470,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3531,Z7026,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3778,Z7267,(R u65 Z71 65)⟩,⟨Z864,Z4655,Z864,Z864⟩,⟨Z1788,Z5630,Z1788,Z1788⟩,⟨Z2638,Z6759,Z2638,Z2638⟩⟩,⟨⟨(R u7 Z336 7),Z4083,Z7494,(R u7 Z336 7)⟩,⟨Z1079,Z5015,Z1079,Z1079⟩,⟨(R u7 Z1981 7),(R Z5800 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6839 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4342 u91 91),(R Z7614 u44 44),(R u76 Z584 76)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5278 u107 107),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2185,Z6138,Z2185,Z2185⟩,⟨Z3353,Z6933,Z3353,Z3353⟩⟩,⟨⟨Z702,Z4494,(R Z7791 u44 44),Z702⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5488 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2441 127),(R Z6558 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3591,Z7070,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3824,Z7302,(R Z190 u84 84)⟩,⟨(R Z915 u90 90),(R Z4694 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1834,Z5670,Z1834,Z1834⟩,⟨Z2674,(R Z6783 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z369 71),(R Z4108 u117 117),(R Z7520 u116 116),(R u71 Z369 71)⟩,⟨Z1113,Z5042,Z1113,Z1113⟩,⟨(R u71 Z2019 71),Z5838,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),(R Z6859 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z602,Z4376,(R Z7671 u116 116),Z602⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5303 u117 117),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u76 Z2283 76),Z6330,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3415,Z6962,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z739 71),Z4563,(R (R Z7828 u44 44) u116 116),(R u71 Z739 71)⟩,⟨Z1659,Z5524,Z1659,Z1659⟩,⟨Z2493,Z6650,Z2493,Z2493⟩,⟨Z3632,(R Z7105 u116 116),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R (R Z7168 u44 44) u116 116),(R u65 Z25 65)⟩,⟨(R u76 Z791 76),(R Z4595 u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u38 Z1718 38),(R Z5573 u117 117),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R Z2556 u117 117),Z6724,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R Z297 u102 102),Z3876,(R Z7390 u116 116),(R Z297 u102 102)⟩,⟨(R u20 Z982 20),(R Z4952 u91 91),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1870 u116 116),(R Z5703 u117 117),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6807,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨Z447,Z4231,Z7569,Z447⟩,⟨(R u71 Z1158 71),Z5228,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),Z5998,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6888,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z649,Z4416,(R (R Z7739 u28 28) u116 116),Z649⟩,⟨(R u126 Z1530 126),(R (R Z5439 u91 91) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2334,Z6418,Z2334,Z2334⟩,⟨Z3469,Z7004,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3753,(R Z7217 u28 28),(R u1 Z43 1)⟩,⟨(R u1 Z823 1),Z4628,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1761 u102 102),Z5612,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2613,Z6743,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z324 71),Z4056,(R Z7442 u116 116),(R u71 Z324 71)⟩,⟨Z1046,(R Z4982 u107 107),Z1046,Z1046⟩,⟨(R u38 Z1930 38),Z5777,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z6824,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨Z512,(R Z4323 u91 91),(R (R Z7593 u28 28) u44 44),Z512⟩,⟨(R Z1206 u56 56),Z5252,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6074,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3319,Z6918,Z3319,Z3319⟩⟩,⟨⟨Z686,Z4474,(R (R Z7761 u28 28) u116 116),Z686⟩,⟨Z1582,(R Z5471 u91 91),Z1582,Z1582⟩,⟨Z2402,Z6510,Z2402,Z2402⟩,⟨Z3550,(R Z7051 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3784,Z7280,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u26 (R u20 Z875 20) 26),Z4666,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R Z1815 u107 107),Z5638,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2656,Z6764,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z341 7),Z4090,(R Z7499 u116 116),(R u7 Z341 7)⟩,⟨Z1089,(R Z5021 u107 107),Z1089,Z1089⟩,⟨(R u7 Z1990 7),(R (R Z5807 u107 107) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),(R (R Z6844 u28 28) u44 44),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4351 u91 91),(R Z7621 u116 116),(R u76 Z588 76)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5283 u107 107),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2200,Z6178,Z2200,Z2200⟩,⟨Z3373,Z6938,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z707 7),(R Z4500 u117 117),Z7800,(R u7 Z707 7)⟩,⟨Z1637,(R Z5494 u91 91),Z1637,Z1637⟩,⟨Z2463,Z6574,Z2463,Z2463⟩,⟨Z3596,Z7075,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3837,Z7320,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z924 20),Z4702,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z1844 u44 44),(R Z5675 u107 107),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u20 Z2681 20),Z6787,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4195 u91 91),(R Z7525 u28 28),(R u1 Z389 1)⟩,⟨(R Z1124 u118 118),Z5049,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2030,Z5845,Z2030,Z2030⟩,⟨(R u57 Z3033 57),Z6864,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z618,(R Z4386 u107 107),(R Z7703 u116 116),Z618⟩,⟨(R Z1469 u30 30),(R Z5419 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u76 Z2287 76),Z6354,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3425,Z6968,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z746 71),Z4567,(R Z7842 u116 116),(R u71 Z746 71)⟩,⟨(R u1 Z1669 1),(R Z5528 u117 117),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2503 u128 128),Z6670,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3649,(R Z7131 u28 28),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3658,(R Z7148 u44 44),(R u1 Z7 1)⟩,⟨Z758,(R Z4574 u117 117),Z758,Z758⟩,⟨(R u65 Z1694 65),(R Z5554 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),(R Z6702 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3859,Z7326,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4716 u117 117),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1851,(R Z5683 u117 117),Z1851,Z1851⟩,⟨Z2738,Z6794,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z418 65),Z4203,Z7540,(R u65 Z418 65)⟩,⟨Z1129,(R Z5212 u91 91),Z1129,Z1129⟩,⟨(R Z2055 u56 56),(R Z5864 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3071,(R Z6870 u44 44),Z3071,Z3071⟩⟩,⟨⟨Z628,Z4396,(R Z7714 u44 44),Z628⟩,⟨Z1479,(R Z5425 u91 91),Z1479,Z1479⟩,⟨Z2310,Z6374,Z2310,Z2310⟩,⟨Z3445,(R Z6980 u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3715,Z7176,(R u65 Z30 65)⟩,⟨Z798,(R Z4603 u107 107),Z798,Z798⟩,⟨(R u38 Z1729 38),Z5588,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2579,(R Z6729 u116 116),Z2579,Z2579⟩⟩,⟨⟨(R u7 Z306 7),(R Z3914 u91 91),(R Z7409 u116 116),(R u7 Z306 7)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4958 u91 91),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u38 Z1879 38),Z5761,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R Z2850 u56 56) u63 63),Z6812,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4239 u117 117),Z7579,(R Z462 u12 12)⟩,⟨(R u71 Z1169 71),Z5235,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2099 57),(R Z6022 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3209 126),Z6893,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z654,(R Z4434 u107 107),(R (R Z7746 u28 28) u116 116),Z654⟩,⟨(R u126 Z1546 126),(R Z5447 u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2345 u125 125),(R Z6435 u44 44),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3509,Z7016,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,Z7227,(R u65 Z64 65)⟩,⟨(R u65 Z845 65),(R Z4636 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1767,(R Z5619 u107 107),Z1767,Z1767⟩,⟨Z2623,Z6750,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z329 71),Z4068,(R Z7466 u116 116),(R u71 Z329 71)⟩,⟨Z1070,(R Z4993 u107 107),Z1070,Z1070⟩,⟨(R u38 Z1940 38),(R Z5790 u107 107),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u57 Z2941 57),Z6832,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4334 u91 91) u107 107),Z7599,(R u76 Z573 76)⟩,⟨(R u120 Z1223 120),Z5269,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2167,(R Z6094 u116 116),Z2167,Z2167⟩,⟨Z3327,Z6923,Z3327,Z3327⟩⟩,⟨⟨Z692,Z4483,(R Z7772 u44 44),Z692⟩,⟨(R u127 Z1595 127),(R (R (R Z5477 u91 91) u107 107) u117 117),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2426 u63 63),(R Z6534 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3569,Z7059,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3803,Z7294,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u26 Z882 26),Z4676,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1821,(R Z5648 u117 117),Z1821,Z1821⟩,⟨(R Z2662 u116 116),Z6773,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4099,Z7506,(R u71 Z362 71)⟩,⟨(R Z1100 u30 30),Z5030,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1997 7),Z5821,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),Z6850,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4363 u91 91),(R (R Z7628 u44 44) u116 116),(R u76 Z593 76)⟩,⟨Z1353,Z5290,Z1353,Z1353⟩,⟨(R Z2210 u44 44),(R Z6226 u116 116),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3384,Z6946,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z719 7),(R Z4554 u107 107),(R (R Z7813 u44 44) u116 116),(R u7 Z719 7)⟩,⟨Z1646,(R (R Z5504 u91 91) u117 117),Z1646,Z1646⟩,⟨Z2481,(R Z6614 u44 44),Z2481,Z2481⟩,⟨Z3614,Z7095,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3674,Z7155,(R u1 Z18 1)⟩,⟨(R Z779 u12 12),Z4582,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1701 65),(R Z5562 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2524 57),Z6716,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u38 Z267 38),Z3863,Z7337,(R u38 Z267 38)⟩,⟨(R Z969 u91 91),(R Z4928 u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1859,(R Z5689 u117 117),Z1859,Z1859⟩,⟨Z2744,Z6800,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z427 65),Z4215,(R Z7548 u44 44),(R u65 Z427 65)⟩,⟨(R u7 Z1139 7),(R Z5216 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 Z2073 120),Z5970,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6876 u116 116),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z635,Z4402,(R Z7723 u44 44),Z635⟩,⟨Z1487,(R Z5431 u91 91),Z1487,Z1487⟩,⟨(R Z2320 u46 46),Z6390,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3451,(R Z6993 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,Z7193,(R u65 Z34 65)⟩,⟨(R u76 Z802 76),(R Z4615 u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1741,Z5592,Z1741,Z1741⟩,⟨(R Z2585 u58 58),Z6734,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z3935,Z7414,(R u7 Z316 7)⟩,⟨Z1024,(R Z4964 u91 91),Z1024,Z1024⟩,⟨(R (R Z1920 u102 102) u117 117),Z5766,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z6816 u116 116),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4314 u91 91),Z7585,(R u76 Z477 76)⟩,⟨(R u71 Z1175 71),Z5241,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),Z6046,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 Z3256 127),(R Z6897 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4450,(R Z7751 u28 28),(R (R Z676 u30 30) u46 46)⟩,⟨Z1555,(R Z5452 u91 91),Z1555,Z1555⟩,⟨(R u126 Z2380 126),Z6450,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3527,(R Z7023 u44 44),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R Z7250 u28 28),(R u65 Z68 65)⟩,⟨(R u65 Z853 65),Z4644,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1779,Z5626,Z1779,Z1779⟩,⟨Z2634,Z6755,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z333 71),Z4074,Z7489,(R u71 Z333 71)⟩,⟨(R Z1075 u117 117),(R Z4998 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R u38 Z1949 38) u46 46),(R Z5796 u107 107),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u57 Z2945 57),Z6836,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4339 u91 91),(R Z7610 u116 116),(R u76 Z581 76)⟩,⟨Z1235,(R Z5273 u117 117),Z1235,Z1235⟩,⟨Z2177,Z6126,Z2177,Z2177⟩,⟨Z3341,Z6927,Z3341,Z3341⟩⟩,⟨⟨Z699,Z4490,(R Z7780 u116 116),Z699⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5483 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2431,(R Z6547 u28 28),Z2431,Z2431⟩,⟨Z3575,Z7063,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3809,Z7299,(R Z163 u12 12)⟩,⟨(R (R Z912 u84 84) u90 90),Z4686,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1828,Z5666,Z1828,Z1828⟩,⟨Z2668,Z6780,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z366 71),Z4104,Z7515,(R u71 Z366 71)⟩,⟨Z1105,Z5037,Z1105,Z1105⟩,⟨(R u71 Z2013 71),(R Z5828 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6856,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z597 76),Z4372,(R Z7641 u116 116),(R u76 Z597 76)⟩,⟨(R Z1365 u28 28),Z5296,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2280,Z6294,Z2280,Z2280⟩,⟨Z3390,Z6959,Z3390,Z3390⟩⟩,⟨⟨Z728,Z4559,Z7822,Z728⟩,⟨(R Z1656 u128 128),(R Z5517 u117 117),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2487,(R Z6638 u44 44),Z2487,Z2487⟩,⟨Z3618,Z7100,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R Z7161 u116 116),(R u65 Z22 65)⟩,⟨Z787,(R Z4591 u107 107),Z787,Z787⟩,⟨Z1712,(R Z5568 u117 117),Z1712,Z1712⟩,⟨(R u121 Z2542 121),Z6720,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z294,Z3873,Z7364,Z294⟩,⟨(R u20 Z976 20),Z4932,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1867 u116 116),Z5696,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u62 Z2781 62),(R Z6804 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z436,Z4226,(R Z7564 u116 116),Z436⟩,⟨(R u7 Z1146 7),Z5223,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2078 u102 102),Z5986,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R Z3120 u128 128),(R Z6881 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z644,(R Z4408 u117 117),(R Z7732 u116 116),Z644⟩,⟨(R Z1497 u125 125),(R Z5436 u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2325,(R Z6410 u28 28),Z2325,Z2325⟩,⟨Z3456,(R (R Z6999 u28 28) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,Z7203,(R u1 Z38 1)⟩,⟨Z811,Z4625,Z811,Z811⟩,⟨Z1758,(R Z5608 u107 107),Z1758,Z1758⟩,⟨(R (R Z2608 u116 116) u118 118),Z6740,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z320 71),Z3967,Z7420,(R u71 Z320 71)⟩,⟨Z1038,(R Z4975 u117 117),Z1038,Z1038⟩,⟨(R u38 Z1925 38),Z5772,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),Z6821,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4319 u91 91),(R Z7590 u28 28),(R Z491 u90 90)⟩,⟨(R u20 Z1187 20),Z5248,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2131 u107 107),(R Z6062 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6905,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z680,Z4462,(R (R Z7757 u28 28) u116 116),Z680⟩,⟨(R Z1577 u63 63),(R Z5467 u91 91),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2393 126),(R Z6494 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3533,(R Z7029 u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z88,Z3780,Z7272,Z88⟩,⟨(R u26 (R u20 Z866 20) 26),Z4656,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1797,Z5633,Z1797,Z1797⟩,⟨Z2639,(R Z6760 u44 44),Z2639,Z2639⟩⟩,⟨⟨(R u7 Z337 7),(R Z4086 u107 107),Z7496,(R u7 Z337 7)⟩,⟨Z1082,Z5016,Z1082,Z1082⟩,⟨(R u7 Z1984 7),(R Z5802 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),(R Z6840 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4343 u91 91),Z7615,(R u76 Z585 76)⟩,⟨(R u57 Z1248 57),(R Z5279 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2186,Z6146,Z2186,Z2186⟩,⟨Z3355,Z6934,Z3355,Z3355⟩⟩,⟨⟨Z703,Z4495,(R (R Z7792 u44 44) u116 116),Z703⟩,⟨Z1633,(R Z5489 u91 91),Z1633,Z1633⟩,⟨(R u127 Z2443 127),(R (R Z6562 u28 28) u116 116),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3593,(R Z7072 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z194,Z3830,(R Z7305 u116 116),Z194⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4695 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1837,(R Z5672 u107 107),Z1837,Z1837⟩,⟨(R u20 Z2675 20),Z6784,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z370 71),Z4114,Z7521,(R u71 Z370 71)⟩,⟨Z1114,(R Z5043 u117 117),Z1114,Z1114⟩,⟨(R u71 Z2021 71),(R Z5839 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3021 57),Z6860,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z605,Z4382,(R Z7676 u116 116),Z605⟩,⟨Z1447,Z5305,Z1447,Z1447⟩,⟨(R u76 Z2284 76),(R Z6334 u44 44),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3417,Z6963,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z740 71),Z4564,(R Z7830 u116 116),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),Z5525,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2495,Z6654,Z2495,Z2495⟩,⟨Z3642,Z7106,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R Z7170 u116 116),(R u65 Z26 65)⟩,⟨Z794,(R Z4596 u107 107),Z794,Z794⟩,⟨(R u38 Z1723 38),Z5575,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2560,Z6725,Z2560,Z2560⟩⟩,⟨⟨(R Z298 u102 102),Z3877,Z7398,(R Z298 u102 102)⟩,⟨(R u20 Z983 20),(R Z4953 u91 91),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1871,(R Z5754 u107 107),Z1871,Z1871⟩,⟨Z2825,(R Z6808 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u26 Z450 26),Z4232,Z7571,(R u26 Z450 26)⟩,⟨(R u71 Z1161 71),Z5229,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2091 57),Z6002,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 Z3181 62),Z6889,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z650,Z4422,(R Z7741 u28 28),Z650⟩,⟨(R u126 Z1535 126),(R Z5441 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2336,Z6422,Z2336,Z2336⟩,⟨Z3470,(R Z7007 u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3754,Z7218,(R u1 Z44 1)⟩,⟨(R u1 Z825 1),Z4630,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1762,(R Z5613 u117 117),Z1762,Z1762⟩,⟨Z2616,(R Z6744 u44 44),Z2616,Z2616⟩⟩,⟨⟨(R u71 Z325 71),(R Z4062 u91 91),(R Z7446 u28 28),(R u71 Z325 71)⟩,⟨Z1050,Z4986,Z1050,Z1050⟩,⟨(R u38 Z1931 38),(R Z5779 u117 117),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R Z6827 u116 116),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4324 u91 91),(R Z7594 u28 28),(R Z514 u12 12)⟩,⟨Z1210,Z5253,Z1210,Z1210⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6078,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3321,Z6919,Z3321,Z3321⟩⟩,⟨⟨Z687,Z4476,(R (R (R Z7764 u28 28) u44 44) u116 116),Z687⟩,⟨(R u127 Z1583 127),(R (R Z5473 u91 91) u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2405,Z6514,Z2405,Z2405⟩,⟨Z3563,Z7054,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3786,(R Z7285 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z877 20),Z4667,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1816 u107 107),(R Z5639 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2657,Z6766,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z342 7),Z4091,Z7501,(R u7 Z342 7)⟩,⟨Z1092,(R Z5022 u107 107),Z1092,Z1092⟩,⟨(R u7 Z1992 7),(R Z5809 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),(R Z6845 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4352 u91 91),Z7622,(R u76 Z589 76)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5285,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2202,Z6183,Z2202,Z2202⟩,⟨Z3375,Z6939,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z710 7),Z4505,(R Z7801 u116 116),(R u7 Z710 7)⟩,⟨Z1638,(R (R Z5495 u91 91) u117 117),Z1638,Z1638⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6594 u116 116),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3606,Z7076,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3840,Z7321,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z926 20),Z4703,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1845,(R (R Z5676 u107 107) u117 117),Z1845,Z1845⟩,⟨(R u20 Z2682 20),Z6788,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4196 u91 91),(R Z7528 u28 28),(R u1 Z392 1)⟩,⟨(R Z1125 u118 118),(R Z5052 u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u38 Z2032 38),(R Z5848 u117 117),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u57 Z3034 57),(R Z6865 u44 44),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z620,(R Z4387 u107 107),Z7705,Z620⟩,⟨(R Z1470 u30 30),(R Z5421 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u76 Z2288 76),Z6358,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3427,(R Z6969 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z748 71),Z4568,(R (R Z7844 u44 44) u116 116),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),Z5530,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2504 u128 128),(R Z6674 u44 44),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3651,(R Z7132 u28 28),Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40064 ok40064)
