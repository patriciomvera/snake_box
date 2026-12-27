import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s25712 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026920777309929524) (lf 155653) (lf 155653)) (node (lf 12550824099) (lf 15034171498) (lf 12550824099) (lf 12550824099)) (node (lf 128108474425509) (lf 101166075904008) (lf 128108474425509) (lf 128108474425509)) (node (lf 3441003) (lf 909828291610361904) (lf 3441003) (lf 3441003))) (node (node (lf 1543675923) (lf 954868686333149238) (lf 1543675923) (lf 1543675923)) (node (lf 105565935583414) (lf 138004682096648) (lf 105565935583414) (lf 105565935583414)) (node (lf 974899) (lf 693631314334793740) (lf 974899) (lf 974899)) (lf 1035930175722176523)) (node (node (lf 4228128799) (lf 116560715825210) (lf 4228128799) (lf 4228128799)) (node (lf 126457260597442) (lf 1130534359360454692) (lf 126457260597442) (lf 126457260597442)) (node (lf 1720444884563509310) (lf 999880487445659668) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 918834389742698520)) (node (node (lf 10994520700901422022666) (lf 1035944475950366792) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1745107) (lf 138001863344196) (lf 1745107) (lf 1745107)) (node (lf 3440941) (lf 7453250305681208459296) (lf 3440941) (lf 3440941)) (lf 119858310578220))) (node (node (node (lf 872488965) (lf 1035933474257109044) (lf 872488965) (lf 872488965)) (node (lf 105015777091751) (lf 125359358984292) (lf 105015777091751) (lf 105015777091751)) (node (lf 128108608643271) (lf 101166881308680) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424633) (lf 909831590682116158) (lf 3424633) (lf 3424633))) (node (node (lf 954846693886673028) (lf 119860459126838) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9445602264933595545776) (lf 1130534358286712852) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 2056371) (lf 1044931879968833548) (lf 2056371) (lf 2056371)) (lf 126457528238091)) (node (node (lf 1335331) (lf 102263037968442) (lf 1335331) (lf 1335331)) (node (lf 114362699792580) (lf 134705745018918) (lf 114362699792580) (lf 114362699792580)) (node (lf 3514795) (lf 909818389160312854) (lf 3514795) (lf 3514795)) (lf 954868684319883288)) (node (node (lf 1351106279510409228) (lf 1035937873914544200) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 135254830104774) (lf 134705745363024) (lf 135254830104774) (lf 135254830104774)) (node (lf 3211583) (lf 747687704002871332) (lf 3211583) (lf 3211583)) (lf 837764095804915756))) (node (node (node (lf 319495) (lf 125358553464884) (lf 319495) (lf 319495)) (node (lf 1116998273120780440) (lf 134700106678280) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 136904835915977) (lf 111056580591624) (lf 136904835915977) (lf 136904835915977)) (node (lf 900803493189845003) (lf 127556637098054) (lf 900803493189845003) (lf 900803493189845003))) (node (node (lf 18143619751945) (lf 119858982273078) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235375299) (lf 1130494776270176282) (lf 15235375299) (lf 15235375299)) (node (lf 2040055) (lf 6051225691885624573972) (lf 2040055) (lf 2040055)) (lf 136354475212811)) (node (node (lf 6778298403) (lf 1035944475413495872) (lf 6778298403) (lf 6778298403)) (node (lf 130306155323595) (lf 1130507971886301232) (lf 130306155323595) (lf 130306155323595)) (node (lf 3490067) (lf 909835981346619414) (lf 3490067) (lf 3490067)) (lf 119860995751960)) (node (node (lf 8707655931444491223180) (lf 15034056810) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1826911) (lf 76971719622664) (lf 1826911) (lf 1826911)) (node (lf 3162439) (lf 1044949473765752868) (lf 3162439) (lf 3162439)) (lf 1026932876770050092))) (node (node (node (lf 13691617421) (lf 1035953265466703924) (lf 13691617421) (lf 13691617421)) (node (lf 9224227823600260169882) (lf 138001460477960) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449960551) (lf 7305577262904345001996) (lf 7449960551) (lf 7449960551)) (lf 13690634247)) (node (node (lf 14631002258) (lf 1008911882130030650) (lf 14631002258) (lf 14631002258)) (node (lf 125907840311429) (lf 1130500274231050272) (lf 125907840311429) (lf 125907840311429)) (node (lf 1153058410180968632) (lf 6494001592850987663380) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 8412490000317058220056)) (node (node (lf 1368103) (lf 1026926275271098432) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 134702926594110) (lf 6375989323) (lf 6375989323)) (node (lf 3162407) (lf 792718202718519322) (lf 3162407) (lf 3162407)) (lf 123155503890456)) (node (node (lf 4362477613) (lf 125359359688804) (lf 4362477613) (lf 4362477613)) (node (lf 6778806339) (lf 90162369576968) (lf 6778806339) (lf 6778806339)) (node (lf 3244383) (lf 891803991590617126) (lf 3244383) (lf 3244383)) (lf 1117015864433901612)))) (node (node (node (node (lf 548875) (lf 900822184887795764) (lf 548875) (lf 548875)) (node (lf 169328347856916) (lf 125358956167268) (lf 169328347856916) (lf 169328347856916)) (node (lf 128108474179749) (lf 127554354970632) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309935) (lf 7453367408067613327408) (lf 3309935) (lf 3309935))) (node (node (lf 10403094675) (lf 8486367065097252634678) (lf 10403094675) (lf 10403094675)) (node (lf 175926223028256) (lf 1103478675124649996) (lf 175926223028256) (lf 175926223028256)) (node (lf 1666396739890462770) (lf 7453205258689818394636) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 112163071459339)) (node (node (lf 4228112407) (lf 119859250544698) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 138001058676774) (lf 40136939708425) (lf 40136939708425)) (node (lf 17248821441) (lf 909811792090447894) (lf 17248821441) (lf 17248821441)) (lf 819738702179123224)) (node (node (lf 12550774955) (lf 123159933681736) (lf 12550774955) (lf 12550774955)) (node (lf 1794259) (lf 1103496271203270726) (lf 1794259) (lf 1794259)) (node (lf 3391797) (lf 1044931881311010848) (lf 3391797) (lf 3391797)) (lf 1116987273641361452))) (node (node (node (lf 2483134469) (lf 116561654906932) (lf 2483134469) (lf 2483134469)) (node (lf 1107989974287311026) (lf 15033417834) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 128108608413863) (lf 96762929217544) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539321) (lf 127557308973136) (lf 3539321) (lf 3539321))) (node (node (lf 84022336846697872777953286) (lf 119860995997750) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4765294659) (lf 138000118136854) (lf 4765294659) (lf 4765294659)) (node (lf 9224480056518695862450) (lf 855760900920426508) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 14631469063)) (node (node (lf 3422871587) (lf 981894682815037504) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 1130507971483648042) (lf 1663051) (lf 1663051)) (node (lf 3227913) (lf 93464394285078) (lf 3227913) (lf 3227913)) (lf 8486367048604578218008)) (node (node (lf 95119232770189) (lf 125358554316900) (lf 95119232770189) (lf 95119232770189)) (node (lf 16510599366) (lf 134706147213400) (lf 16510599366) (lf 16510599366)) (node (lf 3326271) (lf 765702102512386084) (lf 3326271) (lf 3326271)) (lf 981890283426283564))) (node (node (node (lf 4899151881) (lf 14228111412) (lf 4899151881) (lf 4899151881)) (node (lf 34638576050203) (lf 137999044263944) (lf 34638576050203) (lf 34638576050203)) (node (lf 128108541542600) (lf 15569977352) (lf 128108541542600) (lf 128108541542600)) (node (lf 864785690750451723) (lf 127557308186704) (lf 864785690750451723) (lf 864785690750451723))) (node (node (lf 10330573015638421454868) (lf 1026920777712959542) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11953940559313576148996) (lf 1130507970409906202) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2023607) (lf 7231817312605183361044) (lf 2023607) (lf 2023607)) (lf 1117018059967332363)) (node (node (lf 6778363941) (lf 123159933616192) (lf 6778363941) (lf 6778363941)) (node (lf 130306155323589) (lf 1130512369932877872) (lf 130306155323589) (lf 130306155323589)) (node (lf 3277079) (lf 15569977366) (lf 3277079) (lf 3277079)) (lf 116558433959960)) (node (node (lf 1450155) (lf 1117018065604640868) (lf 1450155) (lf 1450155)) (node (lf 15101321435) (lf 720657306387382280) (lf 15101321435) (lf 15101321435)) (node (lf 3293511) (lf 7453250308979743342630) (lf 3293511) (lf 3293511)) (lf 123159530799148))) (node (node (node (lf 9961593097067841011718) (lf 136347495776308) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 105565801365676) (lf 138001997414408) (lf 105565801365676) (lf 105565801365676)) (node (lf 7449927759) (lf 8191020978444014092300) (lf 7449927759) (lf 7449927759)) (lf 125351036878855)) (node (node (lf 2214813709) (lf 918844287629197370) (lf 2214813709) (lf 2214813709)) (node (lf 8412634141899923931268) (lf 137999447425056) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056429) (lf 7674593213570546450452) (lf 2056429) (lf 2056429)) (lf 864774695634239512)) (node (node (lf 127005875298467) (lf 105561572851776) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 138004682702958) (lf 7449862223) (lf 7449862223)) (node (lf 3309863) (lf 855768597501820954) (lf 3309863) (lf 3309863)) (lf 1026904286380720152)) (node (node (lf 401425) (lf 15034122366) (lf 401425) (lf 401425)) (node (lf 15369789635) (lf 111055640641544) (lf 15369789635) (lf 15369789635)) (node (lf 3514795) (lf 936839987864404006) (lf 3514795) (lf 3514795)) (lf 1026915281496997932)))) (node (node (node (node (lf 1204357) (lf 1116994970222805044) (lf 1204357) (lf 1204357)) (node (lf 1499191) (lf 1117019166055792742) (lf 1499191) (lf 1499191)) (node (lf 9003074083391570215076) (lf 891803990382395400) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457393) (lf 7674755358550294872112) (lf 3457393) (lf 3457393))) (node (node (lf 14161240211) (lf 918844287360761910) (lf 14161240211) (lf 14161240211)) (node (lf 106115691389089) (lf 1103512759985618956) (lf 106115691389089) (lf 106115691389089)) (node (lf 2007251) (lf 7010510422517748121612) (lf 2007251) (lf 2007251)) (lf 1026926274868150279)) (node (node (lf 4362346521) (lf 1035951072080609338) (lf 4362346521) (lf 4362346521)) (node (lf 48933703852101) (lf 1130512369261789222) (lf 48933703852101) (lf 48933703852101)) (node (lf 3219847) (lf 87966836064278) (lf 3219847) (lf 3219847)) (lf 954865385784950808)) (node (node (lf 26941055131685) (lf 1117012567778066504) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 134705745281094) (lf 14698569875) (lf 14698569875)) (node (lf 3522869) (lf 891800693055733792) (lf 3522869) (lf 3522869)) (lf 7379517379178834346028))) (node (node (node (lf 10000375941) (lf 109959619084340) (lf 10000375941) (lf 10000375941)) (node (lf 106115288719513) (lf 125352782151780) (lf 106115288719513) (lf 106115288719513)) (node (lf 131407143297191) (lf 111063023042568) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359103) (lf 882809986475393086) (lf 3359103) (lf 3359103))) (node (node (lf 10256632915856606773254) (lf 116560447225910) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 13356277955) (lf 138002265882646) (lf 13356277955) (lf 13356277955)) (node (lf 2023543) (lf 1071933684510818316) (lf 2023543) (lf 2023543)) (lf 14228111371)) (node (node (lf 12013838499) (lf 116561924325440) (lf 12013838499) (lf 12013838499)) (node (lf 12175328513094792527882) (lf 1130517867088445482) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 3195149) (lf 96762929217558) (lf 3195149) (lf 3195149)) (lf 8486403077401597247512)) (node (node (lf 97318390243469) (lf 14228750462) (lf 97318390243469) (lf 97318390243469)) (node (lf 1549304248486395928) (lf 138004683096174) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3440961) (lf 7453277329477995986980) (lf 3440961) (lf 3440961)) (lf 9150449846254446313516))) (node (node (node (lf 352267) (lf 14630600756) (lf 352267) (lf 352267)) (node (lf 1414164371814563866) (lf 137999715434504) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1630363545429098570) (lf 5903624713299868942348) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1035922479140667403)) (node (node (lf 10738671764) (lf 1035927978309894198) (lf 10738671764) (lf 10738671764)) (node (lf 125907840311491) (lf 1130514567479771162) (lf 125907840311491) (lf 125907840311491)) (node (lf 206716307161176) (lf 828750302298767380) (lf 206716307161176) (lf 206716307161176)) (lf 126452293746699)) (node (node (lf 55528894341157) (lf 1117012567241195584) (lf 55528894341157) (lf 55528894341157)) (node (lf 1062963875027697804) (lf 1130517867491098672) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3195163) (lf 720660608680460314) (lf 3195163) (lf 3195163)) (lf 1026940572009267224)) (node (node (lf 1400999) (lf 13691240554) (lf 1400999) (lf 1400999)) (node (lf 141302345375905) (lf 101165002031112) (lf 141302345375905) (lf 141302345375905)) (node (lf 3293515) (lf 1044931881713664038) (lf 3293515) (lf 3293515)) (lf 116559776301100))) (node (node (node (lf 5435957261) (lf 954865387798216758) (lf 5435957261) (lf 5435957261)) (node (lf 69823350956087) (lf 138002668584968) (lf 69823350956087) (lf 69823350956087)) (node (lf 69826438291535) (lf 765688905285681164) (lf 69826438291535) (lf 69826438291535)) (lf 136347495333899)) (node (node (lf 221197) (lf 900822188511789114) (lf 221197) (lf 221197)) (node (lf 1630279) (lf 1103475378200330276) (lf 1630279) (lf 1630279)) (node (lf 2105533) (lf 765693306419363860) (lf 2105533) (lf 2105533)) (lf 123155503284248)) (node (node (lf 2617548809) (lf 123158994157640) (lf 2617548809) (lf 2617548809)) (node (lf 1513254010252492816) (lf 1103496270666399806) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3522857) (lf 1044946174559731738) (lf 3522857) (lf 3522857)) (lf 83571340296216)) (node (node (lf 3691421747) (lf 126458065141862) (lf 3691421747) (lf 3691421747)) (node (lf 1035953273856082082) (lf 909811792090447880) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457381) (lf 7453277332776530870314) (lf 3457381) (lf 3457381)) (lf 1116987274044571692)))) (node (node (node (node (lf 1597587) (lf 116561117970484) (lf 1597587) (lf 1597587)) (node (lf 11437512784544503578646) (lf 136354072608888) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 13208400242012121219142) (lf 127554489204744) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391859) (lf 1044949474571059248) (lf 3391859) (lf 3391859))) (node (node (lf 117108257235091) (lf 8412616117599299239990) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115557171361) (lf 1103473178103300116) (lf 106115557171361) (lf 106115557171361)) (node (lf 2023635) (lf 7453250294686092181516) (lf 2023635) (lf 2023635)) (lf 116561654906887)) (node (node (lf 12886220952) (lf 9150611983537613340730) (lf 12886220952) (lf 12886220952)) (node (lf 114912455614661) (lf 1130517866820010022) (lf 114912455614661) (lf 114912455614661)) (node (lf 3318163) (lf 909817289648668694) (lf 3318163) (lf 3318163)) (lf 837753100688637976)) (node (node (lf 11068262641749675245580) (lf 123158724952136) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1098995421161226388) (lf 138002265997386) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3391803) (lf 6494001601647080685604) (lf 3391803) (lf 3391803)) (lf 819749697295401004))) (node (node (node (lf 13221666949) (lf 125358016593972) (lf 13221666949) (lf 13221666949)) (node (lf 105565532897432) (lf 1117019159881777254) (lf 105565532897432) (lf 105565532897432)) (node (lf 9076843046387410583718) (lf 104459510726664) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473791) (lf 999903577189843006) (lf 3473791) (lf 3473791))) (node (node (lf 48929945346069) (lf 1026940574022533174) (lf 48929945346069) (lf 48929945346069)) (node (lf 13624729795) (lf 16443572246) (lf 13624729795) (lf 13624729795)) (node (lf 8523800679) (lf 792714901499068436) (lf 8523800679) (lf 8523800679)) (lf 14630764555)) (node (node (lf 12013887651) (lf 112163071803456) (lf 12013887651) (lf 12013887651)) (node (lf 14631403723) (lf 1130534359763107882) (lf 14631403723) (lf 14631403723)) (node (lf 3244303) (lf 12348751894) (lf 3244303) (lf 3244303)) (lf 116561923997720)) (node (node (lf 103915460010125) (lf 14631403626) (lf 103915460010125) (lf 103915460010125)) (node (lf 122610245001371) (lf 738667307118723080) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 127555698196516) (lf 3547567) (lf 3547567)) (lf 900814491930394668))) (node (node (node (lf 112711552835717) (lf 126458870415412) (lf 112711552835717) (lf 112711552835717)) (node (lf 9224227824150620029098) (lf 134701985955848) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15906676941) (lf 6493920523659648335884) (lf 15906676941) (lf 15906676941)) (lf 94566456066059)) (node (node (lf 1269787) (lf 7379562422871689527354) (lf 1269787) (lf 1269787)) (node (lf 125908377215173) (lf 138004279803930) (lf 125908377215173) (lf 125908377215173)) (node (lf 1153058410315284712) (lf 6272631656766815633428) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 7084324427007554584600)) (node (node (lf 94569074278532) (lf 123158188081216) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465223) (lf 134705745100848) (lf 5436465223) (lf 5436465223)) (node (lf 3522845) (lf 7453232287984164061210) (lf 3522845) (lf 3522845)) (lf 119856969007128)) (node (node (lf 1958055) (lf 126458468663398) (lf 1958055) (lf 1958055)) (node (lf 140752589553824) (lf 936830091722391560) (lf 140752589553824) (lf 140752589553824)) (node (lf 3342675) (lf 7305793449980110340134) (lf 3342675) (lf 3342675)) (lf 119858311020588))) (node (node (node (lf 3288604689) (lf 837769593363054646) (lf 3288604689) (lf 3288604689)) (node (lf 11732696719070832541726) (lf 138003608223752) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 24696963152) (lf 6051225687487578062860) (lf 24696963152) (lf 24696963152)) (lf 100064014286859)) (node (node (lf 172045) (lf 123159530913850) (lf 172045) (lf 172045)) (node (lf 12027736546106338197510) (lf 1103496268921569316) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1153058959936815292) (lf 1071957876316946452) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 1116976278525083672)) (node (node (lf 162730271342600) (lf 1117004871196672072) (lf 162730271342600) (lf 162730271342600)) (node (lf 15034097868) (lf 134705745215550) (lf 15034097868) (lf 15034097868)) (node (lf 3260715) (lf 7010510433512864399392) (lf 3260715) (lf 3260715)) (lf 864785690750517292)) (node (node (lf 3959873587) (lf 14228111466) (lf 3959873587) (lf 3959873587)) (node (lf 1603336999258325028) (lf 127554086502408) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424615) (lf 855777393594843178) (lf 3424615) (lf 3424615)) (lf 112162400288820))))) (node (node (node (node (node (lf 286725) (lf 100062672109620) (lf 286725) (lf 286725)) (node (lf 12550824083) (lf 136354476015736) (lf 12550824083) (lf 12550824083)) (node (lf 125909316706469) (lf 909817289648668680) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457387) (lf 127555698294832) (lf 3457387) (lf 3457387))) (node (node (lf 1812111379) (lf 981890284097372214) (lf 1812111379) (lf 1812111379)) (node (lf 1581121) (lf 1103463281961631756) (lf 1581121) (lf 1581121)) (node (lf 811091) (lf 6051252709085342334988) (lf 811091) (lf 811091)) (lf 102261695397899)) (node (node (lf 2080595991) (lf 123159933567034) (lf 2080595991) (lf 2080595991)) (node (lf 1646665) (lf 1130496976098770982) (lf 1646665) (lf 1646665)) (node (lf 1720444884026638398) (lf 1071938082557329428) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 954863186761662488)) (node (node (lf 10994736873683535806474) (lf 116561655185480) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14698586323) (lf 134705745264708) (lf 14698586323) (lf 14698586323)) (node (lf 3457325) (lf 765699903489130528) (lf 3457325) (lf 3457325)) (lf 123156845461548))) (node (node (node (lf 1409359877) (lf 105560230330420) (lf 1409359877) (lf 1409359877)) (node (lf 135802505339063) (lf 126458870448230) (lf 135802505339063) (lf 135802505339063)) (node (lf 131407277777095) (lf 891809487940616200) (lf 131407277777095) (lf 131407277777095)) (node (lf 3449251) (lf 936853188446388286) (lf 3449251) (lf 3449251))) (node (node (lf 116558232961156) (lf 123158994010166) (lf 116558232961156) (lf 116558232961156)) (node (lf 9445602264933595480224) (lf 137999044263958) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1859795) (lf 909828289194442764) (lf 1859795) (lf 1859795)) (lf 13691076619)) (node (node (lf 2617548835) (lf 1116994970625966138) (lf 2617548835) (lf 2617548835)) (node (lf 1044949476249747652) (lf 1130534359494672422) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 3383707) (lf 91265370996758) (lf 3383707) (lf 3383707)) (lf 981890282084106264)) (node (node (lf 97318390292645) (lf 109959619362888) (lf 97318390292645) (lf 97318390292645)) (node (lf 14899888326) (lf 1103512764549021776) (lf 14899888326) (lf 14899888326)) (node (lf 3244351) (lf 1044926384021225508) (lf 3244351) (lf 3244351)) (lf 837764097147093036))) (node (node (node (lf 581639) (lf 126458065109044) (lf 581639) (lf 581639)) (node (lf 136352328261784) (lf 137998641561608) (lf 136352328261784) (lf 136352328261784)) (node (lf 136904835899593) (lf 127556905418760) (lf 136904835899593) (lf 136904835899593)) (node (lf 94561490010119) (lf 1071984267951456326) (lf 94561490010119) (lf 94561490010119))) (node (node (lf 48930482233365) (lf 1026943872557416502) (lf 48930482233365) (lf 48930482233365)) (node (lf 1613893) (lf 1130496975293464602) (lf 1613893) (lf 1613893)) (node (lf 16712130743) (lf 6125012668180596998164) (lf 16712130743) (lf 16712130743)) (lf 15033417739)) (node (node (lf 55528894275619) (lf 116561118314560) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912724082829) (lf 1103489672657010736) (lf 114912724082829) (lf 114912724082829)) (node (lf 3162391) (lf 936859778536783894) (lf 3162391) (lf 3162391)) (lf 123159530635288)) (node (node (lf 8707709976289488486540) (lf 136354475901048) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 192420910841886) (lf 127552744161288) (lf 192420910841886) (lf 192420910841886)) (node (lf 3211591) (lf 999889283538681892) (lf 3211591) (lf 3211591)) (lf 1035940076024807468))) (node (node (node (lf 112161729912964) (lf 1117018059967332404) (lf 112161729912964) (lf 112161729912964)) (node (lf 12953559227) (lf 134703328296968) (lf 12953559227) (lf 12953559227)) (node (lf 8523735147) (lf 7453151215494289850380) (lf 8523735147) (lf 8523735147)) (lf 13690634251)) (node (node (lf 14631256219) (lf 864793390150582330) (lf 14631256219) (lf 14631256219)) (node (lf 125908377182341) (lf 1130507970812559392) (lf 125908377182341) (lf 125908377182341)) (node (lf 2056411) (lf 7231871355800711905300) (lf 2056411) (lf 2056411)) (lf 9150359763266782461976)) (node (node (lf 3691307043) (lf 9150611986836148224064) (lf 3691307043) (lf 3691307043)) (node (lf 7449731147) (lf 138001461477438) (lf 7449731147) (lf 7449731147)) (node (lf 3211559) (lf 909828290133966874) (lf 3211559) (lf 3211559)) (lf 8486529178191163850776)) (node (node (lf 401453) (lf 126458871316582) (lf 401453) (lf 401453)) (node (lf 6778806307) (lf 91262015422472) (lf 6778806307) (lf 6778806307)) (node (lf 3277151) (lf 7674755353052736733222) (lf 3277151) (lf 3277151)) (lf 123156846067756)))) (node (node (node (node (lf 286739) (lf 116560715268148) (lf 286739) (lf 286739)) (node (lf 1387137825643986964) (lf 1117018066544164964) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 130307497435301) (lf 792724797103849480) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375473) (lf 882802289893998640) (lf 3375473) (lf 3375473))) (node (node (lf 12013707411) (lf 864791191127326774) (lf 12013707411) (lf 12013707411)) (node (lf 175926222913568) (lf 1130500272888872972) (lf 175926222913568) (lf 175926222913568)) (node (lf 2023669) (lf 720652912099065868) (lf 2023669) (lf 2023669)) (lf 116561117970439)) (node (node (lf 6375596055) (lf 1117012566838542394) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852103) (lf 1130507971215212582) (lf 48933703852103) (lf 48933703852103)) (node (lf 141303889002688) (lf 84668301131798) (lf 141303889002688) (lf 141303889002688)) (lf 819738703521300504)) (node (node (lf 102815948431523) (lf 1026940575230492744) (lf 102815948431523) (lf 102815948431523)) (node (lf 1728707) (lf 1130517868967493702) (lf 1728707) (lf 1728707)) (node (lf 3424565) (lf 101165807894560) (lf 3424565) (lf 3424565)) (lf 94566456131628))) (node (node (node (lf 4630618117) (lf 119860189790260) (lf 4630618117) (lf 4630618117)) (node (lf 1107986675685277862) (lf 136354475262072) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 131407143526599) (lf 127555160375304) (lf 131407143526599) (lf 131407143526599)) (node (lf 3187075) (lf 122058139484248) (lf 3187075) (lf 3187075))) (node (node (lf 10256524826167014998022) (lf 123159530881078) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 5033730115) (lf 134701985955862) (lf 5033730115) (lf 5033730115)) (node (lf 2040053) (lf 909804096448970764) (lf 2040053) (lf 2040053)) (lf 126458065109003)) (node (node (lf 3422904355) (lf 1008916280579260480) (lf 3422904355) (lf 3422904355)) (node (lf 1486230763019452426) (lf 1130512369530224682) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 3260681) (lf 882802288551657494) (lf 3260681) (lf 3260681)) (lf 864774698452910104)) (node (node (lf 130303739125925) (lf 126458065944678) (lf 130303739125925) (lf 130303739125925)) (node (lf 135254830104774) (lf 138004682096728) (lf 135254830104774) (lf 135254830104774)) (node (lf 3350935) (lf 828759099465662500) (lf 3350935) (lf 3350935)) (lf 1008911881190506540))) (node (node (node (lf 79791760533807327459983364) (lf 15034171444) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 32439015923739) (lf 134700912082952) (lf 32439015923739) (lf 32439015923739)) (node (lf 136355080093896) (lf 130857453862920) (lf 136355080093896) (lf 136355080093896)) (node (lf 123156845395979) (lf 1071978764487606360) (lf 123156845395979) (lf 123156845395979))) (node (node (lf 10330573015638421454856) (lf 9150611981338590085174) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1459221259681832964) (lf 1130511268944838682) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 2039929) (lf 693635712381304852) (lf 2039929) (lf 2039929)) (lf 125352782102539)) (node (node (lf 3557072901) (lf 1026940574693621824) (lf 3557072901) (lf 3557072901)) (node (lf 114912724033677) (lf 1103492971191943216) (lf 114912724033677) (lf 114912724033677)) (node (lf 3293463) (lf 6051252716781923729434) (lf 3293463) (lf 3293463)) (lf 1117009266021957656)) (node (node (lf 1450151) (lf 125358016807012) (lf 1450151) (lf 1450151)) (node (lf 15034212570) (lf 738671705165299720) (lf 15034212570) (lf 15034212570)) (node (lf 3342663) (lf 828759099599880230) (lf 3342663) (lf 3342663)) (lf 1026937274816561196))) (node (node (node (lf 1140957193) (lf 8456585268) (lf 1140957193) (lf 1140957193)) (node (lf 1564735) (lf 134703730999304) (lf 1564735) (lf 1564735)) (node (lf 8523735119) (lf 1044916486805815308) (lf 8523735119) (lf 8523735119)) (lf 125351036878859)) (node (node (lf 270363) (lf 954873084648161338) (lf 270363) (lf 270363)) (node (lf 8412670170696942895236) (lf 134705744969760) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056381) (lf 747678907909849108) (lf 2056381) (lf 2056381)) (lf 112160387006488)) (node (node (lf 15503646887) (lf 1116998269160849472) (lf 15503646887) (lf 15503646887)) (node (lf 1712209) (lf 1130512370872401982) (lf 1712209) (lf 1712209)) (node (lf 3408169) (lf 8191210137324945391642) (lf 3408169) (lf 3408169)) (lf 1035911484293300248)) (node (node (lf 12953460909) (lf 125358553514084) (lf 12953460909) (lf 12953460909)) (node (lf 15369789603) (lf 5905760264) (lf 15369789603) (lf 15369789603)) (node (lf 3375461) (lf 1044949473899970598) (lf 3375461) (lf 3375461)) (lf 1035922479409578028)))) (node (node (node (node (lf 1335429) (lf 102263037575220) (lf 1335429) (lf 1335429)) (node (lf 34638307581975) (lf 126458467958886) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003074085041038983332) (lf 909818389160312840) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3482023) (lf 909823887658270768) (lf 3482023) (lf 3482023))) (node (node (lf 1220629) (lf 954873084379725878) (lf 1220629) (lf 1220629)) (node (lf 141300197744825) (lf 1130534357749841932) (lf 141300197744825) (lf 141300197744825)) (node (lf 2007219) (lf 7453232280287582666764) (lf 2007219) (lf 2007219)) (lf 105560230330379)) (node (node (lf 35736342700049) (lf 123157785428026) (lf 35736342700049) (lf 35736342700049)) (node (lf 44535120437257) (lf 1103492970520854566) (lf 44535120437257) (lf 44535120437257)) (node (lf 3227907) (lf 127554086502422) (lf 3227907) (lf 3227907)) (lf 981886983549173784)) (node (node (lf 26941055131661) (lf 119860190232648) (lf 26941055131661) (lf 26941055131661)) (node (lf 117112149942421) (lf 1103512763877933126) (lf 117112149942421) (lf 117112149942421)) (node (lf 3359031) (lf 909815091565248544) (lf 3359031) (lf 3359031)) (lf 954863188103839788))) (node (node (node (lf 11074117765) (lf 14228750388) (lf 11074117765) (lf 11074117765)) (node (lf 136902151184567) (lf 1117018060370149476) (lf 136902151184567) (lf 136902151184567)) (node (lf 135805189808295) (lf 12348751880) (lf 135805189808295) (lf 135805189808295)) (node (lf 3383707) (lf 891817185730150462) (lf 3383707) (lf 3383707))) (node (node (lf 1253401) (lf 1117009268035223606) (lf 1253401) (lf 1253401)) (node (lf 13624713411) (lf 134704133701654) (lf 13624713411) (lf 13624713411)) (node (lf 8523817079) (lf 720657306387398676) (lf 8523817079) (lf 8523817079)) (lf 15034171403)) (node (node (lf 15235063971) (lf 119860459208768) (lf 15235063971) (lf 15235063971)) (node (lf 120410282221763) (lf 138000118513706) (lf 120410282221763) (lf 120410282221763)) (node (lf 3244301) (lf 127555160375318) (lf 3244301) (lf 3244301)) (lf 900803495471939608)) (node (node (lf 130304007577765) (lf 15034171596) (lf 130304007577765) (lf 130304007577765)) (node (lf 1549304248486395928) (lf 666609712007053320) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3473729) (lf 7674638258362913259556) (lf 3473729) (lf 3473729)) (lf 864785694911365164))) (node (node (node (lf 614411) (lf 136354072559668) (lf 614411) (lf 614411)) (node (lf 1414162721943142426) (lf 134701314785288) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1630363545429098538) (lf 6051198665889813790732) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 94565113888779)) (node (node (lf 12349284500) (lf 1116992771199942710) (lf 12349284500) (lf 12349284500)) (node (lf 125908377182403) (lf 1130517866014703642) (lf 125908377182403) (lf 125908377182403)) (node (lf 25233924184) (lf 7231844334202947633172) (lf 25233924184) (lf 25233924184)) (lf 136347495776267)) (node (node (lf 55528894275589) (lf 119859653361728) (lf 55528894275589) (lf 55528894275589)) (node (lf 1062962225558880396) (lf 134701986283568) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3244315) (lf 7453223280784909303834) (lf 3244315) (lf 3244315)) (lf 1035947771264024600)) (node (node (lf 1564843) (lf 136353133084792) (lf 1564843) (lf 1564843)) (node (lf 140752589668560) (lf 855765297221763080) (lf 140752589668560) (lf 140752589668560)) (node (lf 3342667) (lf 909828290939273254) (lf 3342667) (lf 3342667)) (lf 123159933452332))) (node (node (node (lf 2214731785) (lf 981886985562439734) (lf 2214731785) (lf 2214731785)) (node (lf 69823216705591) (lf 16442392584) (lf 69823216705591) (lf 69823216705591)) (node (lf 13503584176538450182222) (lf 792710503452557324) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 8456142859)) (node (node (lf 2214764557) (lf 119860459159610) (lf 2214764557) (lf 2214764557)) (node (lf 12027628456416746422278) (lf 1103478676735262756) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2007277) (lf 828759098391920660) (lf 2007277) (lf 2007277)) (lf 1026904284635496472)) (node (node (lf 3288653833) (lf 1026932878649098312) (lf 3288653833) (lf 3288653833)) (node (lf 123709085556937) (lf 1130517868430622782) (lf 123709085556937) (lf 123709085556937)) (node (lf 3162411) (lf 1071941381092212762) (lf 3162411) (lf 3162411)) (lf 1116976278928293912)) (node (node (lf 3959857203) (lf 1117019165653139558) (lf 3959857203) (lf 3959857203)) (node (lf 1876069) (lf 84668301131784) (lf 1876069) (lf 1876069)) (node (lf 3539301) (lf 792726998811541546) (lf 3539301) (lf 3539301)) (lf 837769590141796404)))) (node (node (node (node (lf 1597603) (lf 119859652853812) (lf 1597603) (lf 1597603)) (node (lf 11437512780695877238806) (lf 1035953273654001764) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 13208400242012121219110) (lf 792726996127137800) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3252619) (lf 999895880608448560) (lf 3252619) (lf 3252619))) (node (node (lf 117108257235077) (lf 900819988146356278) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115557105825) (lf 1103478675661520916) (lf 106115557105825) (lf 106115557105825)) (node (lf 2023603) (lf 765688908372852748) (lf 2023603) (lf 2023603)) (lf 116561654906891)) (node (node (lf 15033704600) (lf 1026922978078392378) (lf 15033704600) (lf 15033704600)) (node (lf 128106595147973) (lf 134701315194918) (lf 128106595147973) (lf 128106595147973)) (node (lf 3326211) (lf 90165859352598) (lf 3326211) (lf 3326211)) (lf 9150422813661565763608)) (node (node (lf 1351106279510458404) (lf 1117015866312949832) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 134154714382484) (lf 1130525565817438282) (lf 134154714382484) (lf 134154714382484)) (node (lf 3440955) (lf 828753601907441700) (lf 3440955) (lf 3440955)) (lf 819749698637578284))) (node (node (node (lf 13221798021) (lf 13691240500) (lf 13221798021) (lf 13221798021)) (node (lf 136352328261814) (lf 136347898544234) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076870067985174806694) (lf 127556100014088) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539327) (lf 1071984267414585406) (lf 3539327) (lf 3539327))) (node (node (lf 18143619768329) (lf 1035947773277290550) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161600707) (lf 138004682096662) (lf 14161600707) (lf 14161600707)) (node (lf 8523800631) (lf 855765297221779476) (lf 8523800631) (lf 8523800631)) (lf 125359358771207)) (node (node (lf 15235113123) (lf 119860996079680) (lf 15235113123) (lf 15235113123)) (node (lf 119860459299010) (lf 134702523875376) (lf 119860459299010) (lf 119860459299010)) (node (lf 3260687) (lf 104459510726678) (lf 3260687) (lf 3260687)) (lf 119860458881048)) (node (node (lf 130303739076749) (lf 136354073247864) (lf 130303739076749) (lf 130303739076749)) (node (lf 1126021967331868874) (lf 765688905285599240) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3178821) (lf 7453340379872779288612) (lf 3178821) (lf 3178821)) (lf 116561924161580))) (node (node (node (lf 11543879812) (lf 15033253940) (lf 11543879812) (lf 11543879812)) (node (lf 9224227824150620029082) (lf 138000520839176) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906676909) (lf 828743704692031500) (lf 15906676909) (lf 15906676909)) (lf 100059182432267)) (node (node (lf 10404224882845061103626) (lf 918839889582620730) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 117111478853765) (lf 1130534358689366042) (lf 117111478853765) (lf 117111478853765)) (node (lf 9445854497302812360888) (lf 6493992585651732906004) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 7379472332187444281368)) (node (node (lf 125355869642914) (lf 1117015865776078912) (lf 125355869642914) (lf 125355869642914)) (node (lf 6376005711) (lf 138004279984176) (lf 6376005711) (lf 6376005711)) (node (lf 3178785) (lf 747682206444732442) (lf 3178785) (lf 3178785)) (lf 1026943870544150552)) (node (node (lf 1958079) (lf 14631469162) (lf 1958079) (lf 1958079)) (node (lf 1859683) (lf 81369766199304) (lf 1859683) (lf 1859683)) (node (lf 3178841) (lf 7453367402570055188518) (lf 3178841) (lf 3178841)) (lf 1117012565899018284))) (node (node (node (lf 5436088337) (lf 9150422830154240180278) (lf 5436088337) (lf 5436088337)) (node (lf 106115691405495) (lf 16443572232) (lf 106115691405495) (lf 106115691405495)) (node (lf 24696963120) (lf 6125012663782550487052) (lf 24696963120) (lf 24696963120)) (lf 864793387331960843)) (node (node (lf 1279039888104259596) (lf 1026937275756085306) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 13490512067) (lf 134701180977188) (lf 13490512067) (lf 13490512067)) (node (lf 69826438225983) (lf 7453340371076686266388) (lf 69826438225983) (lf 69826438225983)) (lf 83571339853848)) (node (node (lf 162730942431240) (lf 112163608838216) (lf 162730942431240) (lf 162730942431240)) (node (lf 15034097864) (lf 138004280098878) (lf 15034097864) (lf 15034097864)) (node (lf 3309867) (lf 7453232291282698944544) (lf 3309867) (lf 3309867)) (lf 900814488306352172)) (node (node (lf 12550856883) (lf 136353669955704) (lf 12550856883) (lf 12550856883)) (node (lf 1603336999258325028) (lf 747687700647411720) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457383) (lf 909820589123387434) (lf 3457383) (lf 3457383)) (lf 116560446799924))))) (node (node (node (node (node (lf 548869) (lf 100064014286900) (lf 548869) (lf 548869)) (node (lf 837769598262853778) (lf 15034171518) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 130307766132933) (lf 936838887815544840) (lf 130307766132933) (lf 130307766132933)) (node (lf 3539307) (lf 1071957878195994672) (lf 3539307) (lf 3539307))) (node (node (lf 1812127763) (lf 1008911881861595190) (lf 1812127763) (lf 1812127763)) (node (lf 35738356162593) (lf 1130484879725854732) (lf 35738356162593) (lf 35738356162593)) (node (lf 811059) (lf 6125039685380314759180) (lf 811059) (lf 811059)) (lf 1116994970222805003)) (node (node (lf 4228112411) (lf 1026940574290968634) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453701) (lf 1103478676869480486) (lf 44535120453701) (lf 44535120453701)) (node (lf 17249018081) (lf 1071984264596013076) (lf 17249018081) (lf 17249018081)) (lf 981884784525885464)) (node (node (lf 10994736881380184383498) (lf 1117009269243183176) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14295916739) (lf 1103512763743715396) (lf 14295916739) (lf 14295916739)) (node (lf 3522861) (lf 7453277327278972731424) (lf 3522861) (lf 3522861)) (lf 1026915279751774252))) (node (node (node (lf 2483101701) (lf 105561572507700) (lf 2483101701) (lf 2483101701)) (node (lf 855785096552530086) (lf 1117019166458445926) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 131407277777063) (lf 909823886718533640) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473785) (lf 104465953390654) (lf 3473785) (lf 3473785))) (node (node (lf 116558434312324) (lf 1026932877441138742) (lf 116558434312324) (lf 116558434312324)) (node (lf 9445602263833815416992) (lf 137999446966294) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1859763) (lf 101164465717260) (lf 1859763) (lf 1859763)) (lf 136353133035531)) (node (node (lf 2885984291) (lf 918844288031850560) (lf 2885984291) (lf 2885984291)) (node (lf 127556839325892) (lf 1103478677137915946) (lf 127556839325892) (lf 127556839325892)) (node (lf 3178761) (lf 792726996127137814) (lf 3178761) (lf 3178761)) (lf 1008911879848329240)) (node (node (lf 103915728511147) (lf 14631469260) (lf 103915728511147) (lf 103915728511147)) (node (lf 16510599378) (lf 1130534362313244752) (lf 16510599378) (lf 16510599378)) (node (lf 3277119) (lf 7305676355290286866468) (lf 3277119) (lf 3277119)) (lf 7379562415175108132908))) (node (node (node (lf 1677795333) (lf 14227947572) (lf 1677795333) (lf 1677795333)) (node (lf 1531963) (lf 16441851912) (lf 1531963) (lf 1531963)) (node (lf 1117020816129425608) (lf 127557308121096) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 94561490010123) (lf 999910174259609674) (lf 94561490010123) (lf 94561490010123))) (node (node (lf 48929945329673) (lf 1117015865104990262) (lf 48929945329673) (lf 48929945329673)) (node (lf 55530236715075) (lf 1130500273828397082) (lf 55530236715075) (lf 55530236715075)) (node (lf 2023655) (lf 6493947549655459119124) (lf 2023655) (lf 2023655)) (lf 1035953265466703883)) (node (node (lf 3557138469) (lf 1117009268706312256) (lf 3557138469) (lf 3557138469)) (node (lf 130305886871749) (lf 1130511270421233712) (lf 130305886871749) (lf 130305886871749)) (node (lf 3211543) (lf 111056580591638) (lf 3211543) (lf 3211543)) (lf 1026937273474383896)) (node (node (lf 8707709974640019669132) (lf 15034056830) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1576329145188204574) (lf 81365337014280) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3227975) (lf 127554355396644) (lf 3227975) (lf 3227975)) (lf 112161729626156))) (node (node (node (lf 253969) (lf 125352782102580) (lf 253969) (lf 253969)) (node (lf 12685107373) (lf 138001863180296) (lf 12685107373) (lf 12685107373)) (node (lf 7449960527) (lf 7674512144379207122956) (lf 7449960527) (lf 7449960527)) (lf 15032811527)) (node (node (lf 119859250946194) (lf 9150449853951027707962) (lf 119859250946194) (lf 119859250946194)) (node (lf 8412670172896167502018) (lf 1130512368859136032) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2056379) (lf 7305658332095684329492) (lf 2056379) (lf 2056379)) (lf 819738698689445912)) (node (node (lf 6912663591) (lf 1035933474525855808) (lf 6912663591) (lf 6912663591)) (node (lf 6375989319) (lf 134704134553680) (lf 6375989319) (lf 6375989319)) (node (lf 3227943) (lf 101165405241370) (lf 3227943) (lf 3227943)) (lf 1026904285038542872)) (node (node (lf 4362477613) (lf 15034122346) (lf 4362477613) (lf 4362477613)) (node (lf 7181492323) (lf 96760244649992) (lf 7181492323) (lf 7181492323)) (node (lf 3318163) (lf 909818390100131878) (lf 3318163) (lf 3318163)) (lf 8486529189186280128556)))) (node (node (node (node (lf 548883) (lf 119859250151476) (lf 548883) (lf 548883)) (node (lf 1387137825643986964) (lf 125358956331108) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9003074085041039229124) (lf 101166210138120) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408241) (lf 7453376415266868084784) (lf 3408241) (lf 3408241))) (node (node (lf 14161191059) (lf 9150449851752004452406) (lf 14161191059) (lf 14161191059)) (node (lf 106115691421881) (lf 1130507969470382092) (lf 106115691421881) (lf 106115691421881)) (node (lf 2056437) (lf 6493992581253686394892) (lf 2056437) (lf 2056437)) (lf 116561117970443)) (node (node (lf 6375858207) (lf 119859250708538) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453641) (lf 1103489671985922086) (lf 44535120453641) (lf 44535120453641)) (node (lf 3162371) (lf 999883785980035094) (lf 3162371) (lf 3162371)) (lf 7379535382582227583000)) (node (node (lf 102266125508770) (lf 1035947774485250120) (lf 102266125508770) (lf 102266125508770)) (node (lf 1728659) (lf 138001997561926) (lf 1728659) (lf 1728659)) (node (lf 3473717) (lf 7453340377673756033056) (lf 3473717) (lf 3473717)) (lf 6863008545114027376684))) (node (node (node (lf 2483200005) (lf 123158724673588) (lf 2483200005) (lf 2483200005)) (node (lf 1107989974287311014) (lf 1035953267077333092) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 127008828350631) (lf 1071953475719790600) (lf 127008828350631) (lf 127008828350631)) (node (lf 3219847) (lf 15570763864) (lf 3219847) (lf 3219847))) (node (node (lf 10256632912558071889926) (lf 1026937275487649846) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 5570601027) (lf 138000520839190) (lf 5570601027) (lf 5570601027)) (node (lf 2007269) (lf 999876089399148556) (lf 2007269) (lf 2007269)) (lf 14227947531)) (node (node (lf 11208532131) (lf 900825485704495168) (lf 11208532131) (lf 11208532131)) (node (lf 12175328513094792527882) (lf 1103492970789290026) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 3326217) (lf 891809487940616214) (lf 3326217) (lf 3326217)) (lf 9150449835259330035736)) (node (node (lf 103915460059277) (lf 14228750442) (lf 103915460059277) (lf 103915460059277)) (node (lf 66526426767385) (lf 1130534363252768862) (lf 66526426767385) (lf 66526426767385)) (node (lf 3375425) (lf 7231916400593078714404) (lf 3375425) (lf 3375425)) (lf 8412580083304722071596))) (node (node (node (lf 106507) (lf 125358956118068) (lf 106507) (lf 106507)) (node (lf 1414164371814629418) (lf 137999446966280) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136355080077512) (lf 666609712141336588) (lf 136355080077512) (lf 136355080077512)) (node (lf 1026915279751708679) (lf 130857453863000) (lf 1026915279751708679) (lf 1026915279751708679))) (node (node (lf 10330573015638421438472) (lf 1026920779055136822) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 117111478853827) (lf 1130512368456482842) (lf 117111478853827) (lf 117111478853827)) (node (lf 206716307161176) (lf 6051252713483388846100) (lf 206716307161176) (lf 206716307161176)) (lf 126450951569419)) (node (node (lf 6778429477) (lf 1035947773948379200) (lf 6778429477) (lf 6778429477)) (node (lf 130306155323533) (lf 1130514568956166192) (lf 130306155323533) (lf 130306155323533)) (node (lf 3326231) (lf 6125039693076896153626) (lf 3326231) (lf 3326231)) (lf 116558434123800)) (node (node (lf 1564849) (lf 1117019165116268646) (lf 1564849) (lf 1564849)) (node (lf 141302345490641) (lf 747678904554258440) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195211) (lf 7453277330577507614758) (lf 3195211) (lf 3195211)) (lf 116559776137260))) (node (node (node (lf 2214731789) (lf 7084387493895012302902) (lf 2214731789) (lf 2214731789)) (node (lf 35738356244535) (lf 138002265882632) (lf 35738356244535) (lf 35738356244535)) (node (lf 69826438324327) (lf 8781316788803793485836) (lf 69826438324327) (lf 69826438324327)) (lf 126450682724363)) (node (node (lf 1812111373) (lf 981894682412384314) (lf 1812111373) (lf 1812111373)) (node (lf 8412670172895966150788) (lf 1130534359092019232) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2105589) (lf 6494019607249497178132) (lf 2105589) (lf 2105589)) (lf 116558433517592)) (node (node (lf 126456052375714) (lf 116561924390984) (lf 126456052375714) (lf 126456052375714)) (node (lf 5436465225) (lf 1103492972131467326) (lf 5436465225) (lf 5436465225)) (node (lf 3424553) (lf 7453367395972985421850) (lf 3424553) (lf 3424553)) (lf 9150620972045170425880)) (node (node (lf 12886352044) (lf 1117018066141511780) (lf 12886352044) (lf 12886352044)) (node (lf 15504007363) (lf 15569436680) (lf 15504007363) (lf 15504007363)) (node (lf 3391845) (lf 999890383050309670) (lf 3391845) (lf 3391845)) (lf 1035922480751755308)))) (node (node (node (node (lf 1597573) (lf 900825483422728244) (lf 1597573) (lf 1597573)) (node (lf 65425170161687) (lf 136354072559722) (lf 65425170161687) (lf 65425170161687)) (node (lf 1892455) (lf 936839987327189000) (lf 1892455) (lf 1892455)) (node (lf 3539313) (lf 1044946176036126768) (lf 3539313) (lf 3539313))) (node (node (lf 3556941843) (lf 981894682143948854) (lf 3556941843) (lf 3556941843)) (node (lf 106115691323553) (lf 1130488178797658132) (lf 106115691323553) (lf 106115691323553)) (node (lf 2056439) (lf 747674509863337996) (lf 2056439) (lf 2056439)) (lf 105561572507659)) (node (node (lf 10625612834976808763408) (lf 1117015865373425722) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 48933166948361) (lf 1130514568285077542) (lf 48933166948361) (lf 48933166948361)) (node (lf 3252619) (lf 765702099425329174) (lf 3252619) (lf 3252619)) (lf 1008908581313396760)) (node (node (lf 24741897609229) (lf 1026943873765376072) (lf 24741897609229) (lf 24741897609229)) (node (lf 134154714497220) (lf 1130534361642156102) (lf 134154714497220) (lf 134154714497220)) (node (lf 3424567) (lf 127554086961184) (lf 3424567) (lf 3424567)) (lf 981884785868062764))) (node (node (node (lf 13221601413) (lf 14631403572) (lf 13221601413) (lf 13221601413)) (node (lf 136901614297241) (lf 1117019159479009382) (lf 136901614297241) (lf 136901614297241)) (node (lf 9076870068535266394310) (lf 15570763784) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408255) (lf 909831584239665214) (lf 3408255) (lf 3408255))) (node (node (lf 18143619768341) (lf 116560447389750) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161584323) (lf 138002668584982) (lf 14161584323) (lf 14161584323)) (node (lf 8121147495) (lf 738671705165316116) (lf 8121147495) (lf 8121147495)) (lf 14630600715)) (node (node (lf 12013854883) (lf 1026932878112227392) (lf 12013854883) (lf 12013854883)) (node (lf 119860459299010) (lf 1130525563669954602) (lf 119860459299010) (lf 119860459299010)) (node (lf 3162383) (lf 1071953475719790614) (lf 3162383) (lf 3162383)) (lf 9150485864056349065240)) (node (node (lf 103915728511117) (lf 125358956970084) (lf 103915728511117) (lf 103915728511117)) (node (lf 122610245066955) (lf 693631310173929480) (lf 122610245066955) (lf 122610245066955)) (node (lf 3506497) (lf 792723700276658212) (lf 3506497) (lf 3506497)) (lf 918844286689673260))) (node (node (node (lf 1155085) (lf 14630764596) (lf 1155085) (lf 1155085)) (node (lf 103916399648923) (lf 137999849668616) (lf 103916399648923) (lf 103916399648923)) (node (lf 1630363545428901930) (lf 6124985642184786214924) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1116987273641295879)) (node (node (lf 12349341849) (lf 100064014712886) (lf 12349341849) (lf 12349341849)) (node (lf 117111747322053) (lf 137999044771866) (lf 117111747322053) (lf 117111747322053)) (node (lf 136905775456441) (lf 720657310145576980) (lf 136905775456441) (lf 136905775456441)) (lf 8456585227)) (node (node (lf 125905692565667) (lf 1026943873228505152) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062963875027648652) (lf 138000521166896) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3391773) (lf 738675007189975066) (lf 3391773) (lf 3391773)) (lf 119856968843288)) (node (node (lf 1958059) (lf 15034171604) (lf 1958059) (lf 1958059)) (node (lf 123709957996704) (lf 882786895388639240) (lf 123709957996704) (lf 123709957996704)) (node (lf 3178833) (lf 127555698212902) (lf 3178833) (lf 3178833)) (lf 1026940573351444524))) (node (node (node (lf 3288473609) (lf 1008908583326662710) (lf 3288473609) (lf 3288473609)) (node (lf 69823216672799) (lf 16845045768) (lf 69823216672799) (lf 69823216672799)) (node (lf 1958118) (lf 909804095509020684) (lf 1958118) (lf 1958118)) (lf 837769590141796363)) (node (node (lf 270357) (lf 123158994042938) (lf 270357) (lf 270357)) (node (lf 98531217785703672605851654) (lf 1130500274499485732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007229) (lf 7453277320681902964756) (lf 2007229) (lf 2007229)) (lf 1035911484024455192)) (node (node (lf 3288637449) (lf 1035940077903855688) (lf 3288637449) (lf 3288637449)) (node (lf 123159329734856) (lf 138001460691006) (lf 123159329734856) (lf 123159329734856)) (node (lf 3195179) (lf 6493992592248802672672) (lf 3195179) (lf 3195179)) (lf 819749693805723692)) (node (node (lf 3557187619) (lf 126458065305702) (lf 3557187619) (lf 3557187619)) (node (lf 195719848542276) (lf 909815090625380360) (lf 195719848542276) (lf 195719848542276)) (node (lf 3359079) (lf 1044931881982099498) (lf 3359079) (lf 3359079)) (lf 864791188308672564)))) (node (node (node (node (lf 106663500726404) (lf 123158187737140) (lf 106663500726404) (lf 106663500726404)) (node (lf 105015777091763) (lf 125359358820452) (lf 105015777091763) (lf 105015777091763)) (node (lf 13208400238163494748198) (lf 909820588183601160) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375481) (lf 127555160703024) (lf 3375481) (lf 3375481))) (node (node (lf 83572884127876) (lf 900819989488533558) (lf 83572884127876) (lf 83572884127876)) (node (lf 106115288670369) (lf 134705744871444) (lf 106115288670369) (lf 106115288670369)) (node (lf 2056419) (lf 7453277316283856453644) (lf 2056419) (lf 2056419)) (lf 14631403531)) (node (node (lf 15033958561) (lf 1035930175990972474) (lf 15033958561) (lf 15033958561)) (node (lf 128107132035271) (lf 137999850078246) (lf 128107132035271) (lf 128107132035271)) (node (lf 3449251) (lf 127554354970646) (lf 3449251) (lf 3449251)) (lf 7379562404179991855128)) (node (node (lf 1351106279510458380) (lf 123158725115976) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14967005383) (lf 1130534361910591562) (lf 14967005383) (lf 14967005383)) (node (lf 3473723) (lf 7453232293481722200100) (lf 3473723) (lf 3473723)) (lf 7084387488397454164012))) (node (node (node (lf 73735) (lf 14631469108) (lf 73735) (lf 73735)) (node (lf 1116998273120780440) (lf 134699569741832) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 136904835916005) (lf 107758045659144) (lf 136904835916005) (lf 136904835916005)) (node (lf 774702701744422923) (lf 999906875724726340) (lf 774702701744422923) (lf 774702701744422923))) (node (node (lf 48930482233367) (lf 119858982109238) (lf 48930482233367) (lf 48930482233367)) (node (lf 15235342531) (lf 1130491477735243802) (lf 15235342531) (lf 15235342531)) (node (lf 7986798647) (lf 909808493555531796) (lf 7986798647) (lf 7986798647)) (lf 126458870415371)) (node (node (lf 8338730055520019054755) (lf 123159530963008) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14631395522) (lf 138001058758704) (lf 14631395522) (lf 14631395522)) (node (lf 3293455) (lf 999903577189629974) (lf 3293455) (lf 3293455)) (lf 123158993764376)) (node (node (lf 6936768500368374268044) (lf 14631403646) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1126021967331868826) (lf 792710503452475400) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3195205) (lf 855774095059959844) (lf 3195205) (lf 3195205)) (lf 119860459044908))) (node (node (node (lf 13691363460) (lf 136354475212852) (lf 13691363460) (lf 13691363460)) (node (lf 9224227824150619963546) (lf 16845832200) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15906480301) (lf 7010429357724455305228) (lf 15906480301) (lf 15906480301)) (lf 102258474123275)) (node (node (lf 120409073868947) (lf 954868686601584698) (lf 120409073868947) (lf 120409073868947)) (node (lf 125908377247941) (lf 1130494776672829472) (lf 125908377247941) (lf 125908377247941)) (node (lf 1153058410315284664) (lf 828752501322055700) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 954857689203441688)) (node (node (lf 125355399856260) (lf 123158188245056) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449747535) (lf 1103512762401538096) (lf 7449747535) (lf 7449747535)) (node (lf 3244321) (lf 7453250302382673575962) (lf 3244321) (lf 3244321)) (lf 1035951069798907928)) (node (node (lf 1071961176731369638) (lf 136354073313400) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 6913040483) (lf 1071938082556772360) (lf 6913040483) (lf 6913040483)) (node (lf 3293529) (lf 7674728331454972461094) (lf 3293529) (lf 3293529)) (lf 119858311184428))) (node (node (node (lf 5436219409) (lf 7379562420672666271798) (lf 5436219409) (lf 5436219409)) (node (lf 12953575611) (lf 16846225416) (lf 12953575611) (lf 12953575611)) (node (lf 24696717360) (lf 7231817308207136849932) (lf 24696717360) (lf 24696717360)) (lf 119859250151435)) (node (node (lf 2214846491) (lf 116560715661370) (lf 2214846491) (lf 2214846491)) (node (lf 15503794375) (lf 134705745002532) (lf 15503794375) (lf 15503794375)) (node (lf 1720444884563640414) (lf 855765298966937620) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 7084369463003828371480)) (node (node (lf 1400875) (lf 119860996145224) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 1130534361105285182) (lf 1728595) (lf 1728595)) (node (lf 3375405) (lf 747685504979615776) (lf 3375405) (lf 3375405)) (lf 112161729183788)) (node (node (lf 12282388643) (lf 125359359737956) (lf 12282388643) (lf 12282388643)) (node (lf 195719848296484) (lf 765702099425329160) (lf 195719848296484) (lf 195719848296484)) (node (lf 3359083) (lf 8781559999676346351658) (lf 3359083) (lf 3359083)) (lf 119858981683252))))) (node (node (node (node (node (lf 155659) (lf 864793387331960884) (lf 155659) (lf 155659)) (node (lf 169328347856932) (lf 1035953273251348580) (lf 169328347856932) (lf 169328347856932)) (node (lf 130307766132901) (lf 90165859352584) (lf 130307766132901) (lf 130307766132901)) (node (lf 3285391) (lf 7453340386469849055280) (lf 3285391) (lf 3285391))) (node (node (lf 82814444134824463330082835) (lf 8412580088802280210486) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 175926223028272) (lf 1103473177566429196) (lf 175926223028272) (lf 175926223028272)) (node (lf 679987) (lf 7231844329804901122060) (lf 679987) (lf 679987)) (lf 102263037575179)) (node (node (lf 6375596059) (lf 1035947773545726010) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964805) (lf 1130500274633703462) (lf 48933166964805) (lf 48933166964805)) (node (lf 17249018049) (lf 855768595756695574) (lf 17249018049) (lf 17249018049)) (lf 8412535036313332006936)) (node (node (lf 10994736881380117200906) (lf 116561655349320) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14295916691) (lf 1130514570432561222) (lf 14295916691) (lf 14295916691)) (node (lf 3375413) (lf 792721501253402656) (lf 3375413) (lf 3375413)) (lf 1035922479140732972))) (node (node (node (lf 4630585349) (lf 112163608395828) (lf 4630585349) (lf 4630585349)) (node (lf 9076653869361651925158) (lf 136354475212906) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135805324288199) (lf 936845484885409800) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506553) (lf 111063023157322) (lf 3506553) (lf 3506553))) (node (node (lf 30238247673875) (lf 112162400714806) (lf 30238247673875) (lf 30238247673875)) (node (lf 1597507) (lf 137999849668630) (lf 1597507) (lf 1597507)) (node (lf 1728691) (lf 7453340366678639755276) (lf 1728691) (lf 1728691)) (lf 13691240459)) (node (node (lf 2886000675) (lf 954873085050814528) (lf 2886000675) (lf 2886000675)) (node (lf 127557309112518) (lf 1130500274902138922) (lf 127557309112518) (lf 127557309112518)) (node (lf 3211529) (lf 909820588183601174) (lf 3211529) (lf 3211529)) (lf 8412580072309605793816)) (node (node (lf 97318390292621) (lf 15034122444) (lf 97318390292621) (lf 97318390292621)) (node (lf 16510501062) (lf 16443572312) (lf 16510501062) (lf 16510501062)) (node (lf 3309887) (lf 7453250307880231714852) (lf 3309887) (lf 3309887)) (lf 954868685662060588))) (node (node (node (lf 4899086345) (lf 136353669906484) (lf 4899086345) (lf 4899086345)) (node (lf 34638576115755) (lf 16844505096) (lf 34638576115755) (lf 34638576115755)) (node (lf 136355080093924) (lf 122052099637256) (lf 136355080093924) (lf 136355080093924)) (node (lf 819749693805658123) (lf 1071967769371279434) (lf 819749693805658123) (lf 819749693805658123))) (node (node (lf 48930482233353) (lf 123157517156406) (lf 48930482233353) (lf 48930482233353)) (node (lf 1459205866317692932) (lf 138001058578458) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16577781943) (lf 828747003763834900) (lf 16577781943) (lf 16577781943)) (lf 125351439925259)) (node (node (lf 3020201989) (lf 116561118478400) (lf 3020201989) (lf 3020201989)) (node (lf 112713566560397) (lf 1103490772168654896) (lf 112713566560397) (lf 112713566560397)) (node (lf 3227927) (lf 122052099637270) (lf 3227927) (lf 3227927)) (lf 1035944472729141272)) (node (node (lf 8707709976289488437388) (lf 125358016643172) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1576329145188204574) (lf 693635708220506120) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3260743) (lf 1071984265669754916) (lf 3260743) (lf 3260743)) (lf 119860995915820))) (node (node (node (lf 647185) (lf 126452293746740) (lf 647185) (lf 647185)) (node (lf 12953559213) (lf 134703462531080) (lf 12953559213) (lf 12953559213)) (node (lf 8523735143) (lf 666609716570521612) (lf 8523735143) (lf 8523735143)) (lf 15032811531)) (node (node (lf 2214813717) (lf 864793391492759610) (lf 2214813717) (lf 2214813717)) (node (lf 7822338331541218279556) (lf 1130514567882424352) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2105595) (lf 7453232284685629177876) (lf 2105595) (lf 2105595)) (lf 837753097467363352)) (node (node (lf 10847144912192639614982) (lf 1116998268758081600) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449731143) (lf 16443572408) (lf 7449731143) (lf 7449731143)) (node (lf 3260711) (lf 7453340374375221149722) (lf 3260711) (lf 3260711)) (lf 9150611964845915668504)) (node (node (lf 532529) (lf 136354475966584) (lf 532529) (lf 532529)) (node (lf 15504023779) (lf 104457765568520) (lf 15504023779) (lf 15504023779)) (node (lf 3342687) (lf 1044946175365038118) (lf 3342687) (lf 3342687)) (lf 9150611975841031946284)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123157785034804) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 169328347742228) (lf 126458467795046) (lf 169328347742228) (lf 169328347742228)) (node (lf 9003074085041039229092) (lf 882796790993436680) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3441009) (lf 8781541988576371720240) (lf 3441009) (lf 3441009))) (node (node (lf 12013756563) (lf 864791192469504054) (lf 12013756563) (lf 12013756563)) (node (lf 106115691389105) (lf 1130512367516958732) (lf 106115691389105) (lf 106115691389105)) (node (lf 2007267) (lf 738667310608580620) (lf 2007267) (lf 2007267)) (lf 119859652853771)) (node (node (lf 1318945) (lf 1026943872825851962) (lf 1318945) (lf 1318945)) (node (lf 48933166964745) (lf 1103490771497566246) (lf 48933166964745) (lf 48933166964745)) (node (lf 3187075) (lf 909815090625380374) (lf 3187075) (lf 3187075)) (lf 918836588765986840)) (node (node (lf 1417261) (lf 119860190068808) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 1130525565549002822) (lf 14698569923) (lf 14698569923)) (node (lf 3506485) (lf 855771896036704288) (lf 3506485) (lf 3506485)) (lf 7084369473998944649260))) (node (node (node (lf 4630814725) (lf 1026930672914726964) (lf 4630814725) (lf 4630814725)) (node (lf 1107989974220161190) (lf 1117018059967381604) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 135805726941383) (lf 104465953177608) (lf 135805726941383) (lf 135805726941383)) (node (lf 3416479) (lf 130857454469230) (lf 3416479) (lf 3416479))) (node (node (lf 10256632915856673923078) (lf 1035944474742407222) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 5033746499) (lf 138001460477974) (lf 5033746499) (lf 5033746499)) (node (lf 2007253) (lf 127552744783884) (lf 2007253) (lf 2007253)) (lf 136353669906443)) (node (node (lf 11476967587) (lf 900825487046672448) (lf 11476967587) (lf 11476967587)) (node (lf 1486246156383641610) (lf 1130514568553513002) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 3178765) (lf 909823886718533654) (lf 3178765) (lf 3178765)) (lf 954873082366459928)) (node (node (lf 103915728511141) (lf 136353670594680) (lf 103915728511141) (lf 103915728511141)) (node (lf 189124053770264) (lf 134706148212846) (lf 189124053770264) (lf 189124053770264)) (node (lf 3408193) (lf 7305703376888051138596) (lf 3408193) (lf 3408193)) (lf 864785693569187884))) (node (node (node (lf 221195) (lf 126458467762228) (lf 221195) (lf 221195)) (node (lf 1414164371814629402) (lf 134701180551176) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 61030076604459) (lf 5682263784414951669772) (lf 61030076604459) (lf 61030076604459)) (lf 1026915279751708683)) (node (node (lf 101715631349909) (lf 1035927976967716918) (lf 101715631349909) (lf 101715631349909)) (node (lf 117111747289283) (lf 1103492969715548186) (lf 117111747289283) (lf 117111747289283)) (node (lf 25233924214) (lf 6125039689778361270292) (lf 25233924214) (lf 25233924214)) (lf 1117019159478976523)) (node (node (lf 6778298373) (lf 119859653197888) (lf 6778298373) (lf 6778298373)) (node (lf 1062963875027697860) (lf 1103496269726875696) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3490073) (lf 7231844337501482516506) (lf 3490073) (lf 3490073)) (lf 123159933288472)) (node (node (lf 1958065) (lf 136353133035626) (lf 1958065) (lf 1958065)) (node (lf 123710025113761) (lf 792714901499052040) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244363) (lf 792724799788285990) (lf 3244363) (lf 3244363)) (lf 1117009267364134956))) (node (node (node (lf 3288473613) (lf 7379535399074901999670) (lf 3288473613) (lf 3288473613)) (node (lf 69823350956091) (lf 134704133701640) (lf 69823350956091) (lf 69823350956091)) (node (lf 69826438324303) (lf 738667307118805004) (lf 69826438324303) (lf 69826438324303)) (lf 7113965579)) (node (node (lf 221205) (lf 1008916280176607290) (lf 221205) (lf 221205)) (node (lf 8412670172896167501956) (lf 1103473179177041956) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2105581) (lf 7453250299084138692628) (lf 2105581) (lf 2105581)) (lf 119856968400920)) (node (node (lf 3288653861) (lf 119860459274312) (lf 3288653861) (lf 3288653861)) (node (lf 5436416017) (lf 1130514569895690302) (lf 5436416017) (lf 5436416017)) (node (lf 3457321) (lf 909811793030365210) (lf 3457321) (lf 3457321)) (lf 1116976278525526040)) (node (node (lf 1466419) (lf 125358553677924) (lf 1466419) (lf 1466419)) (node (lf 15504007331) (lf 720660604922314760) (lf 15504007331) (lf 15504007331)) (node (lf 3424613) (lf 1071984265803972646) (lf 3424613) (lf 3424613)) (lf 1116987273641803820)))) (node (node (node (node (lf 1335443) (lf 112163071459380) (lf 1335443) (lf 1335443)) (node (lf 11437512784544503578662) (lf 14630764650) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 61029808136231) (lf 91265370996744) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359091) (lf 8781560002974881234992) (lf 3359091) (lf 3359091))) (node (node (lf 3556974613) (lf 1008916279908171830) (lf 3556974613) (lf 3556974613)) (node (lf 106115557171377) (lf 1103472078591655956) (lf 106115557171377) (lf 106115557171377)) (node (lf 2023651) (lf 1044926382410612748) (lf 2023651) (lf 2023651)) (lf 112163608395783)) (node (node (lf 123708011454617) (lf 123157785591866) (lf 123708011454617) (lf 123708011454617)) (node (lf 48933703852041) (lf 1103496269055787046) (lf 48933703852041) (lf 48933703852041)) (node (lf 3260675) (lf 792723697592205334) (lf 3260675) (lf 3260675)) (lf 8412553050711841521688)) (node (node (lf 26941055082509) (lf 1035951073020133448) (lf 26941055082509) (lf 26941055082509)) (node (lf 134154714497172) (lf 1130517869235929162) (lf 134154714497172) (lf 134154714497172)) (node (lf 3359035) (lf 1071944679627096096) (lf 3359035) (lf 3359035)) (lf 8412535047308448284716))) (node (node (node (lf 11074183301) (lf 15034056756) (lf 11074183301) (lf 11074183301)) (node (lf 136902151184537) (lf 126452293779558) (lf 136902151184537) (lf 136902151184537)) (node (lf 9076870068535266394278) (lf 909831583300042760) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3441023) (lf 936853182003937342) (lf 3441023) (lf 3441023))) (node (node (lf 13745439023113) (lf 123159933534262) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235326147) (lf 16845045782) (lf 15235326147) (lf 15235326147)) (node (lf 8121147447) (lf 747678904554274836) (lf 8121147447) (lf 8121147447)) (lf 136354072559627)) (node (node (lf 15235080355) (lf 1035940077366984768) (lf 15235080355) (lf 15235080355)) (node (lf 13691871426) (lf 138004279935018) (lf 13691871426) (lf 13691871426)) (node (lf 3211535) (lf 111063023042582) (lf 3211535) (lf 3211535)) (lf 900803496814116888)) (node (node (lf 130304007577741) (lf 126458468597862) (lf 130304007577741) (lf 130304007577741)) (node (lf 122610245066907) (lf 720652908340805640) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522881) (lf 1044931881579446308) (lf 3522881) (lf 3522881)) (lf 900814490588217388))) (node (node (node (lf 9887652990688889487364) (lf 125359358771252) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015911211163) (lf 138000118136840) (lf 105015911211163) (lf 105015911211163)) (node (lf 1630361895557480490) (lf 6272559594774731063308) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1116987273641295883)) (node (node (lf 101165808427156) (lf 1116992771602710582) (lf 101165808427156) (lf 101165808427156)) (node (lf 125907840344261) (lf 1130525562596212762) (lf 125907840344261) (lf 125907840344261)) (node (lf 141303956185273) (lf 6125057704176870785044) (lf 141303956185273) (lf 141303956185273)) (lf 774702702281457688)) (node (node (lf 125905692565637) (lf 1035951072483262528) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465227) (lf 1130525564072607792) (lf 5436465227) (lf 5436465227)) (node (lf 3490077) (lf 7010510430214329516058) (lf 3490077) (lf 3490077)) (lf 1117012564556840984)) (node (node (lf 1564839) (lf 125358957035620) (lf 1564839) (lf 1564839)) (node (lf 140752589668512) (lf 909808493555515400) (lf 140752589668512) (lf 140752589668512)) (node (lf 3342673) (lf 7453340380972290916390) (lf 3342673) (lf 3342673)) (lf 1035947772606201900))) (node (node (node (lf 5435957257) (lf 8412553067204515938358) (lf 5435957257) (lf 5435957257)) (node (lf 11732417495893935570974) (lf 134705073340424) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 7449747505) (lf 76971719704588) (lf 7449747505) (lf 7449747505)) (lf 100062672109579)) (node (node (lf 270349) (lf 119860996030522) (lf 270349) (lf 270349)) (node (lf 12027736546106405347334) (lf 1103490771363348516) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1941693) (lf 792714904183635988) (lf 1941693) (lf 1941693)) (lf 83569997676568)) (node (node (lf 162730942447652) (lf 112163608674376) (lf 162730942447652) (lf 162730942447652)) (node (lf 14027423944) (lf 1130525565012131902) (lf 14027423944) (lf 14027423944)) (node (lf 3244331) (lf 738678305724858400) (lf 3244331) (lf 3244331)) (lf 837764092583641132)) (node (node (lf 3557187603) (lf 136353669906538) (lf 3557187603) (lf 3557187603)) (node (lf 195719848542244) (lf 87966836064264) (lf 195719848542244) (lf 195719848542244)) (node (lf 3408231) (lf 909828291207708714) (lf 3408231) (lf 3408231)) (lf 900819985864507444)))) (node (node (node (node (lf 1089541) (lf 1026926274868150324) (lf 1089541) (lf 1089541)) (node (lf 101717107957927) (lf 1117018066946818148) (lf 101717107957927) (lf 101717107957927)) (node (lf 13208400242012120989734) (lf 93464394285064) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3408249) (lf 1071984266475061296) (lf 3408249) (lf 3408249))) (node (node (lf 116558434312338) (lf 116561924243510) (lf 116558434312338) (lf 116558434312338)) (node (lf 141300197695665) (lf 138004279754772) (lf 141300197695665) (lf 141300197695665)) (node (lf 2056403) (lf 792710506137124876) (lf 2056403) (lf 2056403)) (lf 125358016593927)) (node (node (lf 123158188531864) (lf 1035930177333149754) (lf 123158188531864) (lf 123158188531864)) (node (lf 128107132035269) (lf 1130525563401519142) (lf 128107132035269) (lf 128107132035269)) (node (lf 3482023) (lf 792724797103849494) (lf 3482023) (lf 3482023)) (lf 918839887300919320)) (node (node (lf 1351104630041640972) (lf 1035937872572366920) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16577716423) (lf 1130525566220091472) (lf 16577716423) (lf 16577716423)) (node (lf 3522875) (lf 7674593222366639472676) (lf 3522875) (lf 3522875)) (lf 7379535393577343860780))) (node (node (node (lf 188423) (lf 15034122292) (lf 188423) (lf 188423)) (node (lf 136351858475160) (lf 137998104625160) (lf 136351858475160) (lf 136351858475160)) (node (lf 128108608659657) (lf 127556636950536) (lf 128108608659657) (lf 128108608659657)) (node (lf 900803493189844999) (lf 1044949476047454278) (lf 900803493189844999) (lf 900803493189844999))) (node (node (lf 48929945346057) (lf 1117012566570106934) (lf 48929945346057) (lf 48929945346057)) (node (lf 14161633475) (lf 1130493676758532122) (lf 14161633475) (lf 14161633475)) (node (lf 16712130791) (lf 81369766215700) (lf 16712130791) (lf 16712130791)) (lf 15033253899)) (node (node (lf 1351717) (lf 1026937276158738496) (lf 1351717) (lf 1351717)) (node (lf 114912724082885) (lf 1103486374122078256) (lf 114912724082885) (lf 114912724082885)) (node (lf 3326223) (lf 909834881834975254) (lf 3326223) (lf 3326223)) (lf 1117004867975446552)) (node (node (lf 8707709976289488486564) (lf 125359359623268) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1126020317460381850) (lf 909804095508938760) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227973) (lf 909817290588504100) (lf 3227973) (lf 3227973)) (lf 123158993928236))) (node (node (node (lf 112161729912964) (lf 15033417780) (lf 112161729912964) (lf 112161729912964)) (node (lf 9224218816401005428890) (lf 134702925594632) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1957999) (lf 7231790286609372577804) (lf 1957999) (lf 1957999)) (lf 105557411659787)) (node (node (lf 12483518610) (lf 981890284365807674) (lf 12483518610) (lf 12483518610)) (node (lf 117111747289221) (lf 1130496975696117792) (lf 117111747289221) (lf 117111747289221)) (node (lf 1121531563521933496) (lf 738671708655091732) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 981879286967664664)) (node (node (lf 125355869642884) (lf 8486529200181396406336) (lf 125355869642884) (lf 125355869642884)) (node (lf 5302214727) (lf 1130534360165761072) (lf 5302214727) (lf 5302214727)) (node (lf 3326241) (lf 7453277323980437848090) (lf 3326241) (lf 3326241)) (lf 1117015863091724312)) (node (node (lf 1450033) (lf 14631469182) (lf 1450033) (lf 1450033)) (node (lf 7181475939) (lf 87963077885960) (lf 7181475939) (lf 7181475939)) (node (lf 3342681) (lf 882796792335859750) (lf 3342681) (lf 3342681)) (lf 1026943871886327852))) (node (node (node (lf 1204243) (lf 918839889314185270) (lf 1204243) (lf 1204243)) (node (lf 12953575607) (lf 134706147213320) (lf 12953575607) (lf 12953575607)) (node (lf 974947) (lf 7453178237092054122508) (lf 974947) (lf 974947)) (lf 1026922976333217799)) (node (node (lf 2214846487) (lf 1117009268303659066) (lf 2214846487) (lf 2214846487)) (node (lf 15503777987) (lf 1103512761596231716) (lf 15503777987) (lf 15503777987)) (node (lf 1720444884563640382) (lf 909808494495481876) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 7379517368183718068248)) (node (node (lf 58827831877675) (lf 1026937276695609416) (lf 58827831877675) (lf 58827831877675)) (node (lf 185823035670546) (lf 1103496271069052996) (lf 185823035670546) (lf 185823035670546)) (node (lf 3391789) (lf 1044926383752790048) (lf 3391789) (lf 3391789)) (lf 116559775694892)) (node (node (lf 12282388627) (lf 126458871365734) (lf 12282388627) (lf 12282388627)) (node (lf 128108474425541) (lf 792723697592205320) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391851) (lf 999892582073565226) (lf 3391851) (lf 3391851)) (lf 123157516566580))))))
set_option maxRecDepth 524288 in
private def p25712 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d8e5b18f5310062abc7a78f53111623540f9824f0b2e18cc2c3861d04123d6446982370e1202e45ba4f598966133a772cee50aed3d5e0b98a488a2b14545834f539eae3d4c75586350c5e16647984f5783f2093c2cb86330b0e123424f886b0412024c7a8c39713f13d3e7a881f91e9d3d5625b84ce9ea7125424f8ecc9ea3200c0f98f4f849e165c31985ad1e9b079c14346218c46188229ec53d00d13d2e246849509ce13727a2c1f3041125a60f9824e92430a0c27289691e8a248277ec4e51e952b5e56d8ac509c6248427d8ad71cce3bf27a5c96911c53d265608ac9094212542728aa3045e084c4b488789e8f0a3c56349699e8e09b413989689e8f2354137888a9e8b09c443c4f4383e6081a79ecb6f06c62df2798c1f904e6093a318c6330c623aea291c1f30a453cae561844f15a1053e0eb814f161205cc52e414f829e076c28a4f2386ca0d847984f2181123b1a3f5c4e5046e08d4140414f83b6053a238c1f31d45053e271814f0fb1058e7908aa301fa2a920a7c1631da6074c2388edf029d11c6227817309c6291c5368103067a292400c8ec682c7077c769804103a614440598f3d02c605cc3f580cf148e295c5218051024e020405485490c0e15e423881831e5a3c8a3f5c1731da605840e98f2914ae3cac3f54f41815202140408a9488e3010429d856700d211c40b3416383be144479e8ed309ca0844140829103a605cc0b18f2914ae0104028846308d63cfe0c18eeb80d23bac2ba45738c5615ca79ec4e50f4605bc79e879b050207e411b87f10f1612dc7934f3d8462079c3d945119da614540b985111e570d8c1b38adc8a233b4c28a8f2b02e601e402081d703a6295c02880690a6e14442ba8f3d1e7d1fae0208ed300a201a429b85110aea049c3f54f3f83c6049c02887eb89c6127424a8183089e29b456e8e95082e10ec3f54f3d824e01440c78eef0306113c5368f0f1dfd2cae2718b2f1d2a2caa795c5151e560a4408c4f3b8c36159279cc07500de28fa791c0751e46113c5364f3782de05cc52845298c3614a2795c17314992b762718a6d1d2a29a228ac1d71e6e3cac76984e3154e145407f810b15ba2c7c733847716313cde02881d316053cae03a8a548a2b075c5538f2b007e3b4c79984e500d214e428a85471e6e2b74148828104223c0a79bcf37017a2c7279bcf2b1e6b00fc0554f3389c60d8c1b38f31962a3a545884f03807e3c0a795c07f010a3caa751c2071d46093a797c6330b2d3cb603a806f1df63c3c51f4f2b9d8e2b02547c4e31d2a0ce4547834317153ca603c807514993c9e1038f259d72133a791c1d300ea295a790c0ff02062af22c4c589040d2e1e58a8417170d14c631685309e3f39642f54f1d88c2285a78dc62d0ae91fae78d87ea923f14d4315852e923b139448f846312393c6e23187ec9e330d8c1b38b869e2f14e40344f1580d20bd429c8f138c361712788c04100862c42787c4e30ad13c36271836306ce3c2e5a68e9516913c2674a8b8e9e0b3c140344f078c36151a782c5470c3614e2781c0690a723c0628a854701613bfe23b8a709dfb11dc5694efb80fa01d45384ef9958a040c556414f9586040c554414b8c56150a0a3c147029e052c3c24ee9807e3ba276ec0691dba149277bc31905d13bd611082809de7040c0544ef183ae08aa287c50f0a8602aa2b0c62b0ac13bbe27584e91ddb074c0e145c18c561702775c62d0a6d3ba60428ee780d214e4772c5150a8e02aa771c17316453b86019805a8ad30d0c19c45198a3215a22ffc63502bf18bc2ff415b82b6004c0af4edf89ca138c0714edd8c5614d276dca931db300c402d4ed789c60d941b08ed5972a3a545ce4ed383ae07345918b5f02e62a02308c63908f6147e28f86109da312cc75a84fe9d9f005400d81589d9b0f041d24ecb893e123416c83949d930dac1a74ec789ca138c0724e5d89663972762c49f092a0e9a761c4af05aa0e52291c24f0b2e148c30e84ce9d473a8c2cb4ec1895e137209bc135026e12a275fc4ab0882136275eceab1d6b3ad43184ebb8966140275cc61f1d6f18bc2c4451d8c4214742d882869d6b148c30e84d09d67024c1044eb1898612ac283823309b93abe25984d09d5b04cc00e4eab89761402754c28904323a9e2d685938c66164a2c5c58b051214742d84ea58c623a8e31985868a9f07c410445218a42153a750c51d0b2a086274fc50d095116ee311858a8a1b005c00c83f0858f0b1c00785bb0c56143274ec4ad07293a6e008801905cd3a6612d81d31d193a5e045809c9d2b0ae419e4e93884212a2748c09d002e0572747c5050899097e272826504bd3a36272825e9d17130426f4e8984ce13e261fc30b187d3a1e2e38e858c0e1522741c301084f108421384a8826704c409984a88747131418083a29d03130426c4e7f897e137a73ec0cf014939ee3d8826511c9138625584e09cf30f3c1bd492189ca248273bc62b0ba90ea61d48499074539d627383d89ce70f4427c43cd879a13e2738c119023639be28484f89cdb0e941d184c51cd50cd615983349cd70c64734c2b10601399e1e783ca866b0cfc19a4e65899e0fdc731c61f0bdb18bc2f64e61893e124472fc45d09f1397626784ff1cb7187472cc6330c61395e04880e09cab12dc2684e53870a0e1c00e4e5183ca11f2727c16502ed) (q (ReplayFast.packedGroup 6 0x2c7e27184e5039e2e3458f8b2309f624341248eb8971b0414027803d039e01a429d86070bc6138c2728b8d05e23a547ae8f6f049224247ad890c9edf3dbc7d3c1c916693dbe08283c69ebb0414027803d00d214dc31685cd0aa23d745ba8ed4971b138c24e849508762e745c68edb882e3e9a5c6c5370c5a15d42a88105009e3d74124812701b60604041818f154203c476d4b759ede0caa581cb8d1606013c01e8b749f53138c24e849505e2105c21d8fa79426118c5074fa58b863dfe31685cc96072c0c5c6c35906ba0d5c0e78ed496070414027803d09c6073c03485370a7218b430d85510b9a151c5c68abb154e3a545cc8f7903922c0a5c6c1cf009e041401e80690a72186c2e28b870a6a18ac2ea8b8d062e0dc25c3c03d061a2e1a78ecf7f01b52e76271849d092a2e3c5ca843b09f63c745094b29865e2ca25c3c2f105e60bdc15382af1f322e1c5ce4fa383922ca27d0c55b02293e7e0428f729f3b076c5be4b75955e2dd40428103017e3b9a571c4e316e6399c5714f9b83b62c2c0b98b4096670bc47624b1d86ce0bc401e8b1d054e0abc7cc8b8716660bda7ccc4e306792c761b3803d05e60be4187841716393e5e23b8b489f2b11dc5a04f9389c62b847338b5095bf138c5988e6703922b7a598c1c916613e460e48b389f070d740ec8ed49517138c19e82b307960ce4124817d04d613ac27384e909ca073c7c18f0f1cce0dcc0e182a315162e043cf81e511b12a2e54580e915c12e06187830917012aee01e8abb010a02ac05f8baa9ecf11d40b98f66973304140278f9096670c3c5cc4aa99552021405580bf16652a9e01e8aa7010a02ac05f8b1c9e8300f47a08b55155a02fc0574b03809e04145814f5d9672074459181711eb93e1e0ec81cf03aa3e1a581cb0315523e4604282131e052c260c98f8e8a2b14545844b7d9da62df27c7c02100ad3e0603a8f809f1b05cc58f4f8b86ae00f4157830d05e93e2603a806b15153e1e5938f8582e62c0a7c1cb1902e62d427c0c1cd16993dfe00682f29efb06440a74f7b865e2dba572cb9515ca3c641ae80e9151d3de65578ab11eef3dbc1984f5b89f63d6a29fc53f00d13dd655d836315612cae595836316713b562718ed49ee700f405d80aa9ee31cac7958ada8663113c1984f6f8492003406d4f6d8a76181c2f183c69ed73a545cd432f889e0cba78ccf19172a0d7c5ce4f698a6a01a27b3cb5b08462d22784ce9516d52b2e7848b9a957f2b2c0b88abe878f13ec1e34f65889e24227a4c4e306c60d9c7a446198c5e18642444f5789c613947ab826d04e224327b1c4e309ca220c4a9827311bd3d8623288bc9ebf092413b450f807a012c28785249ebb2ce45658b009eb7113c5cd4f2389c63c8a76bc3691dad3d5e27184e5118209bc4394f4995ce3a545724f47807a02ec05745a58c0e16927a0cb4104262ab22bdc5e50af53bf677e8ada959704bc5654efd84922ce22dfc61b0b7d3bd609781c29d73072458145cb8b56172a48fc91f00d139f601981a9025e056273bc06906e239dc29a4ad9964e09245a04ad589ca3bd2569cf2105152b2e27281a303192b260678242958f14a429940a9810a02a2562c24903012af6028818095473d640bb856f0c4916263178588952b0784145477184de0a1a395cedf02c51bde04980d08b3318d410ac62f0b31058e10a84eb09ce1bdc56281630ee22af45248173158e2b041108ac905462a8c05d872a8ee3292437b8ac51dfa2a54246849f02ea05cc5638abf15b22b0401b812d02ba10241ca8e7c82c73bf454a8163019e2b1a0b1c2151dfa2a5437b80b3158a08445518163007e02bc2a1862b0a4a29240ba8173157e2b645608037025a2b540ae8ad30812009c56546f794923d047a38f411dfa0854250849509ca2a8c114823104660a7455e80bb0ee21c643b78f4f0ded083675c820c8e5713943954f41839a072c7a44efd842a08440498efd01662b1c1188aa314922b5401f80231eae2b247a481091e82150c315852515a6072c5624ad380ea2b640258317061e0c545698acd159610a47354f57844207347514f5383623b827a8c11707b13c8631085b088e309bc2384efd9e423bf2395c7710e3209bc3954f218126123424f83970b2d3bf637b8aa301722b52751cac102e62b1256bc8450b2f025c3a44215842a2b5c2cb8ea304e6123424f8f509d470854246849f072e22c2574c58d0adf184c2b74ab7892a127c1d042159e420852401c8031243248455280c7148d248605f80bd1499200e55b8ae9017629d210ac59712423bf47518aa301262b1c11b8ad7042a235440188d31e9f07cc5b18208842b2b5c2cb81f904e608544358a3b1e973c941044ea395ae165c5518ea3149202fc56a4ea38e1209cc3b84ad795ae3b7c5514ad79dbe139c275859712423bf41358ad709ca21e475182a30426072c5604ea389ca045c4894b638b2216e43148f5895af139443c87190b2e084c4908efd1dbe2b1c5608b63053a076456b4b63957a02f456a45978b2e3b7c56445978b2e2d8c272848d093e0e5c47e4b639e422b1c7908b63158a075c7ab8ac096c7139414782808b2f3d4c2cb813f08e2200a2cbcb631e9e3d4c2cb81d311160a3c27584e9037e200c3cc81f3028a3a8a2cbcf5310063d4c0f9824f0b2e18cc30e8f5b1e96234a7adcf5911a9) (ReplayFast.packedGroup 6 0x23b418e8bb088df139427183310492060424e84950876241c0c084e309ca2424486846d1646128424a81650a6d0cc6005807500ee0604125807306623e4c5a08b5f164e2d5c0e884fb17362d24005807509c6011c197899286633e8c0e5800b1d7201cc03b8adf03023e4403a824b06622e747d384fb0392002c271804713260c7459b433189c6127424a82f1082e10ec50984fb1f4d092e271849d092a13945a88b73174a2cc41248909121a113c2368b97120e3a540e5843a8303002c03a8181039e2e2c5a0824904962d24005807509c6139402388ed065f0c745ad424b839e0bc4005807500e601dc7c98ab68303002c03b8075039e2d42005c5430016092c1978ed303ae06040b98f32865f076c125c00b0a8613ac27184e709ca0cc428a8ed70302092c1978249121224342378bad1cce0a8c5768535850a237a197c00b0a2a3b5c19784e31e7a2df45bb8e9506ce2b9228ac1d90a2a2e6429c854309d6138c250849509ce14d42a88f8d0a291546005851502e63c8a29cc331065e138c250849509ca2dcc0ec824916322ad41098537845e21ca28ac1d90a862d041978b510662002c27584e309421254273851510060d845ab85359cce0a8c297c22f1eae3d8a28ac00b065e150c1af8365169a2a2c5ab433180160cbc2a184eb09c6128424a84e71f0e3b5c0c0824b06620d9c1b18b2b03a214547338ae505463d2474a822f16de0a147b1451589c62b2a198cb3903a23b8a125c00b1dae0cbc2718ba5173e0d9c1b18ae51d2a2e5a0c0cf0d16bd002e2a1824b001606040eb85148303076c005c24b065e013c01e84e30fd601a429b862d0aa215d42e68ab1154e0cc455287eb009e092406d800b010602140c0818f032606445478f7915250cc65538ab1065e1fac027803d049601a429b862d0b9a14d4315852f0a722dcc5be833116de3c3c5848a8c8a732a9c558832f0fd6013c01e824b00d214e430d85c50a6e18b42ba855109c613941248909121a036c006800b010606040c7819303222a4c23682f895272a845498b01006e016a553c32f0fd6013c01e8aa703a201a429c861b0a8e2aa2558c1d9154f0cbc3f5804f007a01a429c861b0a8e2a9c0b9824a8fd7041407e8ae30ab5092e197854309c613945a88ab115b22d7c0eb8b070fae2d2440181d3164e113c4848a17049605c45ad8b3d063a263c02487550fd6214450a8b63040d1f5e0eb8b0716be13ac271849d092a13a427282f1082e10ec5078907165205f4227817f169a1f5c78781c295b32ac4135845f1f392ac62a1804f007a2d040828ad916be01a429b85390c5a186c2a885cd0a8e2ac44018b1103a23ddc5934b11968204147a08b069563150c5a08105009e00f456c80690a72186c2e28b1103a22ac2588cb1d16bd2b662a18b41020a013c01e80690a6e18b42a885cd15b2200c0ea8b75164d2b662a18b41020a0754558cb2715b20c3c5aa432f8a86138c250849509ca0cbc1ac835d06ae3b547c181db10062c4474a8b6f162a2ac47c34b1186b22c42558c22f15622486124821310e5200e2718f0a865f200c4908ed308ee0cba28ac1730a290cbe58f8543100624847698f97009e036401e832f1df201a2197c5370c5a17341978b2983a62c9a197c4e31d2a2d34027832e9243248423b880317020744027803d12422cd408280690a6e18b42ba855101b22ca25c0c92108ee200c771892096532ce477e8b289243150c401804f007a2d04490810503a201a458385390c36151c7a0480383b607644018b1f0a862e047b38b0a9703013c01e8b1f170201a429b862d0aea15445c3824916512e1e58f8b8f17012c460b98b109703150c0ec8f67160d2c7e2a184e3093a12541788b8d163e075c769843b08ee3b6c5834b1f8a862e345c381d112422e045c68b8703a2150c58f4b878a862e34027803d170e01a40828f9516f92e1e29c861b0b8a2e1a5cdc2f1092a127421d84e316822c1c5af8b5709f6105c5094b8d83b6150c0ec8b8d020a3e6a5c6c30d009e00f45c680690a6e18b42a8857515b22ca41248b9982e62c2a56cc04f007a150c03485390c36171429b862d0aa205f456c8f1c971b2e345c7c1d51f092e362a18b8b83aa2c9a5c0c10516692c7e490804f007a01a429b862d0aa215d458f8b2904922cd623b8b7c9653013c06d800b03c60602490c4e309ca2b644908b5e963f2c9c23b8b3896072d0455d8b5e8a87072c2a14abb89c6139412484fb12192aa601e8aa8955f138c2728b8f166a2eb474a82491eca2e6a198c2af06612a965b58b7d1d2a3dea490c90908c62432401c10502062aba2adc105020e2dda2a1c1cd09c6150c40181cf1e7a156c78448039606150c027803d10062ddc57180fd00d214e430d8aaf0a8e3e7a401c543009e00f42718107039e2df403485370c5a17342ad8b6b1d2a2dbc0e48b288ab72df47d48b0a8a872c0c27184a1092a04142ad8803039e2a945728e95045e3dd47ab85431e66084c7b0454389c62e9455d8bab1cce150c4908aed0c563e82572c4e31716399c5724aa589c60f2c06c84e505e20d9c78c8ba506720cd41b981c917023bf4476480389c6073c76b8bad06ce0d8c7b58b9c8ab70414027803d00d214e430d8547154e2c7c5818105009e00f403485350c56156c27184a1092a2e6455a8e67045e2a944018f570229))) (q (ReplayFast.packedGroup 6 0x379c742852b00960c0c6f28315062e376c6f182b708120d2c1744a5782ea304a319cb151626188c6e942b7856e0ad4254462f81562c545898c1302ea36746e98de7052200cc02d81bb037213e4315c4d70475188e067862a8a9303a46c240b189862aa411740ab8a9202ac05882111c0e357c0828df10492049c0c385771e0e188c69740b18a9202c4545462d86f60d341bb462b8062295a2d0c4c9045d02c62a480b1015508b60c38f1b0b4102c65368211024e05cc5f88be90492041404281870aee3c1c0584225844a126c1164623810a02c22a4cd591bae37246e680ab0422304c2a48d208c3715e42d2827688df01342374523896e148a1d1c3a30749185e15c8e828c27014456243c786d20f1a288c1df0a2118262558e8a8c0f00dc748460389ca3a622fec0ff1ee517ee0268f8e8bf30c5c61f404b807a012a02bc04d00ad060e028818281b7013c06d42f580860bd2196c05306590bce02182f285f3010c17c42f780860bda0b3c04102cd02c601f80b0815b00fc05640af807e02ba195c0530655061e02881868beb12ac74045ef8c4617e22cac6230b2915b6311856c8bd3188c2f7457f8c5e15fa2aac62f0aa9144e30d85128b7318ac7b445b78b7216da2cfc5b90b3d16462dc85908b0b16e42c245718b7215c22acc5b90ab1021e2f480868aaf17a42ab45f18c26180a2f3c6130bf5179630985f0891318cc24445e38c6617f22d5c6330be90dfe2d5837e8bbf16ac2f345d98b56177a2ebc5ab0bad16f62f286088a83181c2f1451b8c5a16f2244c61709110dfe2ec837e810f1504043400f8a36003a28bc517001d144e289800e957709240828276956f021401f8ef2956b12fc75f4ab189823b02557c4ab1cfd2aa601b8e96881f12b4207425b89ca096a26cc4ab09b10e5e2578396877b138c1de43bf89c60efa1ddc4e307751036256840c882712b42094411895a10421cdc4af07350e562578394873312bc1cc44db8956136a26fc4ab09bd137625584dc84c31394130425d89ca097212cc4e504b12a9e194872a954b002c56e4a79801629e253ac00b14e929c60058a7094d3002c5344a658016299252ac00b14a929460058a50949b002c5264a478016291a521c00b148528fe0058a3e94fb002c53e4aa188b213e2549c0e9177d2a365458dc8950316342c1c6130b0529860b98bf094bb031c6f2434d869a39ca52bc05d00b6046452b845d04ce06fa52bc05d00b6046c08c845d037239ba2d1c45d037d15d628482671cbd151e0748d0e8153041402082130151061601f8ee481572a0453085751b92304c6ac8d2104920414042803d030a15dc30d8547015506160288187030a04940c78ee11b3915265478105007a092402880a90a92151c303861b0af2168c0c281e11ebd15d652b8a5d0082013c0828a930492049c0c385770aea186c31685470b423d7c5248283151a34bc05480b304712a36082804115192a4e5458df094c32a045308a571b9a37246098d591a42324c0288249020a02140c981850aee186c2a3803d015702ac547c0bf1bc929865308a81009e04145478dcd1b92304c6908c93049200f4042819315260612547c105009e01045478df11a5e09240938085030e2a4e7808576951f0104082804f1516092409381870aee186c2a38a8d82e62fa404280b0951705cc60e4a819bae381c536c173186d29866ac8a5d97e205cc6af4a5b817e37ea52bc2131a5e05cc5f445a78bca169a2b2c5650c36168a524ce01141f05cc61848039ba6084c69b472b839a01a22e9c5ab0ba514d600c82ec865f002c52e40699dbe01a40e8832f03b23dc2197c331100614d403481d103b2002c52d84e315021cac19745358016298427384eb10060a8c29a8068931f04b40ae453583a214d2490c00b14d9247e17e83a69007072c03445c59dd6061a034c0690a5f002c524406980d20cc60058a6080d30cc42e2852f09c601a473384fb0faf17342a8472b9cce17360058efe865f002c52b8abb14f101a60058a6d06621714005832f14aa13ec2a8804100d239f479b406986c61544082804f001629e479c8f6d00d117160ea832e8aa3002c52d453b80d214ec30385e30785150e29d80688a5f139c27583310546128424a852e8a6b002c27184e514ae296c52682490a6914e60058213148d13ee0058a8086630724198446f923e015a198c00b14920cbe12584a1092a08bc00584e309ca2954523892114c1092e0058a568303002c526807b14e1002e271800b1d2a3b12005c1810016074476f824a83030764005c1811dbe002c75141818396002c27184e51666060474a833d159a0064072424b80163dc20c0c1cf1dbe002c3958adb15822afc79540478b821492005c4e3001601d403b818104963e245a88f0f1f02076c76987d71692074c593844f008e0cbc4c7424b839a0606005807700ea01cc0c0833104963e4c5818b568497072c198800b00ea01ac03b8181049611bc5468b7d1e1e2dbc22784fb066206045be800b00ea01ac03b824b151a3c3c5b7844f09c6011c4c7831d16f513ee5858b7d09c6127424a843b16d6105c507446f866205f4005807500ee0604125807309c61394124890908de0bc474a84fb1576113c5578e6715cd13ee2378331049213ea29bc6150a2b16e42db828a89f7002c03a80770302092c27184e5008e) (q (ReplayFast.packedGroup 6 0x12b45504ad987060e52567c2c307e92b2e1f583e900392b161c183ba957f0e241de4a57809e01441328a569577014c02884549527099427c4a8f84ca1942545cf21051129860f2819c94b70b641ca4a578d0219b4524c1f304a518be02980510c5d283e31086008c5f0f7c22b462d802205622e2c4f7069d15e601a805c8ae70ce419e82b306a9152601b815c8217042c0818548821715cc683810b1ad515ce0848105021a34322a4c107020a34f22a3c4ad02b9149e013830905ea011e023804a885f11741a9442b876e395a1e8c38907920eea116c08901bd02ae038802b00ad02a605480ab1a4e296c60e40ab815602a411683d0869b10ac21784a8845b2b9c56c40ab87a202a40558d09017e35ba055c0ab01520d3456f8127052a08b2287c3f1095108b614e822d1c410f461a680a901560f445fa8bf10a1e073461b450f97d2049c12481870af21694109811115750f461a68127015202cc0558bf102320a5461b822d849208b41e842bb857a0aec254434d8152304c5478d208163014412485c4815302ac1a680b1015230740358c9902e23d4c6d340a981620d34055854900d602a45248c7e815302c42a4806b00e60d340558527191202a42878ca719460a5456e450f824e143a054c0a9039a329a054c1270492061c2bb8f070152295a293c0ab039a1524005834d015605c450742cb87020e52058c0ab039a0b2c6fb82cb1aba0d342938b2f165a02ac0b88da70c5a32642a380e9016236022a3cb2d165e369c3168c991aba03b46774527983a0b2e05581cd0595146e18d83008597151c6b382cb02123422165c5490a8e02ac1a68a491ace35c40b88d5318fe0084093862f0096149429385730a36060c0c7815b07e610241658d6c8c5f35c40b88d53024e3424109862f0306063c0ad84091ada0c546b740b1853a02c2524cacf001605c46a9862d1ac518ae14b84f88a8f15241a68171015629242a38dbb1c42329c31580e91b1918ae14e80ed19f602c60678ac9016208e22a3c0ab069a15240b88a49024e09240c385771e0e02a4315854718e918ae1a681270492061c2bb8f07015215e42d28f3b0a5202ac2a481711492295c1e88d3718ea033c0108239009608446a28167062e0c3c18a84150c55295e63a80ed197929260058a0f941e2db46dd8e210c5b06c4019805f149218b45624a49853e07b2507c1270492061c2bb8f0701523d4c68c48039d4e0a1a2a4c0ab039a15245f8462f8aee3c1c057462d852e07b22a4c34d024e30dc12481870aee3c1c0548be88a1f09240c38c75080315dc78380a8869b35641a68c93015603a40768d7b19ce374c14e8adc87a30a0c14e880315750d3605581cd015635641a68d7b01ce339c018805b031e304c7a98d9d1b9204946eb86130aee3c1c1e880851a410f462fe8d20869b304c0558dd31b92356458a8b13053a0f446f18077069a07346eb434d9ea636740928249030e15dc294834c87a304740f683d1036a06dc27c434d9ea63674012804b069a2afc6f1434d86062c54589829d03da06d4316422387023b0a055c0ab1c0210040558a0e830b391c1b48e44815702ac1a681851b9a357c64e85491abe327461280ed19ea033c5a58b4d02e236c470a8037044506161a68401030a29840b98a92830b10045308401030a2a2a26ac52502960702200cd59080237221a6c0ab124213546e68d5f1be230940208127069a3614524862f1c2205c46d88e1514ae143c6974a578066009c704834b08120c7c174801b02b9143e0428a4900e603f4287804f01fa02145248ae31b62295c7094a8d840e3adc2d7828694af0c541878e091c1a00cc5654a49817634ba317c07301fa34bc093808502e236c470a8a490a1e009c704840902b6063c52b4623826605721a6cd5f009e2d2c14886231a5e33d408180b700462a340b88db1006618bc1a64ae3863a0c7c7068e0905523cd455bce850a2d2a360208e1100ee2a34025852515c616e2546ce1114930c5c70944d5951a02ac572812702de05cc6018bf1188606145f481e3030629245f88be9006629ac49085771e0e2adc10884d51603016c0ddc1bb037213e2149c29309f12bb600d82e895cf031c05d8d4495cb10046ac4ae386ba076c70b4a49817a31020c2c401015605cc5fa8a490522061456fc0b302310616148818515bb033c08c418582e6049c5f48bd7010606140f18182830b040c0c24ad99a1e02fc6c94ac589f211640ad4aa985520bd21a6c05d069a04720e0c103010a3cd20dec1c109ee06f252ec2b106360baa2eac5d506e118be01981b900b518ae69f8d431cd63502200c0ab0c5e35ec6098a5d15b2304c6f381751b3a01e40198401031e016a26ac2930c5510066ce8dd31a4202146f28ac50a4a100400181830aee3c1c2fe44018802012c18b8de2880300cc58a8b1300b601740dd81b90696376c27c83150526135c025823b0a4a08440a58ab68447181c554809d08020234254822309aa08fa56cc0e919252b2e204834b05620ba2562c085029617f255fc3171bc929b615882ea94af06140c1462f815618bc649819300de304c6e98a6d019e295a536c2911926008469082390422379405f8ab70a8a14c402b4a5781da339a319c5b7051118be055862f0c66339c6e98a571b3a00cc1088b151626088c10e8d21182602dc03a8023156e) (ReplayFast.packedGroup 6 0x2c241454f3d802a0572106c14d0419029625580a49e7311844fa4b7796ee1342799c26f12313cae1b983d29da3118c7684f278b2208226f1cde31ca93c9622a84630be218e427f4f239516395278ec2e11e33055c2084f0d8c423d6276bc4bb04e23b5a785c46716f52ce601f8b389e1312cc7324f05941e115277ec4c10a153b5e0b28e989c4304bc0ae4d0f88ce2efa56dc4b3096e2012547c4bb151d02c608280b095a312e4710400580ee0012566c4af1a1d0f1e08683c6826b04d476b4ac384e23aaa2fdc06b0bf52b0602784e300a62b4474a8acd00a22b0c0e88ac103aa2b6c24e84951df93c062828b9a9dff0ce419b838305660e62524c04f00a2292277ec4170876194277cc151033d3bce329845b0d8d3bae049820e9dd318842674ee7887a1362772c1fb044d19be0a683f68cc7198c337845d03c61912337c66f0ce6118c772864500a60134028819d0afa178c22a86729dcb116c335866f0c5e057c771c60d08f53b860a48a569db7005c008815c9daf087c0b6411d853a047276ac12d02d93b1650784d09cff11f45b184d29c2b049c0b34b8f806e028a4d0ce7f171e35422fcc5f9134211844d145f988ce118c4cf45c78b8e31142fc8c488b8f38542e34ec187fa3af6651847a876f02441db4eb987060ef275ac4a9056e3aa61f7801c9d1712cc7454ea785560caa751c42306013a8626284349d33119c27f86370b2a17bc10b848508351b461ee8a5708ce1b4274bc03500b53a4608d8d090231349e25a83dd1a4e133a745ceb509f93a260498b149d0314742694e6f81fe39ba5c6cabd0af62e3273fc0f301ce3202737c07916a9398e0408f349cbf1034724c4a3073139061f3840c9c7f1894269462b8786177c2a6429f853e18aa710c4670831385e233827116f53856187830d1c9138460a8820f1c1b300c1fe4e0996ee3d62703cf250a9d38060c9819717f937de015819308dd37c67be824a984b30947a24de7860611326f1c61f1d6e153a2e3ce3f062e3902003c5c71e263a1478b80071e69376e1f3840e9baf128c24b83a69abb357460c4dd3889a112c1f384109b9b0f741fa4dc99d6e083a6d8c4b309f9369e1378eba9b3b040c7744c378b12187a5f7c14d1e852ede61b84d2976b2ed45e48bb301d22f1a5dacbb5176e03b45f74bb581e6039c5da4d8d82a20ff264cc4c304663262546c1f11519362e75b85af1b13079c14545278552149a6c2c16f02e230a26c0ca571aff300c1034d7b82e6031466d4d7197ca02e45e74d6d87020e9a549c4e5152535ae23384fc9acf09c47558d63850e357e2db863a9abb05bc6154d5982e605c46d540058a56171c18682f3000a012a6a9c103020a3aa26a1c1fb1a83099412d4d3f8b7e173a69ecd8902e635fa1dbc3b701c90b061c582c1095134de2f1858695cb098c5724d2f9082025c3a24d278c3e17b41fa4d2189ca098c27c4d19896a1332687c3811a1b13242544d098a123a22683c4c319f7112426c4cf587be0fd21d5c389077619b41d5420d99ea17941fb847f090a08342674cf58b1a18941058481099d33be22885ff09f932261f38c8899cf13241d04b3588c60f7c59a8450997b11841f284508a6b004429a4ca784e20a22031c03500c532960ef847a994717a43074c9d87ce0bf421c4c998a0e136a649c06b004211ba644c43f081931fe0a483fc854b045c1524c7586e60f6261fce5909fd30de30f8eb71e8930c61048c258b2218a42684c1d84ce304e256845b09f1300e2f2858c97eb07c404b8208923f131448f4bf183e23c9a5f4cccd01d2314a5dfc2731cb92ec630f8eb71e852eb61f384a897570f7c1fb4ba59d4218da5cfc389077d2b1e010804b158e17ea5cec4b703f209b47544b9b898213725cccca501d2362a5cbc4c10a0e13725c7c0ed191504ee09c813b09512e36028853c97170ac428d4b8780ea01dc6d94b81817e02ba5bec25701bd2dee25c84fe96ef18c430e4b7587fa2dce73184ce96df0e2c1cf82bd09510fee1ef83fa96db283c2294b6b88f62d8e28f8624808f011c1794b5f98ce02fc62640a1806e02825adc07706ae2d525abc013002208125aac03f1dcd2d3601d801c96830fb426384a8967b104422c845b00c52ce607f8f05015d2cde2298b3184d605f412c4b098b7616c2572c27b03f60962547c2731d79295e1ee83f68da3106c367c5ab0bd5029628384f8813f0294008809e8d9b118c27f46c585aa0e6a35ec5050be91aae22185f48d430e54251840c8d030e0c761465196121b3c32885050d7919b615c83008ca319b434086508cdb19b458486cf09561aac27c845d0d411aae362849f072a1aaa340c6d100a6013402881e3033a15f42f18ae48cdb2cc4049804d00a219b4340858d0b0e160c7978a570ca205140cf46819e8a083c3408145151d1b1616186a10d560b7436286cd07be18bc59ac3f505df17a430042e585ca00541774b33806a0d1c15982e696632c543554b2f890a0fd2596c383073109461378250965701340288a6096530e0c1cb4b2787062c8e16e8398963f0b641cd4b1d8a120f4a58cc1f104e2086258ac381072d2c462f1857c96131b4425984cf1612187a585c2dd08212c260af86d100a601445724b038b3616ec7a24ae7899208a2572c6cd08ab118c22a4ae385860e5256fc4c907492b761f5801c9543)))) (q (q (ReplayFast.packedGroup 6 0x438e0f581c6a1c32fcc6aa81711ab5437e1379002a1bb0c041d350b19b9642c286dc26f1011436626483a6a1af129424b8228a1ab0f041eb50d387d6055420748d791ae25aa81dc4c92075147628e85a0833705fc0cd50d187922afa69bc17f216634dc229414f8aa2053c51f50cf83e6432a866c2d3070a0e627abc4c51ead36a66d48df3193e06546da4da99b5206440cb8c9a9b53323c0c98da88f1b09c4137878ca19709bc1274df18aa201a46f88a509a1b0e2468650c984d63972863c03b0819053e0e9814f0326092a316c0170c5943166f28c4102e6384a861c2b300390cee19d83e905661042860d0c119aa2f6c05d8cbea18343045f580c11a21430605a80b717ed37c60e98df0a17f113c0c150bd9f3201a22c5c58b040d42ee85681d715cd2c6625d8b1891af248c13688d6a17309bc14450b786660d3a855c337077d39be0428e6e9f6b014c1b18fb4a14b42ac67e4d9b898e372c25448e5a14a23926acc26f10dd3036011804a980330346008d591b3542d60a28176a16705147a148ff928a09bc47f50b189923d5a6e5c1fd216130366068dcaa16307fc00e48e591ca09cc4464c0d82ea05bc60650af89920e340ff84a8a15b1324115487b9ef621ec27f50ab9a7602dc61c4dcb9b96356461050a9840a0ada853c8dd04e62202852c27110f709bc43d50a38116023425450a183e607c443a4bb197623d62830d0611ef5427e0f38d66a13b09bc785509b9b92183280dc4cf1eb2406a546c26d151936c67868db0a13320647f389468ae715cc1a84fdb87023f6a84bc46304e2397284ac6350bda33d2849c4c5086d411e30f85ed208e33d2848c44d1c59423e1ef8450a11b0f04561508b84e20a1a844c46316d63aba7b4c5ed1ed1421e0a49070a0b341640d050859abe13fa75fc4bf0a0a3afa841c3e508a5420616783949fcb3f941fb507f898a12a4754c3ed1d5141f616783989f833c348044e3f87be3f025bbc4b316ed35fe71f83f687f70b0c6bf83faa0f7118c229507983c605ea750c4a51d4138fe2f28e3ea0ef049c5c64e4f8be615c47274c3f987e182a7dbc27108c63eda83ac04902f541ce0fd8fdf1dc941c60f38ebd175541be59b89fea0db22dc1388a04a0d705448344f1f88c613f478f8baaa0d305343c54fd385963f4c58a506783ce11ea832c0b71a61418e56190619d4a3ea282fc3df08a5415e0a69056a0bb41645d5505b846a137282cc5850be5415e7d48c03175541560a890539afe2eaa29bc53708f941468208286a09f328c23e504d96120822825c3e5097a1184824c1650835411e16182caa08b05340f88d80a0870f2c1d250418a3e16ca81fc1e70f493b261948ec8a06b11ec30690350c1540f60f1847aa0770e2c254503988c63ffa81bc32905860d3a81ac15f1cb22cda819c4631ef540c60e8822104b140be0f2847aa05b16ac30547ab83ce1eaa702c4751c0940ae23184bb09f940a61c484a8a04b0f9c812502784622b9a812c2fd1d41408e2318478975b12b45d64b6d96da133a810c4bb09fd407e0f18ffea03b078c0cd4e9989763a6280dc4b510cd4066809825891a312cc25b84b511a1405e1f2846108a5405612d90138402080c00e4b5b80a62d6a808c3eb0279403e19e8352a01b0794143500b85660cda804c4631b61401e23183ad1d15401625684e504020fac2544b3787ca11b459b8b7a9d6710f426f448786fa121c75950039ac613fa800c145040d3ffe5b58f589ffb119c23c4f7388b23dca759ceb307313fee09981589ff3118c228847f09fd3fde0a28fa89feb11642084eb589ca00741008eb49fe7141c6904fe782a212cc7f34ff187063fbe16e83949fdb0acc19d4feb896612dc46a4fe985ba0b2a7f3cf590b13399430f84850b113f962408d7e9fc73d74269451d84d61472775ceeb16513f762728fdc9fc3131c1f784a89fbf074412c4fdd83f62b327edc39505862dca7ecc2b31faf00e41744fd58126153a7e9c2c301263ee41fd4fd181262ca27e7c3831f9b00ec01b83988bff11b47d385ff16f53f2e25584e503f6130c254451d8a3a133a7e4c27115192dce5b98cf49f8f05345464fc580760baa7e1c28b021e0f527e0c1491cc93efe30f80971b91089e2618233044d3ef62d5861c9f770f7425a8e6495bb104c20782e115b93ee6601820e9f6f358c7bd4ce78712339a5d6c4c917593ed60408e6e986f30dc72a4fb39612083a598cb3109fd0e8626282fd07413ec608886f09f5f12d42674fad822e0f5a7d5c1511f5307c41034fa787ca11b42284fa384c607ec13d825a9f4300cc02e4f6f84e23dba7cfc39101ba0ef27cec14d14ad3e6e15c83368c6718cc31d4f97915209c44ef4c3783e230da7cac3e71f2713142544f91867e0e541c2838306791d6e088875a9f1f3d742684f8d84ce02927c4c08901393e1e6e984129f0b07c41054f838956141427c4f8187160072569cad309a13df62f1860a9ef712ec13884fe9ef314247954f77898a10ea762c4b51d8a32f27bacd6b1e1b3c3431b4f7385ae32227b8c13f08213dbe2c5854e85830b0419e4f6d887a0f9c7b04e41887a39027b5c15f1ed3183423c4d6b897235aa7b3c3df0cdd3d9652b847b1ec705bc20d4f61897e10d24f8c46713e13d7e2dd820e9ebb372430f4f5b803a080c7abc38d09513d261358e089e83) (q (ReplayFast.packedGroup 6 0xe7c09b48d791ca235a659ce55119931ce05f80c5018e32ca637cc6f032a06446394c6f98de064c68b51599b962b9a8abc6dd012e1dfa8aace85005d263e256898ea2a7151478d8612a2a303fc057513b80760bb2563c06b158d413601880a29f2700d425684af056644ea6eac0ad174d32861218ae6801b2d54003800d05e5325e6dc8dd502e230d25e1cca1192e2f0a69ecd3d17f121d6137827110e935661388d589a9722d4480826d128d334e1c08f92934326846694c87990e2b0a660c2d9059532160ca819319b5162e075858a990707cc8264be997d2330260dcc831a9603b46664bfd895a116c6844bbb81da32125dccbbb17fa2ee40c88bbc97fb064c0ca8bfe97772eec5fe819718352b7622c8adc9ebb05347ae8f58a03f118c80f514f88b210328a6c09901a5392616e8e4916153c9e67a8b730be61204793513580320e3c842c0df077d3c6676182d5070a403a5bcc26516f2379e0c5901896f3007406e901492d3116c1718f188def01740e245db87d6055458541f784de421485c409583ee0254104437f84de25a485c4343895a12bc5a18a5d168d047653d8ba1061a2e42056c3430126034c2ed86f7023a02b45bc84ad091612ac248837f074d23ee03b8075169d02b637b834311f602cc2558a7b15722d64011808100ea02b25bcd13f14f6008c1a186f70956176c6f388fb01662ae4040837b174201dc056c04b0a4a052c89a80ad16f20844148823a91f7176c18188fb14f60c5c1bd8ba0a27b072c21b5063810202b2094c1230252081a6f3c4ad095611345b348fb895a12ac6f345db891612441d283c1229e1bdc1a18117095a124c27a84ab095e44f42ed89ed127e27bc5d890631c1223ec456826b2299176e1a186f7022e453c2458491074a0f0489e858906861bdc08b914f091612441d283a7078244f425584af016612b41d7894513f6176c8318095029602b455c837f089944f625684ab095e44f40a689eca27b44f4256849309ea12bc0a6893f13de3824135826f11f6062412c4bf1896e2fc28a7c6f70686045c04984ab229e08ec069514f8dee0d0c08b84af103212ac2578847091612441d283c1092613d425788491c1209bc135880b229b3f7c117514b90c605243c4514990ae05243c15147829a05143ef5145890a081a37bc6f7068544f60a284ad095e44f28a1c4ad0956111a8a0c31d089944fe25684ab089944f60a687ca948b053441f437f85fa111a1a1c343018a02e45224343868612ac257874a868712bc3769127095a12bc3a242ad86860dda007c2ad06fe003a2afc5d90abd44ee1a382eca2730c941939137869615e289ac1091cc5011e03b8046951712dc5455133895a12bc53651318df205443b3512f908e025c3a55093898e08ba129c1f302fe094a7bbd0931eee0bf42265049897a41225b6c3e508c22db2896cae92169417682e819aa1df077c87743b582922eaa15fc2bf076a0cf2895c22d077d44a60a8858884bf062c12f4aed80262bb2893c14d0b1142c622d840ea09f42c400e4dd1a09e0ff26aecda31aba30226d1cda302e605c46db4da39b4605d46e841f583ea0822892c4eb09d206fc6f84e0f86b20d747075123807a01d42a14549825a1522890c38121b134fe25788e389c613e2089c2ab065a34fc16440b184920d8c22780b111c6044c38c511fa17a0acc0344adf87022b7a88ec4b316e5446e58a90f380720e52126c27303f20932209c4590825357e044808d077931ee07980e718f5353e25e816521e5321e6af8ca698fb31f407680e7190d31f663e80f31a9d333e6678c5499a7319c66580e919a9332666480e919a5333e66180e9199d44660a2814910c52d8e5b1847ca22f445c40081450f2d445e0a681490ee9325e0b98c969c0318b404e4da580aa36a46d28bff061e36ba6d2c1931c020c3c6d25115802e0272706ce0d0415444e851809ca22304cc2a4510f80720272886c13721c1442e76f852e80430084025510986520eea883c011220d093e0fc824ea20f006417450a98036006485451058a0a0f62876c3e7087a103a6b1cf0b03ce358a3b0c95d02221d827f2c03f0082086a2c4c58908fe3f922c4c589099d2af625a846d09f92aee253849b0749186e72e8fff04d643b22e9ce53072914fe2f3863888330e341d3424788c612cc1f28f591cba36c47ff861f0c4a04340f4815f0bce2aec65e841906c2010c157853f0ba60caa095c2470256186c55e50ef87be17942f890ef07ed432623190c90546077c7ff51039e5e093a7b5cf6b08a1440628284d8974b12ec5d28eaa8a2f11740f6402f855600bc28b50ff826e05b24b4c9690b5d36060a68d8099130b6422d8c88a1fb2c0c1274ea59d4a3d1287dcac321f3357c85c4969842a25a25b1cb63099d43de0f98488a1eb3adc0f98487091143ce0fc826d042d43c62f6815f14ae43be82f813f02fa06fa876c1df05413d961ee86350c6e18e42f685ef0a3e3d92875c2d915b11b4625c86d0800b0d640024f1d88ba3c72585c459161543a618e8376a1a7116c869505b8986141482d4b9589c62e547698ee79d2a01a26a9c0fd1aa5001e01f80069af705c46bd45fd897e3b9a023c313004e012a000c0bb000a0c3474285fd001a00040234d9d809e36727a0cf411e89439e01c82e695172a2c26750e5812e30c2826d04d2171) (ReplayFast.packedGroup 6 0x3eb2626c2351899053e777814e804301ac0104f2b8a0a3caa8afc3812235457624a849d08ea10e42718e9503b601a2871c26721c534362718d0c9fc307f47f04e638c56398a8a6c38107760382756c0371d590d1e04e809f00722b6201ac03505660d1c17451058a0a0f4a16bc45906e60b5c1a74ef785623bda806c3f3088d402e2c181a09f87026c16d839890b710ac1d348239046216a09ec1690279208e806882296d70dac882486b8972119c7b28d6a90d30b341ca485196d6133a422c3e71615208e422886b0a0a21a425985091046079c26786250c52147c2db847d06d63f0a422c3d310a2211456c900b158943a622e8a92a1cb0f7482450cb870241441ca50839e4242e2806c3c910a12abe2208aae9b0310f464c49f593ea36044f74a3b87ee300c8064a3588c6119c51a4a399472118451d4f69898a0e9a79fc3e508da106a62ac1e318a914fe1ee8d6b0a7e2b42638c4631ed233d261fcc3f08f131be0288f3e9087210c6378c70a0b30e0c1e483d105660e8a828ce6d07a53fce2558ff2a01b07cc1054fb99f72295a7d2c14d1f7219ba7c0cef104513d060f385149e670e0458a839500720ba475ec2b1074d2b9e13d81fb15cd3a8e2b581788eff449c3bf4e8788fa147c2c64e7382a237be2f68eb7228a0fda065c03f007a032a692c6350c763adc10a85b71e8a42e407390ca9a2b25145cd872098db11b48414b9b846a2e6a635c5f504751846308850298d302ec05e8bc080030d640004c6785ae104a421c05518de34540cb8d248e8f1d1c04b884298cb42548154c638a123482630c46320bd317e1368273125d0cae1b0832a8803049c200861298bb05fc80b4c5b811a3e0262cc2fb09920e0425782db0636372c53e914d215a04dc00e4c57806201722bac48b092a15d25c0c14d1702083a62ac4671d7a3b82629d05907ed31466f78dc702e2312a627c84d0f023b844274c4d8986137a5d9c111012e3d025c0cc0307f12d7e1c582ff074d2a0e54189de950b12cc106c85513be2c540498a83041a2832541cfe91379296e0248c348baf414423d45cf83a2424a2dec019002a02722b3c0971079158e27784f70541145e0ed8ed2893307c4872447388b610421e3c49914b50d4e0498c24849b05fc126434184e2403217cc4af09f10bd61a38fec857b022407041b388ba0d520c3c12d1699044e089915f02260764636916703b231b40898bb3030e31ac18e916d18c1061e6358113150a2a0c0c38c6108520c0415e81b31daa40ec09a8c5a83673ccc5d9418797660764636916d022731648b1818718ca3164089835d039e31b2089cc59022645ec62b818718ca175c5d9803d0366014478b8f3b1c2a073462e8213189906ce7518c58830f316463581b3039631540c381c918ae049c18e837b22ee31b4874811303da145c0e6818f18ba0bd42b185671e36150485f861318c6313c636915d078e31a217ac1ed17662a140b88e1518a608440d78c5b1f0608ea0c3cc6b036645dc63681c918ae43a40898127039a0d4c62e83410692318c62f8363089e0aac19685cf0ba23cec2bd85bd1c2a061c13984728367044c6358c6116be45dc63681b317020ddc17c83671766072462b835306820d246318c5f089e0c241968fa505e90be615782a918c60be462f4b81863e317c1548bb3063e317c0138c6706060d9c17a85cb0a5a459243bc3770aea0dea0d9d16318d62d7c6308bb310ee318c17c8c5f061231846358b5f10ee318c17c8c5f055245dc636836702262ecc01e82f51e2607340d98c5d18a20724039917885f30c7c8b741b398c22d7c8bb8c6d06ce31ac0898bb3150a2a0c0b881cd03da314c62e81b3035e39cc1bd831f18ce317c62682a90426042417c8e87170121de630917718da0d9c08982af10ee0bd42e18f1b03da07240c78c57024e42fa8b1c1cb18a93a8e0e6916296bf3184632835917660c342eb8113007a072462b81cd22c63a8c8b44353950a2a0c14f8c5a8227072c62a841518d60d4c0e78c6d082e31845af866d022631948748e6b085e07b2089c1c918d6073c63681cb18aa105c630841516be19b46318bb318ae044c5c58c5e8227113c1b180270626044c1f9844896bf0c0c63581cf18da0c7418d8c5f03922ecc0138c650bae072c62a835d039a2d7c8b9804a86a7072c62a841518d62ecc0e78c6d039a072420b8c611716317c013917d089219b48bf8c6521d211641a9517f97660c4c2fc517d98d62ecc181831d18ca319c2eb835d22e645961799164a2f7072462c4aa986b20c14554516d86ce45b48bd8c5700a2457c633830f03ae31746268b5f021200328bdc1d122bd45e662b810122d145de0e78c5903b2457a3d9c2b10f6545968b28c50a2bf457c62a408f811e024421644338096000e0018166885b10b421984a884c30744130517586ba3c5a8b9c04118ae014429285b922c7458c62e517187820ea2179c073018e012a003c00705e5175e03b8bb286e3175c1b8516f867e0dda8b6c075176545ae2a685cb05ed45a60288f16969b0adc5a6516788ee31928b2c29d18b5458e0848c4ca2c30d9c17b515f82e62eca805c33f201545761dc8e949e6705d46294ea39e260bda43bcbb3061e319a3d9c31b1d451e8e79989628f3b09c413788768f1b1e343c7879d04e61eca3c6c78d0f3609b43d1515b873a))) (q (q (ReplayFast.packedGroup 6 0xf405a80b306a6099413384f109ee15a40d681b9036a315c826913718ea01fc308803f0eaa0a040eb8b9b1ba6368a3aac03d009e34ec71a8df91b7a38c40e082ab024a009455b4611809e37cc6da8e131c1634c40929155038100fe03980fd050a04540ba855d1a363c1c0e0402f81621004059835317d60704742802f178206b40dc8c1f024a301a017cbeb010a00fc0278bc10ad206e489b8c41180e00bc61e44018162063c07483cf016634440e085450a6217ec5fb423d89923bc48ac40b581620994133818f059613c486583cf162a44dc1c084f509d6035411e80b507020e7c73582b108020d346ca80e9195d100606a80b3043a458c09b813b0c2231dc6548c9b08023252308c61101d23442308c0e91b1e360c2008d7c847b03541168381047a0e7c158809909ea13ac8b18ead221908f61c080b5a2f6448411d40b186a6099c27880b122be2c54165809d011202d43089137047a320407b8d508c2304641ec40b581620d4c133818f023202d21a6c38119a610847b44335820a040c69d423d9cce1c5205acb1522be0274045807f05960e0427a84eb09e20f6419a9137016a39ac1a6823d1a22364c5fb8c8b007e040c4728c92847b013c07480fd18ee32ac6588bc118d20d8c0398b54816b0b2c1ec9137070245ec6b684c9047a2e62058c26506a6038c04f826709e202c414081d3039a084408c81db07b226842b48611016a039c2b387551b06365c2278d928c2333546658cbf19ee340c67f804f01fa021403c83631e0502c630884f509d613c427b80b1122f3a441ec480b812e1c8238cc80b23061b9a058c26506a6038c04f82671cce26842b481ad037206d448b81d90e3233546658cfd197e340c66f8cff19e200fc09280b08e3302d40738d8f1b26360c6cb8249089e202c38c40b59aa2342c6b78d611ae602d47da4917922e255c6aa8d6102de356a4abc0e71aee361c0b78d7c922f337c67b816f19d5202e04b880a92230d4c132890c91cb13d4275835f06c636446cb834d1cd523861ab846e910b04641eb48758992072c117472588422e2a38ac3811cda0e52318c10f21a9184627a84eb09e213dc74883d686a713c4132835307920f448c085999f360ea21ded16516290d4e38a826704ca18441a984c9077a18c426285990e4a255c4708d0f1109166638a826704ca18441a984c9077a18c426285988e4b428443a83890e4a244447a83951fde0b0c693890e8e4b0dfc7a28c830b0e03ac881437f81ea03bc1bf471584ce0994308835309920ef431884b110be245c4ae88c7214209b47a580f5151518c651588e510ba24544ad88c5214234941e08abf162a036404990fc8b3321644078d0f0ffd0ef613288f906a6132430884c513d2279c4f18d0f11550d4e1a989e906a6099c13283bd0ec20e2459480930b7a0d1c04583a712ba217c48b8f451d6e16bc4e28289044609ac1368301230a231a1dec26704ca464c5cf8353162a024c318895d10be099448b88c71e8a09b42c38eb71e5e16bc12780eb05110d4e1c49193077a2e7c308826704ca0d4c2cc895b1652024c1e0885d122a34944628631231e1d7a318c389072a0acc27a84eb22fe088c8c545998c22279a1a9c5990966099c13288e1103a18c449e8353162918c6133859904ca464c27a84eb127a23841c483bd07822e7c594839501260acc318917905e21c5466082fd12aa14fc4ab4715925645fc1d687248c6320740f98885041209cc31885868b330e248c983bd0782099c13285991e1a45a22ccc38923260ef41e087151b4e09bc0f985990c6a18ec75b85b70412039c14447158712464c1de83c104ca1c5443a8e088e2b09941c49193077a0f0447a891311f2088c477913509ea13ac8bf90070e29464e13280d922e60f041169193232a099c1329199232e2ca449e5199965220fa8cbd1970b33369c2cc90cea32f2ca447c519584ca08b459489e8a327099411686111652279a8b9c389074925ae0f3896a9d9b09b412746118c2228a62608a2387120f241d246118c2213c44d384c107120b2c2fa917322f63ccc17e8b8a8c231304278861109b127d68ca893c8c23099c132861092b312947c0461193ea13c4511843d226a0e8c8c083c112b2208c40e885f0c22203a4acca2912b225540a68fd3127928a65148ecd143a243c308c1e708c609bc308519183e6414e0a690529d9b3b34489858b829a11c60f9826f0b1611c2766c14d1fa6414c0f988f89453288451489e9029a3f4a511c9f5226a13041c490dc93eb13041c484f123023b3455a86ab044646448c981e7144623e40f989f49447465c23384631445465e308919584de23e28c9c82303ce217c231861104de202a8c8c2231279463e0888c82a31b09bc6b1518b89923e6c1d3518980de11ba8c3c94108da250a8c2c4f509d610b41174e6386d2398a841d0831d5d460e04b87109a4b07e46928ac2a30344d41e483d306e60e8a8bfc389162a45dc890912b1fc219b28bec059013945ee26083a6a2f30e2486c5177a2c62c521d1c389074545ce660838909820b2c2fa82d3087a437210ec21d05013a967528da6a2df039c85c516d84de2dda8b4c80f103a369c42f516781be43428b2c22d21a1458e04c809b00393cfe25c8f3ea2a302f48a84f4781fe3d1a669c4af19a544d61999134a24701448914fad8a12) (ReplayFast.packedGroup 6 0x31cc06180bd1789020e27880a901060b2c890810b1cd6021604283d8821702a4041912105960ac458a809922be0e0427a84eb016b3f8400e4083815213c45cd8083005e0d4c05a810b0782038c2d68e591b4e2772085c083005e02d413780a909e22e6c1a983d7021e27741448f211eb102d61a989de80ff074403f40a9810600bc00283530152042c05a416b8e9a025c424410b899213d4275838122be2c541658093013a42bc6b683a507821c94085816b1d4a1d5c64180c7017a2fb20b5c6ef04de044442990f91d75042e42a8b1501263d142c8862914322a1426740a989ea13ac27880a906a602d64ef83530e8200bc2788267110a0f0404180b104de02d4071c1e70ee102d62d68e590a06118c41140b183ce2eca041c35304ca13d427584f1010623dc054cb9b0d7a0e048af8b15059645ec2de831b1b963a0a041c35304ca242c04180b101a2020c049835304ca13ac05a88f722be0b2c04c8acb015102d605a89051eba203205ac813224e246a041c2670486020a058c26704ca0d4c08c808511ed020e04184c90162457c58a85bd1b963e02058c4f104ce020c442826506a6038c27a84eb09ee027c38c8cc717a2245c1328719013e0f3c66880e9022606e40da8cdd02ea33ca041c4eb0162020c06a40b18992457c165895901532b340588dca805f02d427884eb09ea099c1328353005e02a458a809311be07cc4a88107950a3d2a069c3011bad02d61338353103502c6158912081530b2c1618b150126457c1c084c10d7a3c048bd87b306360ac41d28301078210f42148421069a428c0f7821d013a2e6c067820507b204ec1b581dd03be3a1c10488250fea207c632882280eb09941a988f6805f0d4c133893a800b13dc1338353016200bc27883d307b2001403a83c10166021405489531a2a02d406985731d16117c5bb826b09920d4c27a84eb035a06d40ee821f0581034e745845f16ee09ac13384f706a206b40da81dd02d6461a05ac35304ce24ca03ac0b1005e13c41ec810f000a2e6c03a8353010a277484189de815302c4278802f07b2001404280838106034a042d15f162a0b2c89080cf010901d6058800509e200bc1ec8075019e020c8af82cb224202161588dcb0479020e0678083039a074c0eb90ad03fe41345c781bc8107033c27a84eb21ae089485781d1209a2e3c03fc1cb037901d61a98265007f2c5447b4005816213c401783d9021e0f4c1e0826506a6038c059826709ea13ac0c78281007e1af478080cf162a01d40028901190e21c2002c3c100fe020c45a826d1ad238dc69d8c39038201dc0118e850a56001402580471c660c0c718839d17160ac421e8e8316ae0baa041c26f217235a471b8d3b187216b40278083066a01dc72c850306ba2d5203fccfd04de09b4460407581c623744a9888304e635a471b8c3904e612ec0fc8ba50a02021408181c10c6e3a142ca852b000a085c0238e3302e238c474a8b5b1b7601ae01d840914b900fe278828107b2043c1e983c1007e01d443688071cf6239c0f884b700d62dda03ac873190e204c49181f11e4612dc618809300fd00fe087803f00ea09b479190fb143101d601f8075118101fe58a8d4a80eb45b445f403f807e223c44687f509662ddc0f9806b9862024c58a90a6807f00fc0678b1512a62a3c4a2403f9c4a09cc4a9402f84ca0d4c071802f007e06bc0e590e0807f09941a980b101c600bc01f8d0b09e208446b080b309ea13ac0c78bf302ea35540dd806b1902042405785450a6217ea035cd651ad208840b98d5a807f09941a980e3005e35846b2835304ce13c46358bf304ce08ec27a84eb09e213dc0ba81731aaa356c0dd81d91daa04b422084291eda0ddc0ae80150076403a017c0b5007e02c401780b306a6063c1d48e95015206940da81af00d60a1471a406b81b2042c1e1855d024a01d40e08d4718ee2fac035807e80eb15142a68f1b0bbe184c03a8e38816b00fc058802f01660d4c1d48e95039a02a670d8e13016a34c201fc0b1005e0364059835304ca099c01f83a906c23a547228d4503a6041c0e08dfb0a96153428c85df050208440eb81db1bca02a40c28e471c2a11b41e243618166074c1e184011a8e041c1b080750a82448c5f544018166040c0e0854d0bbe01d4200836303b6392a200c1c10a8a3dfc6ce806f195a44dc7538e3c878737fc69480b5820e100201fc0b1005e02cc1a9818f007e15a40d681b9016a0414142855d078637fc2008d288abb370c68d840186c218ac0e043c38166049430985771e0e05d40e08bea850b37ec6df8d45024a454c0e040b59c7238d408383610786178478381c11a7500fe058802f01660d4c01f8e39020e34ec1d481c11d2a153471a85df00eb0d841e1403f816200bc059803f00de01d405a8d391b3a0d8471540b580ea00bc1a983a91d2a389a03ac06f020a077c05884f1005e0f5c0598353019e0ea403a80b500fe3a5486240b5988e05cc6f6407580de04140ec8e9500ea01fc0768d0080ff013c1b0853b1b3a00f45f540759a8a06146ce403f816632b463b8bc100ea36741b481731962076464a402f88020f3c017803f191606e40da8d7702ea361a01fc0b1080200bc05980fd00e600fc63b81c11e0e157408a807f193e06bc64781710396325203fc2851952075c0b98c94807f0f3c058802f01a2)) (q (ReplayFast.packedGroup 6 0x2f0613886cc97670e2483f4ba5875a1d125cec2d1229d2d5e0e88b5697330e345744b5585a62d525c0c2dd229d24461e88f9b1221255e729895696ef3e9c1e0910896db0cdc1e84b5b8806140a5abc1cb037d0a4e146829296ab0f9c1718a0e9633203c137881c961313c47ef4ae9899243723aec1110eb92b0e7d081c2957f372c5664ab787d2034a481cb2912062b6255ac13b037d2a3e88d809c94bb0e0c89545cf83f609ec2e78ae494a712bc2718383095128e6395814e946b446c00e4a0f895e394c6cd495d800a07124adc959072e0e54167916292b30e14729916305be0e6a1f6c3ef09460fb44abd163072d248e0df83b703850ba68af82e90595246e07a8f44922f0ca4562422983f609ec11449118792339a481c2cd22c51dc67a18b090ee1239e1c5907e905703dc0d045239d6e09b67ea8b14849f153c40a40ef8a4603bc4c883bd133507e61398e591e5e3aac1e0824f01b23ae2077c52311ce240c0fc891104e638241e0826d0c3e085412780d91d723adc0fc80ef041220aa488c4b710623d2c0498b291325240e473889d0fee3d3c7e8889491cf21bc40484b703e23d2c7e888ec8a4726144758987112620a4139852311cb03bc7a742a58a120a92470c463100d09b62678f59096e2272090c12110fa048462f88d8824304841368d59113923760e18133076d223e7278ee0868f357c1a3488d889a2e9a1d7cc03075d22160a88fb3152921ee088828a90f304fc5d5487186520f42409c5832039204622e8f8c900f147c877847a9007112c20747f3952a410481747b383e2024c7a5479d83f609ec117475582de294a3a7c1651d311c9604b8f4a8d4333845e7817119b518ce08b80d48c63419467b462b97c605bc5f04611818a02fc65c40a981521842309c461205d0eae1e483aa8c2331cc5ef80b91791135625a846110a101d60f880748043135401045e188c211e22efc175182d12961c18e5689370a1471d4439894a126c21c81d91d41176622c82dd1cbd165622182d909b213bc3504465a09640b423d436d88ca0db423c4577895a13948028f5a8ad312bc85183931d590fae1f5812d081d159e0e881bc8abb451c8a440e797d2306c07980e718f10f5e0eb806885cf118c4f240af85d60b9c22c8dda801b0c1428d400987ae02ba003c00d0012001a2a6d16b1e69151613282588a83394c1cc451b85521402281d03b209d140602183671e290e468b18398871f138c2548391071e0072200c2d902b90fe61ab854287af0d9c8b543c58a2e01a20c8c4cf0c3e057c428819108a50f0e25a8b6c876f00cc0ae4183824e060a1d7c3dd029a0fe21bfc26304b10da672a8e5b1ef50d8668c8a0f202d0d4e2608446869b05248344335990a044a160c2812026180a142ca35147108f6574817a845b18cc78541c1876e08b41cb4107827e3d0a017cfef09462c2a002c353000a00bc5018107000a0d4c13284f509d613c40e089d4843b04446c4421987ba3e920e0c5f503822e6c2608381059645ec854851a83830e0458a82cb22f616f428d41af84da200c6a741ad89ee15ca083c02f000a0d4c501800506a6099c4a484f1156a00141a98265109606bc04b890313123d14024858d035a15bc4fe814d020d06e66c5820e835f0014278826506a6212c3a78b9b0bea10f448188b713fa09b407441ad89e217f2083c1e702f503a60f38fc6807f0e041ca8e69224100be074803f03e600bc1a98106830b0e0458a912122c60ac41ca41219ab223c2074c353000a212a038c07111c1020e04b870c807f0d4c1328005120500be049800506a62c544ea400586a600bc0748121007e09b40028093162a020c0d68184821713c41e983d90782042a0c2c08301262c540d781850c3e3d520d7c84904da06b60dc8215049e07e425b8d5301ce159c0fb8c871cc62e72041c093162a2772002c121005e00fc13681f904ca001404180e906a606b442982090b0e3adc72c85931e5e16bc1278a49143212ec641887b15862c643b88369017a39ba0d6c121005e00fc1a984f1035a06ba0dcc4f10b5e18d414486311b4d06be25b826d1516133c087861d07ae39641e08da710a906b60fc8075841216443148f54807f04841a9826509e203a4017803f035a01d44868381059641441e082711c1106b649188111ede153c087858707ae3964846403f84ca0d4c049803e824300bc041826506a603a443988c102420f043fe81ad1d4a22fa090c4f107ae043c09081ad81262c54454412199061ff2074c08306a603a446080e9005e0d4c090885504da06142d78f4c830b07e475b820901262c544ef4121922203a635e84c10996020c017800506a6099413384f101d20f041e983d7219622141d4810f01660c741d2838b060210f40908271051216bc2d882150b2a23dc25d827103f23cc410c81c10a9a17641d7412191ee42e42d78eb70ff63d0c0a688ac81d30994041826705023c0435e84c1099600bc00284f509d613c40c28381162a0b2c1d38093045a0b0c18d90a9171610a47418415087a022c10282392222048409d80b3019e0ebc1ec85dd226e14640de81df1ace059c074826f0f3a1fcc43c81a587be2e02074cd791aae03a46484185805e427c1328083005e0d4c0c288f70ffa3d1475b85af01c50616438837f0ff9042e0878c8681872f4c05f8cba8153) (ReplayFast.packedGroup 6 0x24fa3b2c76b0eca12dc267861d1cb2187c75b8b150126153c819883a8ed724c458a8093096e381c40b474da0662402393c4cb08950d860be83608403099410091628e4b412c4a047098bb625647f7470191c2251a100c20103160af4746414388b2374c20940c1870642aa016c0c1005a050c38483ad113622c41658c1b19820b0c4678d271191050e01681430e021d220a1c02d0286250c0888a8b04e227e20a1c0c1075a00b425b8143099e18a42db872518d2268a392c2cb058612dc26786290b6e306c660876b1a4e31a45184143805a24b460d82cb12ca330416181428e0300b41d0c4b707020e5c3d988228287349c4b0402d805a0e84381802d0742050c7f48700828700b41d0870707022c541ca81430dc90e8601680c1075a1c9c44088ab112622a41e48389116a0e8439288ae8e4f03041d6802d0e4e3fa466088908e4f03041d6802d05960b0c3938899223a2272393c2cb0586088c60d88d116e62292392cf590c3e057c2368fa71cba0ca41e88f96870f2dcc79384b31009093e5948ad90287024c1618f26805b12dc1278387005a050a1c3c24f0e4a050e1278143096e1e9c267861f1d6e3fdc40c424f849e0e1c1c08fe90e7633041ca90590e790e1e12784b7099e187c2f68eb707022c541ca80930586153c3c7424f896e03041d68387049e133c30f861d1d6e396458a80930a9e3304393424f870e03041d684b7162a330404984cf0c3e3adc1274387896e09b4267861d1cb2187c75b85ed01820eb41658b150586024c67a854f105e219460d8f7b08da2182136c4b7099e187c75b85ed05962c54161809319ea153c40f414384da0e1c39084b7005b133c30e8e590e99003e25b84cf0c3e3adc2a78bf1005a18742c981f11fca057c1ef862f16e6050c30c8095001d0e1e25b84cf0c3e17b43c686eb05963fa43cb426d84da0e1c392c4b7099e18a42db87250222329c4244725896e1c921c3c4b70e4a2062136c26d01820eb41c382cb19823fa45f14387896e133c30f8eb70bda0b2c58a82c3012633d42a7882f070e20e2136c4b704da1c9441f426d818212dc267861f1d6e09b42e2472583e21c923a6cbc10e991e5e161878f99ea1bca3c6c4b70a47148c2674727a06620c2136c3ad198209b441645c5896e133c30f8eb70bda0e0458a839501260b0c2a78cf510ad030606085c50e12222c26986290b6e189c290861f1d6e044443d849910451c2e13688228b8b030441185c5096e133431485b701822f440f3908b13f11bf610e89ea8b8b030425b84cd0c3e3adc2e288230a9e3ea44a18093027e392449c45c5896e133430f8eb712c2208c10ec14d1f51030610e80c10dfa079c844870a8933025c436820e8183209410e84cb04821e3c24c85c501821e4c06087270f19030626986290b6e18942b780c08e4f132c39340c183c22a540a2817b01823f8a3c7c4990fea1e3c0a284d31fc61894049856f11022c7c43e804920f1126624c84d30c3e189431485ed1d6e15bc2db911717561e5c40081e1152a083c060817a89331fd424c8886904b209464384d290db05d40664825843a1fd404b8499110e116c7f18bb7110204fc436826510fe211444445c5900a079c844449987be05346bf4369952a03d42a7421d8b8a087424c8369096e133431485b70c3e3adc0f3828b01ea153c37d482181ea362224cc72109321ba22e2cc8b104212dc266861f1d6e17144124821843a12dc26686250bce187c75b84cb104212dc266861f1d6e2fd440c48218482412c4108c8917ea257a410cbf510412f4e1f38cd28ba70b4c2e948258ef2407c412495f902a012461945238a46187a393ccc117a6112c716421d99021c9c3a284b7099a18a42db821d127d1c9e64084b7099a187472c8727191612dc26686250bce31ec825895e990312dc266861f0bda2eac6408c85029a1bb2642cc85191712dc2668c878c5216dc10e4c85990212dc266861f0bda2eac0a68818990312dc82384cc98f7132c1208c1b212131e60e281c9038d17167fb85c4986f05340a487789113222468c846106c218940be851f194a06fa58cc2cb058633d445288b90446416251bc2cb19823fa482c88a08f1b1e6c3c68ed08ed71dac6348a368e3f2c6442f46d9927e1e9c7d588188b8b153c04b86d889e31fec45691290f250afe1b9839509e2171415f83d2893330dc6f18499027e024c724871e98ef03d454a475b8eb625525cec6811e312ade1f38ab6800301cc0004add95ba0fa61f48b9c98eb0e1483e4aad81fe2ab2639c4e51eb531ae2608f32893312dc24c42c5858a0f841fa4c698222329a52ec33714b90e4e7ac88e10c490ade25482b70726439a5d9c2ff08751da62718bb28ecb227c4d68931212e26c2393c7650e4e40cc3b44c6584e61b321b4c46306d1317e27784f1037d311e7548a5298832b643408be1059a0cda61ec5091ea130e61c483c9074130c6284811718e92fce81281d917e52fae2848bea870f0b5422e8ec30d8a1a041c2838722fa403a434c39710d2458a5ddcccf18f62eec6a64c1f914630dc41b4c1b898a0bf46b64bf787160e9a5f9c4c519392fae1e490ca95872b0c0df4be9847e0cba5f1d05912dd245e80484550782245a5f0ca5d16512f7e22e82f897a70f9c262838122be0b2c169857697a33a246f14b8187ce2e025e4c4b309fd))))) (q (q (q (ReplayFast.packedGroup 6 0x89209cc4cb13f209ec14d8063094a0b2c09c8496894b3e8c252828d872e446c7c4427b8536018c14684cb04f6158e89085631f362f8213dc23109ca07ec7d1827b094a2eb2031c9a70536018c14689110df90a36118863280c70a3414d880307ce018c0e4813d059629d45aa428d80c6077c4d69089136106361188ae682730b8c16984c707ce372c5298fed1be204e2031c80307ce018c22d8267038e15e4239406380c6132c3fa81e30f7d018e0c680630595053e5658b2c80c70a6c401828d0a1206342e78063114613ac0a748a385360f9c09cc139027a2d52146c29b1006173c0c6828d02720b2c14d83e7027a13a45aa428d87ce104416982e315160a3414c88a29517142425684f913820cec6f848a38a120a8c2758abe831b269c401829b0b9e2a2c27b8139054a027c03088a2827b07f409e413983a607440c6813921252a2e14d880307ce173c2088e9b22ce26924fcc45b13f1200e14d803f12c9158e1c084c92085125e58a83810b7a2ba213dc26304f641cc2b18497100527e64fc8f86854b08c415248a39b52455c67b8bdb02ea337a15ac2b51d791eee231885e85370a6c44f829b001e228c25b81f1099e187c75b8a8b0a12269480084e3183a1eea593c50909964324231861b822e08fc30d4a8b8536269a451c83305370a6c4518a8b053612dc267861f1d6e153c0498b2913652c660ef847c959f402c2c64a8b906e0a6e660800f053610161bb8c3c8613116c0e3429b9982132c11f800f0a120a6c133832f18250a6e265823f001e14242568061080a0ddc1ec81cd0536072c18484f91632325a202c00f099608fc2568b27159e2a2c56c8b29080a318c5654b279b72380c0ba8c34963310141654acf906a2fac0074acb8b7a2972545c78d114128de2628c72946305145f849f98af2438a4f8c43f17e5270628488e292cb26ac4d88247135925862108dd68427084c61d495f83ce257a287c1330a1d257e0f187b092b3024c2a049399eaa3ef48254541964e1502480cd1d017e3022473c1e310a123461ee8c52919f3bfc8839084919b31f466481129193316c1d248bd9db2403a458c33519b122be1ed8ace8bc317847648ec4914f0f7420d489d88f217161b585c4913741b44a44899908602dc5dc488b86f60d523b6c76d08ce1dca444c5830335221e443846313e1221e79c89f88937118c4fd4445888a126a1d1c3c907451d7628284dc8e531d7439447f59382270c84489c485770aec1d3430989c613a4034911f061110e617f843886731fd419c488181fe291a43fce95074d039e0738bb490db131474983a6905f0c545da482b9eae239c00e482583a64492402cbcb02de2f32175c01905d5039e07381711775084e5f68213183120066088307181d1fd63fa8c15062a37723fac3170622303a3d9cd95189202ec6a447af8396075c15145df8bbe361460381731b69177e6e785df1b411e5e01c82ea8c631e5c0b986308f2f33ac05b8d228673305c6ef83131bd10a861508c1686130d5419c42a19bbe0c246f0411580e604520a7c14f05411e3e69e80f717851dae5388a65060a29a23b2c463187d1d3622c82f88e1715ac0bd47018992288a37ec741075a25f2346cacb157d150672482dd08b2433480780330a82176c02d45c58bda057c67a9037211d13c654a81e1028a20aa15fc2d5057d0e1e1c180c105660efa05ac1fb226a372a016cb410169003e1c3800f005a22c47f488a68743433c8b78f44870f003c01688c91fd623544118f590c3e17b445888bd16522b6404982c3165e3d2a1b4c3db1ee100b6007802d110222d4136c463040100b6007826d146e00b2136c02d001e09b44668f590c3e17b458c88ac84db003c136836909e21174002839311690da6007889f04db2c54165809305860e1a100c1e71ffd00b6100802d001e22ac16e8ad9116d093e7248b0b0132026c5654201801e080445691270ffd080646187ff049e22da016c8a3001f0a24016800f096e208c26781f11e96187c31480931d6e16dc7d4813f040239241368c770f9909b6007882303e212dc267861f1d6e00b480087ae805b080400784b7005a208c0f882890e120da41368f4a86d300b4007820105121c244a14289801e208c25b84cf0c3e3adc1d086fc84db12dc26786290b6e03d465389f88403003c4d684b7099e187c75b800f0e1503ae72482dd0bb6055c2a0400f84da03ac00787651fd212dc26786290b6e187472c861f1d6e40cc3e883691091003e3b2826d0b8a1a3425b84cf0c3a3964819800f109103ae3b280eb1fd209b425b84cf0c5216dc30e8e590c3e3adc81988491042153a075c2010eca09b42e284b7099e18a42db861d1cb2187c10a868d0e9a3b3407582888d1b12dc267861f1d6e0e0411183970596024c16190590a9e2dcc42642018eca117400284b704da133c312802d0b8a0804007884111c22122007c4b7099e18a42db861f1d6e153c07a800f194e27ba100c38104460e5c16582cf20b20802144c289194e352a2e2c5c5107e003c4f0426d8eca1c04346826c8e4b088c36cd059059509b625b826d099e187c75b86d88e031d94380868d9fd212dc26786250bce1c9425b84cf0c3a3964312851f0d1a1a2c4a3892708c640ac366836d10a211e413a807d0a751c967b987248e031d9422e8005096e133c312826d0e02) (q (ReplayFast.packedGroup 6 0x6400d82a707ae11d48ae81db084601a453490c305590f5e09080150032006c280872b154e0f5a280c2a714aa13ec020812109ca1544280806912420a040e9829106c6092c8928a4d1e52049c2278ecf1102063c6374501802a006400d832907af430c55282ad94ca0c1c53a42a7824200542718019003607440e581d704961544198806903b23cb41948e9521863b1c27d8aa50ed62994297804306ce0ab40828df7147d048627584e309ce13941538019003629f429c81d102da07640e581d70852092c20a84fb0aa20f5c1988a6900a211dc79681211d8e29c428087af0a5e399c2ad453989ca006452a85f903b60754198824b1d8e14bc124853910dd17e624e849509f62ecc2fc4439887220aa584c4bf1d65050e09f81428a8b07bc2a244dd9612137226dc4bf09b5300e1c084c105960b4c86e4bf3887a1af25f7c1e302ca44b47fb4beb83f61512540c1e315012f9e0a6901d0b0216ec2f49001090a19ba5f1c1e71f912a060a2819b150242ca3d6c1e703c61eb20c3c18721d92f0e2db85910b3e0e825e0d0db102916fe0ab815500390b2611c84c304850aa618285330b7e3c4c1548aa9059210548064bbb986e207c0a287ac976f10f48584b998f96051442040bd817a02fc5fc439d873a3a0a5bacca3076915de1c082d305c615da1d7c3af17dd2dce140806896ab1424550417f8dc605fc38d441d87ba10721cfc39f073a04ca5a0cab71fe92cbe0628d7b164f02fc65b40a981524302061d0a50186031405c8be685d700441754b1988ce1fca574c0e10c052b760ff8e9e88270b7420944a59c92129256dd1310dc52b2e0b584670e8d2a2e0208a8a957f111c53e44db887a136a09ec18b02792a2e0938c6e94bb0e541699162852b099c14a8ac293f3434c00e815715b927c622d815700b2438a4e8c45b02ae0b8c7c34969894625a4729495789c620423bac47b1efa405a3aec4c90ee9174e2e989568d03130c3ae45e193da282c34089c8899b1334312851f0bc1271e56c8139044926c61278062918f0e0c46347998f3200fa46ac2dd0285231e27184af1f9e3fea44ec40d081e00ec281483b85a20b846e54839888e36da3fac1ed089a36da3cdc14d02921dea3ccc3811fc206123c9c14d02921e0219ac113066a065c67647778292053436b477583fe08aa3b2c5bd18e91bf6231909509fd1bde09d86f68c33129c88d45c588c622722bdc4630d9a1d942e286348a47006c79e43a382b6045a13dd13507923de41d141918322003a0c1c57b030506460c8827b0a4612dc463452384f61ddc0c885230f260f7c5b982c3099e187c75b84870c3207c4463427b8dfa1ddc2578523032214243ba845d04ce43a44e08855121a2a1413d47758eea1e4e3bb87f50a4706443bb882311aa3fac2914777a24e1dda3bac1910eea41ac5f84777832221223bad1290f3506467ac86430322099c31286fd08ba2382321d127104507e675b821c83233d6430e8e590c4a147c30f815f0bda12cc0fc824503221dd41ef8bab08c63f0481c86cd20f611e403e810d024a0d6c5c68f670c851dd60c88f590c3e3adc411821d0f3107e67ac861d1cb2187c259819103f20f7c5b982c30eee31943c990f50ee91dde7ac861f0bda3d9c3bb41f98f421f643cc81f90f9906467ac861f0bda3f9c41183df175612cc23181908ff301f473b46fd90721fe425b8633027e2dd416186fd106520e6319813f0b1118ce41d8063137e18cc031883b107226c438089b493632c54049883b00c601d4452483980c620ec41c496580ea230a481cc5718f1233e234841a915f0b2c4578acc914712bc1c18fe1120520ee45191271075228e2b19127096620d44118b7311130b0c56c48038292067a13dc4cf16e60f7c13d47c188ce43923dfc57906411dfe1cb911b072a441c04e43ef80322e6209ec3ef02790e161c29080878f0f1c2ca434789c63a54395433b98b2448214dc347165109ee30f861d058643d208bc117224e1f0208bc29b06761f04031811704f6200c3bf912713691dfe1c18c411596233c0a7427b8f8209ec03187bf224e3d6430e8e590c3e057c13389c7164e2b943bf89b48f7f1f0489387be822f14247ac86250a3e09ec13381171f5a30f41e0836b1c1209ac58c82a29007449c4d447c18f8220ea3facadb1fb51f0613d87c1106e3d6430f815f0bda099c2848833104633d41618b270fea432441a8117029d1fd64118ae502fa31823e0c06310711dfe0be891684f71f04893883b0f821fd43e0877f04f63d6430f85ed18fe0b0c37e477f8f8220cc7f3877e8feb3f9c13d47c180c6272c03187c10f7e3d6430f8eb7107226d40a28eea8f7f018c4d4477d9806363237ecad9106918ce03189a90ac7449c419433b8676449c41b433b80c626fa14dc063139509ee893877c80c70a6c252806304f612b41f3896908e60b4c2b1845b0676372c5e9806912422a9c2bc8eee827312b4271838315b23f845aa4063894a018c13d83e705362b7c7ee813907822c5404988f312661ef441a81e51d4a3d144e8858d028a22222b1c4e30706366a252c27b1982200a1c8c0dd070d0ace1c0839084f70a6c4d389111349018e0318cc100c627c44b2422587020b4c574413997c22ca456c82b314b9018e09c80630536158c55b8fdc827304e4284829b06ee0f640e58295053a) (ReplayFast.packedGroup 6 0x309c5de855d00620dcc02f400986061054004814b17ca30b421291511816152c091851902cd052e17981710a4a052c0b4842522a234d20b4d1511a3d002618180b3082a05a45f280ff00120bf4611416981660c0c20a82f302e214940a58169069e0cc42148f471a3d0d3e1b391510a4e34aa198c2f30a4a052c198416982960c0c18d816906633d1c69641698b8210548b040d7821e056c10884b70476133c6d580d7184218943148bbb012600f4012807305e6147c2db80750a520a1c3c2866b0202239c8ba8e50824b0cac3d6800302b607b46db8e031776090c11d812502b636dc6ae81691732256c31942d18a4a052c7a3412582b636dc092828b0b62188426784b505a104960928c2a85a31f940a28860824b043c0ad8db7007a009403980d11a66024c07f8da302c207446fa8051024a218425a885116c611a418b82d0824b04940a287e5096a3ebc26a8f4b0c4a31bc24285e7119d0cae3d6800306562eec0f68331089a3872198c30309a618a42db828b1d020404312851f0ade187c2bf8e7f08f60d741988b2b069e010485a8668869f01ec73b433180f619343278e7686571eb40ad81ed1b69000e0f6815b12be0a9c3fa88390656257c0f68dab1b6a08ec1088303082a0cc43c487b10cae19543f88def0ad616bc306817b02ee3624143847b08fa01cc080846b22ea0b4479d80028663257c0f68dab0476090c6da821101660c0c20a8af50766177428c8331108e228c42943319ce62f9c2b58e1502ed0cae4af815b054e17843fa43099aba076470f8c4b02ea371a173cc6700c60b9c66089ae85eb001418442e789820b862ca86bd0301073e0e7913c85a300f476e82f28557049485f425b962a2cca126c31b0595023604f809d011a0e52125cf1322c1092654f8a9d09f106a625e827108ce400a0d1c1e30292223a0c1c1e3029241720c0c18105ce27a20c0c181030627840c889e713aa138c4d389e5034624f440887c916ea40f20d1c9e9030222ac7bd81a30f9200144d389e9030222ac7bd81a30f9211740c189e113ca201c31c41a38c7616dc4f48181068222aa0c1c1a3134e1164256818313ce141c69088f913aa138c41f88110f9227a40c088ab13ca09342cd85bb1fed060e4f482e7134e11644f48181115606a44ea89e5049220fc5f88f59027e187c208815f09460f9c0c189e2849327544d389e9030222ac124827311f209ac25d82d105c22de447387c88493060445589e9097606a436689e48353060445586370c423d520d1c1810346003c4f341a3927a0604455883f13d209c44d3845917c6358c09f90ed13c5060e5bb8abc830306044f381a90302279c0d1818313c1068e0c089e7134e275425683e713d2068c0f187c91e3a02d468641a993d2278c12389e4834740e44f24183a24e20fa0c0c1811932060c4f4893d034627820d3c15b03da36da0c0c18313c212ac0c089d509c6269c0d384d7046613e449e845d13ca1f24843846313d1069e0d38eb10f92078c0c189e1029207b40ad8daa834f060c4f089d509c6269c408893d13d2068e4f28463148a41c20c1c9d509c606044d3845913d2029449e818307d2068c4f18d6304d627d441f81fb04b6069c06e89f90f91068e22c84c30956138c72083e7107640a20c1c4ab13aa138c0c089a708b213e44f480a5127a130c21e84d713c6358c13589f503f613747724181907e060c0c089e3034e068a079c14503c203ca0d3c14503c2069c079c60d0c2a15fc75b85b70342083c0798a94834f184c4f241a3830224f41338263107e23e40f987c913c640042c685f118ba27920c0c181127a099c131883f13d223e43e481a313c236044f381451761068e47c81f30f9241544f241818302060e00287c88303131c0c7828304d206040c7828304d207ec27a89d507ce34320c0c83f13c2449c4f381e11ce615ac2d790b5050e21ec0b0826b0e8608d477241058e5e025c41440fd98a2073c6ae400d801a29f203cca3900d10036271845b031e00340e88079034610240d481d303aa10bc1aa83291d2a0dac5528f1114ca442c2a88a3f09f60d9c01587eb231101e600684eb0942127424a849f08b614e41688079038e3e64395407989c60bd41a581a700d229c42a884770a2d003624e8f1d09d6138c22d800d038a2cf42d182f50e55003627584e3093a125422d8409001a070c21781cf1d2a13ec53481cb2216092c0e68a5508760cc420b82491239003620484e3031e003403c8f0f1cce01a4532824b124229e40ed81d705560cac7698a550ba2113c0c140799ea6116c204818f069e0d8c2e684e31d2a3c44194910b049615445388aa51df6295427d8359024e076c1988249020a2e32006c0fd08b6063c03c800d09c610241a78e9506520d8c2e68f112216092c1988a7103022a9452a824906b241da2e6c1d909f50d8e7a987d6801b138c204834f1d2a3d4c76f8ac103b63b4c0eb836316922d445708aad168a2c1c20b807b00190d8e2e68ed281fb220452640799ea63c3c034910b04961544526892103b603f403c84fb03ae113c1b18a8b14a918661c282651a82186480a476b939a2894508872513e517e60f18ff7028a2b3a2adc4471c5d14e6256841109d212a2280c899066b0cd445843d780264452156c9cd1ad6274a153c2a722321f9a153c14d229504861978121002a))) (q (q (ReplayFast.packedGroup 6 0xae615c8f990c2d104623a8444844b0b6411242bb87160aea10fc21f20610fe627283e7095a116c8698147087228da1f4c4e70f310f167a190f7027e0f6c02f42f79eb2189428f84671cba3dd417b80e31ff90ece448830511260b7456c8894870f3e0c0c0435d9db60382182c99512e625fc392898a81c704341ad87f880f7208c182807b01c63ac442e40e381c6215c0c1830504ce20dc22e839310bd038e03d8211060a0a0c332866706ba360442e80e3048a2b940be885f08c640e472e8db11eb207a4086861f0c4a09dc0af851f0b4a11541fc847881c701ec182835d1b022174071818286bb060c22d807b060a2164230835d10ba08cc23a8b691f1901ee0c083c510ba1ffc49c8859070e215c1d9843f1eaa187472c83e7096e060c182826713a2017c41b80eb10be01ec23184ff177e16fc135831f011240521d9c7ff078a21741c3885712720ecc42c43c583020c142838183070e215c22d8267106e003417c4387832221743ff8837060a141c255818308ba060469082cb10be0c7c161827309761bf2182c837103a217c18287ff03ce0d8e7db8822860b217c41184630306117440e830510b20d8c81c847b0bae2174306826b0e3e12ac0af84e504ca07ec12c817d0316417c83d885707b610f444e436383ce2072182c30510ba003c20a830510ba406c30e8e590c3e057c42f881d0306427418f826503f62cdc41143058302217c40e83630ffe385c31b85ef060a20b41e387c110ad0c16182838686c70d8c1c3c8571fd220da1b1c85f08ce12e440e818303ce358c7b2847b0e3e183413281fb1046057c59b430587ba119c31a86370c7217b42f7851f1b9a2b441828478804712f423380228307060c1e2881d04c613941b1885d0a0e0e1c3c181e3104611ec30685ed076a060442b874d106d060e1f4836310ba0f1440e878310460c7c0c188570a0e17f21f4c85906c621741e2881d070e208c3c18eb10ffe412c2f7860f20790f161c3878303c6208c1b1885d050607b41e2885907ca184c3f9860f0bde41247d887ff046a38121e2c8230f060e1c843885706c6217421e83b383022e0441b43878f76208a1b1c82310be407c3c1407b906e006c03d883e81c70c7c42f8f590c5216dc1b180e310390d8e1f38837109606044f884e3226a176c507435d90b2217c123882281ef0d740a881e5034203dc07c820e81ef3adc2d780f715290d760a885810b0616ec2d98c77041d08f611e8f4286ab078c0a2823d20010d3e0a68e0c863f0c7c487880f029a203c0c08fd312250cc60a681e702f637bc2b5432b829a0784739870a863f06041c08fef11e90bde2338ffe85e70e0c1df8345070d0b461218ef080cb25dc47487b51502209a02fcb0b00c500c6375805f0df200c43798fe90dd9017e37686fb09821bc428282cb05860b44379805f06d644141ec83c1021e21ac37a8ebf1e660e14179806508fe12ec1fa86e50be63ac42db8d890dd10bce1e4833c80cb208c37686f105a2130437d86f300be0dac88283c110d61bd475f8f330a0a0192168c6ed1fd21baa15fc4af087a2c241f384d91d3a139c28382e305a6366c11c406588c6019478f83c517be002213ec9691fdd017e16582c318e2208a018c4cb104600c41ef86fb00be3c24133813f0726117408b40318df61be4374882307be064402f8f590c3e18740af8e5908c600c202fc6f90966017c36b4189a1ca1b3c6e6416985b22c7c01b808c829700dc7004147a18e103a093c1fb045d04963e3883d146222a2091c4ad1f29035e1a687e9028a2192004c7770011034627c849304b102061c28a3480f7256c3b24073812e1fea036c263031209f412e406780b6403a032c6f10dda0afc36c86ee80bf38fc4114031979200c4229826b0dce05f45f5404b862a0c5c6e8403184de3972013c46103ce1192011c1e104e2400a001c315062e36b47358db2800307b40ad80270062078c6d5824303da056c0138031000600040f18dab047608443fa83031b6e20e47dd80b300460ff46d68ec11ba217cc18d835d0ae236bc5ff82f700ee05dc2e485cb0a3214b42194023a252078c01183e307ee17cc2b8858502ee049c80e4023816636ac11d82111b6e012c23f83f70be617b42b8860d08f611f4011817a809739941ef88228063000c00080270b12056c0018001004e3eec3bc878703ce1fd43c58aa31ffe0bf40b0845f1bae3dda013cbbb03ce000c000802717760d347ac86290a2a043c1b5855d07aa0f243c9402796c612cc1a64023882a0d7403b8527008e36bc29284290ac2059c6cc40018006056c0f687ad06560494223844d082a000401880b300be08ec10880271aea2b2466d8d1717fe0204011830320c63a14295804b00ca019c5c3854d063a36ba013c00300021eb45dd828b0b5e16c43108f59099e12040138b9916522832013ceb7004d017e3d6815b03da36ac5dd828b0b5e16c475b86211eb2133c240805f004f024c013405f82b618cc36289ee8063056c1218dab1776002414585af0b623adc3108f59099e120461080c5004f0824432400186561eb40ad81ed0002090c6d58009018e3082004c6e1028a1bca000c125089a0c0c223832b0f5a000c0ad81ed01ae00245ff80011a2e0c0c16882f28003009c6d6831f063636cc6d780011a2d00260a3810f01a2002403d806d00e6) (ReplayFast.packedGroup 6 0x5ac565874f0da21f044358275028217dc2f7815f0c1e11e423d835b03be07a456b90f120be11743308b8c80e72e5c11b8eb100c21c640b5807184e61d3a015c50700061aac5cb82371d620b0c744874700c234bc565818880072e5c11b85071d6212ac26084d90056024c10d800300e20e6c3a3810500c2059452a833907560a82038c4090891018603987028007024c28384c109b22e5c255800300c20014038828f036e11240528473093a0a7a052c25b00d20292038cb97046e130404982b50e8e3ac410d80b70e06059428384c109b2086c52a8061000a01c2030cb97046e000c10d80931d62018458a874722ae02dc0694061972e08dc02a809303be0a740308e97162a1d1c0498b1522ae02a45a0800911a234ba001c09309822e5c11b8eb100060a7405c82b501521d1c8ab80d380622fbc38140b980062e5c28384c109b2112422d895d02fa077c0498237056a1d1c56b8acb0ee9000e28384c109b2000c17a84488007086c04984c1172e08dc758800302fa0ad405b915700620514409858d1fee1c0a001c09309822e5c11b82b522ae36a44218105017200c419e8145028e034c25383a71772078c00140d3898212ac27282631d1a0aec06984a90712395a19ec1451b5207cc0f18355191a000c6d242b587020e6c73483a68437024c5cb82371d62074409a816d03ae3b540e5801306fe039c2198b1502d61d1c8ab850115ae00c40a383e508da34da015c4c1172e08dc758802b03a205b476a81cb0026006c1eb8301074e2c541c480e70866085e19a87c681cf016c02e80050b4500ae28384c109b2085c01580e704360cf401982b504ce016a15acb97046e130415a8a430149086e7588b97046e130415a8309053a0e9c1c480a90839039e5cb823709820ad41c5821b053a0e9c1c48e5701cd086e5cb829d046e130415a850709b2112420483a70712395c10d438b972e08dc26082b51486141c26c8309067a030c1d48b970a0e130426c8237056a0e2c20483a70856086a1c5c507098233ea061cb97046e12ac061433d880e112210dc0a908d2023a061c2991ce100ae5cb8237005616f4180407198261122015ca430436085c0208507172e12ac1c580a905220a740618309067a05cc5e28109005600cc580402b8cda2f5c5ea8113005601c4767830080e3290c0c7807108d721dc5ec43ab860221dc767438b972e08dc10d839b0cda1304180801907160eac1df8740875703841d5818088d3233441789a0883b1d4c0b287048437141c2608b8b09b1085e2608b97046e12ac10b8a55083a39ac158821b08d6443a10dcb97046e2f346758ce9062e086a20ecb97046e130415a8bcd19d63394187821b964e023a10bc4c1172e08dc10b82a1011e086c15acd6d013d085e10b808f060216f410dcbcd164e33aa10bc3010b7a338c5e6831519d502de15a85de800f05940f884bd07ba053433785eb0be6164c2d585710b22085c10d841b083a05dc0bc8f85021211a40f480b7000d128600b80110a1a31ca235c0d32145117e165831b1ad9028676d80a088a7426c81e42a18542200418a830f1bb1048609090bc80cf1c241c2854105ba116404d8ad900cd0ff67a2831e87f31d9445e433d867a35c4614433d8c2218c215ac309165e0ad405c862a86131a84402817502e6335a164ccc3178e05cc66242b5965e35c2156c1e3207d08ce5d58822843b1dac4e48dcd0bd6396415641b1881a12b485784c9056a00720a3c079063d0236282844309b20b24270407980621c3c389871115b22ca416182dd01261c5c7088078805f0b742a0802f006e023203cc07901c9041e2a8800d03d90396387871101ca3fa438b40e58e36449c018408d811a0e6a03cc10709561414874845d1e0200147c188e307e6053452885231db60cf4034807901ca06c4523852f0aa2076c0818510820f1ddc0a382c3020d051e1fe85f30b22083c74486dc820f0b2c36e40fda24e0c12047c73301fa1bfc0a3808f0db640f43068eb71fee00c207ec147011e1b6c81e86150b6e18342bf846b1d621c742788030811f11ac047850704ce03f40a381070466360423a8b691825041e083814788c61cda083c107043a1cda083c6ff011e03f4018846b0c6a18dc75b85ef20961cc40a38417020e1c3210ec6ff011e03f422d846b08ca3fcc3864147887a0fe207ec03108d60c147b385f30b223ac410e86fe811f1c74047830509421cda047c08f0e3a079c235843d0e62118423d860d0c2a3adc2db80311b1203f4132891b0e1903f6047846b087a1cc438e81e708c211ec306815f197a0ca42eb826b00d2116c7c1843f0301023e38e81e7011e1cc41f2846108f6183475b815f08a605f401885d704d603f409f8f43040e151438640fd81fa072c184408f8e3a023c22f84a30e3a1cdc018846b082e04fc0f3877107f21c32047c46b097e079c255873708c6135421b8f6105e22e54250830508b6434c20b8e41028e04fc01882b1003a41843b8808f0dfe1c340eb8d428943118c25044d58e6e118c1f384a3860a1286838814d006112562718ad51dcd11ae39a86410c7e1cdc071cf5908c640e43128e5d1b62147c071847888cb09cc810444f8e72025c41942bf897e0afa222cf45006110fe1e38c02887704fc0498e4900c510e6017806288673b5403f442f895e342220bc3e7176d)) (q (ReplayFast.packedGroup 6 0xc040058347217a074c0df400b870212bc005802c811700e4015407f80fe00342718381162a0e547f6806921b20d1c043cc571ddd01fe16580110702048c1124073802213241c084af00da2e6c11a822b09ce04dc0c2406d962a01061c0911b059600ae005809c80430fc428780130ded004600882ca80331124304401189920e048af81fd03fe3af400e400b871a07fc26480210056106448f831b00161af4008809f05aa330462b8edb022e09fc11781d900fe0a9c6e38dc512021db2008c02b0992106418d800b0d7a00840ff84c905a23282005c02b0022005c010800b0802027a005c019021e00ac264841906360bc41c6891f074a0f04010809f05aa0b64020875b0ec214fc0058728808318cc00189c2803300ac1c6891f0042027c25782d900da0064020850d215d01061978041149901b625784c9071a247c08f8a4d15b900ae015838d03fe0044264841907de44cc036834700e501b601583ef0992004400b88c9083244cc0438021013e07fc03681d31db618b420582dd138e2f4c00282951dda0f2c273913707b1021e1c681ff0032132485e807382464442036c0210056132420c83ef002244cc04f838d00da3b6c15f82428057008400c8017099200ac3cb841900e613a42758347217a3e640e989231be101ce25784c90832125c1c681ff084e10b4043822e80171ecc05e800a80db0e340ff875d065e10b2015c4ad004200440ff80190992027c16e8419156e3e6c15b802b21620d1c6f840218032005c8b180731d360bac0108011002e01b4006862c80e70e340ff8011002e13241d2841906320c6c039808b0eba3b6c2a380cf0816100c0d88d0d1cea0f2a045c1ff0116075c813408b80e6132420c808b095a100c8578495065d022e00b801102ba01ce26484190636313400b80110032458c039823105ce14d404581d10396039c2b3800081170b9c0ff80170b42000400281cd08ba074c4914087839a3572010c4c908320e340ff801900220bac1f79133015e00845d6407383fe42ea036c4ad10762d6a030c4c516bd017615480aa80b704b41db404588560a32020c2912179002e5f680c71a25001e3be8faa8007000c003800b00f62c5425f8a23107900ce2148f6880172e5c11b84bf16be141c26c843d088212ac04f8d6d0c0e10848af802a800f000c0038507097e136421e8441172e08dc5af84ab12c2002c1c083a7162a181c879802b8702027404590a300430ae41a388252179002e28384bf09b210f40c08a2313ad001e7588b97046e000c25f850709b210f425580070016027c010806103e20d548ab802b089e255c054874080572e5c28384bf09b210f47588237000e12ac005806103e20d548ab844f172e12fc5af8291217a2042010c00300422e5c11b84ab097e141c26c843d000e002c04f8a43029a2f2c408815a8043001c5cb8237095612fc28384d9088210f4005809f16be05345e58fc517aa056c5218bdb12da0c44235400b829a2c540498d6d0c0e3724214856b17f605ec1c08b151ada181c88d84211e6e444a003c00b172e08dc25f850709b21104255800700422c545cb8237011e3ac4082802b11260534105858d0bca19bc1f083e30906163c1a78045007a1a6c16380a7010e03644be90d1030100ae2428fa48043027c6b683810842428c54740078016141c25f84d90956001c1c08b1510da024c0f78ae3069d001e5cb82371d62012438190570e91000e0018507098217d422f8006801301042dc400780423ac45cb802b046e027c0038507000617d435584c10606132c14180a90062051c7a2858d0ade00240c780050066044c219805b063a01743b1870702ca2b1c5e6405d82260534563817b03be01cc0ed82a280b7044c05480a5158e2ed2019cb97046e027c5218507095606ec0028a431d6201740db8f8c801302a4181815b00122f2c66f8ccd196a03fc1d8855f0229008600180071d622e5c28386ab046e027c14e84c10956290c010815b061207440b6813700260e2402d402180563ac45cb80030a0e1aac0038237013e0a7403680df00660a64181805d1daa0b2405c81130186034c6758cb7179a02fc01040d382ca227a061ca43102101ce0398bce81733ac45cb8507046e027c14e829900ba290c25581ba80e72f7423b8bd880bb0c240e8816d0866168c009805c8067141c35584c100660e9c1c48073172e056c14e8237013e3ac418481d102da004c02dc05b042d01ce01984c1074e0e247588b9707520a6414e8237013e01cc18481d10866399c2d187be80e713041d48bf70a0e1aac039913b064202de1e7837880e713041d3849f08ba030a019ceb1172e08dc28385f50d56027c14e829106360c740398ed502b602e40ae8033016d02e6097847503b902de0d989aa80e7290c255830903a205b48ad80130236039c7958433066a1f0a036c0171db605b4184402b800e000c28386ab098212ac015807305f6128403680e1017245ca039c4c1014a01b2015cb97005608dc04f85070d56056c05b8b970a0e1aac0ad802b046e027c069807306fd034e5cb85070d56056c11b809f0056098c101807304ba2aec07080b98792060205bc28f0611029642d83a880e70724184402b83a204d40eb837e800f141c00186ab06062e5c11b8eb1012600ac1cd874700c234bc0b280070346455c0028073048a) (ReplayFast.packedGroup 6 0x18a475b85b70ce62084104404d804601342678023096619cc01184b3096e19e40548023096a194425980b709ca07ec02c86cb17a61ac205cc00b030102de01184b30d0d02a605b8023012612cc58a86b080b31b540a68058809b02a405c861f009a030c01181910d8e013430f80c3015e2ff435f40c384ce008c0c8815f00a6014422a86cb0186142436140c3815e304a026c61f009a057c028805308aa3adc32c86731fee19e2026c0230322187c75b857f009a014433b86c70ca6208c2a7819f012604fc0318e490d5902e6054861f0172057c3178643004502fe04f84af222502e630f80bf018602e430f80c3104502e630f80bf095a031c13180b91de61afc4e086b48173187c2bf80b8818f085452486828187057c10a8eb70046014c02883c3017a115c32884850ce6292480086870cb213940fd8ae503162eb44b486b0817f1b1c36580bd8046014c0288f051eb102a602980510152187c0af80bc8153008c7ac869480b32eac177862e8047008c054805300a201642be85e3017b1a5422a869280b302a401180590c9202e6026805103c60672011c0590046191402c80230c96008c02c804f009a02e431e8111012e03ec2ab85b51b1102e606185050046016482d86470cb2079c011805901862f8c0d4814d0ca217f43274023818602f405c813f028a196c0a486630cd643b432880230ce502e605c81e1009a01440cc85830b6602f432d83410ce502f602c80c3009a01440f28a610b0616cc1458111017a02e403c40bd80b2030c0a2807881730794026805114c2160c2d9828b0b0216ec07a820e80f3060c82d803080b3016435c80590d66030c28280790c0a167c02c80c3095602a402780510d1e094433e90e90d3901e602c86b500a6014422a405980b2030c361850500f2016434380c3095643a4353407980b201e45948093017901e6358805980b202fc029805108aa18142cf8079015202e203cc05300a211542f886390c0a167c2ac80c3009e01341289033063e19d482d865d00f2044406340bf818628a435f405980b202fc351805300a21154231815f01a7183483340c7812e03ea05fc05901521a2202cc38900b2099410180dd0c05016606380c3095643a4057826508ba3e0c054805300a206041c28059003a2de41dc825703b63bf46fe80d3017e1942063c0af04ca030c22e8f831f3e0eec19980c7096212e4328818101a701648098c46818f0eec06180af04ca11747c186bf0666030c057826508ba3e0c02980511e4a09ac5bc8059018602bc132845d070d016602c845d173a0b7c44540c38d6e1b0435787250d490306026805114c21a4a05fc46708c21b5205ec0b70ce502e633d8a490cbd02be76f8ac08153000c35780bf0cae1b4c05780b90d9212b405e804f00a601340288c630ce21a14129859d0b0617c4054819f06d2115a05fc0b90d9212b405e80af04ce270435b40b9817a1b4c057862f0c0a167c05f865701721a1435784e5085d02fe31786050b0a02fa05ec6d3015e142427484f70ce21abc3528bdf0e9a195c05e86c8817f01340288802817b0134028862f16223be205cca490ce102de5818a48815f000c36040a9809a014477c86c905ba1a92053c4cb00010296894807a81130ff403d4085810a002c7f480170db2003c4dd408581121c9422e82cb002e021401a833f0ae50216005801701121c9458a80a7057a00148af83850582186407782cb069602945ef845d001e235c208808507da09047128c2f062e388a042c4c5162a005c25790a3010a3a3c0e740a780160294044845d000a12bc1a883cd0e2902962728b7281132c5400b800b05963f64044800f07a226ea044c00b001e270a043c2b11fad02160058005070212bc2628cd3040a04c455a402b91ba06fa010c00517be005c6098c6a802f306c010800b0056064416582d9002e0a1423a823f0ab500ae0158b14807f3bd40e3402b8596008416c822305b60b3400b809d011203040158a0a805b0f441e485988057181c31940218596005c0058381000613041d3831b0472137a00bc2cb002e0b341c08fc3000a00ac6f38b150446008431982d9058600141c0891f005a0e9c1d2890306360f0427785f5043900b61118c410c6613044dd402b859a45da010c017059a0b641c08fc3000a008471090188043008416c83811f8612bc31184c10446310400582d9137606444da401d803a404c12f4017844600ac1c0891f162a026400b82cd05b200841c084af06a63ab200bc017005a088c19383a9016e0352016cb1503ae005c0679139039a1e3a00bc02d05b2088c1c08fc31dee3e6c166802100160014257803f002e0e7c8a68ac5058230f44d9403f870221a2016c223005707342bc81d30379008600584e50446138c1658fed00d20a0400183811d96247c55f400b87020e541c0800b1f9a00440158b148023002c03f80110702448456f8021007e0bfc01684e709c60d1c85e83cb072a3bbc174834b010900b689082ff09920e0425781331db62d341594021a242002c03f801109920e042578223123e0bec2878347217a021c1cb400b80e601b4005863322420b2c1588381005a247c58a84af0992004403f83190636001453e833b159a033c01084ef07b2270a016c00b00da01fc576818480170e04111845d05960e5c16f8005002213241c083a70562)))) (q (q (ReplayFast.packedGroup 6 0x4ce25c84671eca2dea077c46701de04cc23c40ef88ce03bc23d813382ce1832077c35b021a050425c846704221a2c03e80ef0b4e09dc0ae858d0266229c2fb81678bda3e7440c413382de04ca0aec4b908ce0f742f285e71ec6295a0a0c139001e251209cc139030104f683a8720827328a449d413597e60602099cf43103104c62068569081d04a623189da823f055409e404b801a2ff200dc1fb16f2006c1c74023899e12d47ac811f00160b2c01187ed10ce44a41128a2c8047047c16582c3162a024c00584cf090211fc7ac812900461fa41fa85f30b22002c104878a804704a40118f590e02012c42a4129823e3d6409c805e8047047c0058f5900463fa44e2412382ae3c74031411f9eb2060408dc70113bd04562d380ee8047288405287e28013008c004411380460bda071c02301c5043e011851a820f008c29d410580462ce207fc0230a8503c60118f1681df008c29e40ed8046144a028c14d07ba3e9452b80f500a1039e4b48a5d072d03961e48fac81c32ac4001823881bb133c30f8eb701ba083c4ac80d881bb133c30f8eb71e8623da06cc4cf0c3e3adc7a188f281ab2f7c4eb40c786ba3e8a061ca071d7e27f205ec1e303ce1ea200cca05041a286400c89931d7e284c1068a190032264c4ef83c7141a215402f90451181017e1068a1900be000c4a9405f90aa083450c80191326017c50980bd141a0f744ef866f03ce3e942f985ed012616dc30686c5051611f44e280c1821e2daa05ec20d1432130c00c899308860b8202fc0191326083450c8ebf1409012e8948a0c8033006450c804b141a449c42a404b8032286405e84d30c3e3adc025805f027e3ea442a405f8096006450c80bd09a6187c75b806310aa2fd44ef824f0eb1012e00c8a191182012c02f806313be1294127804080bf21540258a131182006450c80bd09a6187c75b813f1e86243402f8ae506c2285a02fc019143202f426986250ade04fc02f8759009205ec0f3895280bf006450c80bd09a6187c75b8855027e3d0c486804b142623040c6895303ce006450c80bd09a618942b7817702c2230430f8eb71e8624340fd84b50a39012e460804b10aa1d6402484c70032286405e84d30c4a15bc30f8eb700be04fc0bd8f4302f224340b081e70f3a254a02fc3e70032286402f89de80972304263841500322864060804b018503064a9885503ce006450c80bd09a618a42db86250ade187c75b8d891e9a0404060813f018726c44ef40c182ee3d0c09482790aca059a025c13f0032286405e84d30c3e3adc11888551e8608a448640198032012c21e86bd03020064025843d170226f2025c04b0eb20124506800301b1012e00c84ab0006254c0f380c11182281428285fd141a2154025814d151a243487489bc80330c0c06180d500921d6406388c1046a0062063c0c3018d03560618a0d14260c0c22480d5141a326406cc9530662215206ac8c110aa05940fc814d1d45030e06184591379030e001895303ce030c3ac8049095602f4502850501aa0dac4de810709f230a40f681b5035903563ac895303ce044429b40c39426281482d80031182030c4a940bd817a083450c40bd817a03044608a83018f28344ef885503e22c54165809305860d3a061c027142d030682d8a04817b1d6402483ad13be286450280030a0a130435e82cb12a602f450685fd07fe284c2bb81e7121a06bc11288c0817b3c044a982390016215419587dc809721540f8828307e61f740a881ed02b6078c1aa804b1b6902de7c88336815f02bc0ca8197164902be578819315e5016645f8bef0fb5014e49f894710d62502028cf410be5013e3af804d8e7e0144026872d0a1200c4027805301ca13941318b550ece02bc8748bdf013e0162057c76f00a60394272804d0e5a098c5aa8767009e00c43718adb0153083c2c685e50769014e028876f0062091402986e302fe1d2c3b980a90b1a161c2c185f11e5e31b4129876b01e2211477c87668153013c2224053809e0144026872d0062099c22e8053013e1d5c27189c117fa1d9c02cc14d152d014e22e804d0e5a099c2848d3f0ead014602980590e7e11748978051095e02dc0724051806207cc026872d0a12014c133873f1cc20164049876f00a21d9c09f912f07f60e6202cc73f00b20394272804d0e5a014c133850917be1d2a02cc031027e1dbc028876707be28ea029c15b00a304fc026872d00a601442c685870b063cbc05484ad009a1cb4284805904ce116c0574059806209143b786e302fe094c076819e80a304fc0188051009a016439640b7809a318c3964053827e00c47af804d0e5a014c133845b095a01343968509015f238c3ab4053809a1cb402980a981ca0166272826316aa1cfa029c6e30b021dbc09f81e3033501467a18146809f024c58a912e809b1d5c3b9874b0e7e01340728031009e1d9c07b86e304ca138c1418bdf0e4a142a027c74b1fd21cfa026c26f00621cfc2388d630b1604fc3b58767108a1d2a011c0530046013431786010c4217a47ac8cf505860b2c358404d8daa014c011804d0506003c7ac861f0d5a17b40278051042a094434181fb015e22ba029c023009a0a0c00780530daa3d6430f857f0182194c00586ac80a7008c02986010c423d6436586a71fd21ac2029c023009a014c02880bd08ae11fc24284cf0c3e) (q (ReplayFast.packedGroup 6 0x5d45a340ad949e2bdc1878afa810702ec04184ad09564502047c49b13ed020e53d8ba705fa00e627a84ed09e60194041808f007202b412440bb807e00cc8a18a7b16b202de0ba8afc807f00fc05b8033095a13d427684f301760c7453d8b5901a609242a481731641034e05b80bb063a375205dc0b701760c92068c92302b502ee25584ad088e024405b40b994e612b476d84af015a2e3c52040b7a27e019453d8083174d023e25684af063229b201fc03b006612b427a84af09e6056c291854705da0d2c01f4083862a2e0a019c033011e020c03c848b092608ac1479092806701e42488033011e058404181df095a12ac2578b67053a08c45758ab9016e013c01880230c4a15bc0bb814d0e8902de05d8a7a811f12b405b815b00f212ac257808f054e06445cc40b783d6020a048c491123d023e25684ab09222bf448f844c810707340418079095608ec5b084ad091e13d424684ed09e6003c46b80d103a207547bb40838926073443a4079895a12ac22384af08ea221c5d7406581fa000c032807901fa034c05c80910a0a02dc2fe830508e24644496406580ca02e403c809101fa236405b80f520b6023c0418111037103d605c8079016e23640698be310dd019607a80b900f2024407e80b700ca3ea4107887d012e416c047406581ea02e407e80790122141403284ab0b1a1794549813912521e9456c85fd0586363418240f5817201e407e809101ea416c0478097022202dc0dc40f581a601e407e80b90122141403284ab01ea0c14549814101ee1e4207ac09117e603f203cc079130202e403c898d12ea2ca41c18ad901263fbc1618305034a267a069c09101fa28a400c40b9906203f405c87f70006205441480fd0122141486583c1213d02e641480fd0122416c03640b780ca03f409f90ed0171024607e8079132e06040328091060a390416e8970812301ec048892b133a05346f7860d20ce118c4cc4091816e084404840b7827a24ac05b899c8173053418240b7912e09c403d8181131225c41c18fef01d20c12048c0fd1d62225a03cc0fd000601e404880191062019407e84ab133a141454988f112f6261c1c18ad91fde0b0c1d78304812301e4497807910621ee44d180f30c2501e607e8003012202dc3fb80790ef620542338d6303ce2f0413281fb206a208a05bc071012201e43bd80b9101102460488071012207c403c806501fa02dc3cf8ff30f4a09c470b822d0c6a3adc07a8208816f024405b80b980ca03f413284e51f063fcc76b892a816f019407e84ab11da23bc271850511c623a44758d09226a236408580b717c1024603c80fd0172024400187a4812301e404880b9231a1e7a05cc09101a6019407e84ab01720574437889502de138c684887c82bb10540ae8a2901f9057607e896f12fa341c07cc5db04f9034e07e8505017305ac0c0409180f2019407e84ab1fe602443d2887d1526141405c409188ce12e407e8d6303ce11ec135860d0c1e18542f68eb70bde16dc7ce8d890766130c0fd80f50412121420d8161045d01e603280fd01223fcc03c8467031e0ab481e81450c1a114c2bf80c181f20682048c0790122030423380fd18aa40f40f1814507661834307860b1d6e15b472c90b3040e42d478588d903de05841358226818301e423380f3207901e603c8467097203f440480c100062052060c1e521bd01e603280fd1fe620540488467031e03f403c87f6812312e40b28467207a183c30585ef1cb2107c6b582f122e10196060809101a604f4032881501fa1174411877b08c601e63f9811100f1034e032883081830194413409180ca208c03287f7027a019440a88311f6e07943bd845d104d0196060830508b204f449280d309ee13bc27480c1060a304c07e845912ee1ed423181e51f6e0ecc03281fb206a25d404884da81a70304182845912f50306069815d0f7204f449780fd1ce626742d7860d152a0304728415d81a604f427b816d0f4a0544496846320aa2eac0f7848103e617a40ae88d882db034c07b87b708c605b20b7d09d178618ea0b6c79b20e1034e22e897b08ba04f4492897708c6034c2f68f66827b000c07ec13d02da0c140c880fd104620a4823802281fb04f407e816d827a05b40b789831fd225da0b7c0e30d323fa434b416d92f6261c7f8801882d7002c44b416797e210ec03a415d8c0218dc5988c60828309c4074413d930a26444cd872512f104d604b807a82671164422824f094a0b741fc41179db6045a06ac0d51369048e04b8750823f2c545d2411582be276459b89de81df047c1f381fb09ca12b40918502816b00344984053821a0452006c0ef026624fc0a084ad00a625041f3800d215e3c7449d80b50ed104ce40c8139224e2512077c13301de24fc3d38053128205040f681e3029220640ad81a71ce636ac220856b046a04f4493413381de24fc3d39099128903be3d380ef128a251c80f894281df014c09a894081230f9c0fd843d098e024421b81db212502461f38fcb03f6139425684c704420984818809109ee061c720405380a6119c4a3405380a624fc0778945082a11d4099815d03020504261910082bb050411a87211032110c4938049013e202c5ee4133882a11d40a080ef128a20640c0905b013e202c67c4115822a09da077c947048e250a029c94707e6105409980ef00a5) (ReplayFast.packedGroup 6 0x38201ecb15006f00dc04b80270a0a00a405a81110162362447b85af1d6e2694107805b028a1f1a01bc0b3004e00a47808239016601b441e4027804e00a44a4807b063e00dc4fe858b0031009e01e803f008601ec0148949004e27f444d80e8804f00a44a4807b008e3ea47fb813f0fa6105c500802713fd011e01489491d6e16bc44d8f4c808700f445b403f805200f40078a02807b00f45018073030100f60148037007a011c4a487d301ee27f201ec0290996142c00f90e9136500de0c08fe9136500a601b803f007a008c00c861f0c3a12cc75b815f1cb200a402b80430fa63f9c4fe89b303020b7424383c5063e07ec13185cf20de2802021c05f00b2015c014805d00861f1c54088f680bf017c02c8509006e00fc01e80230c3a396430f815f003213940fd826315ca173c550817d18c22cdc503405f80ae00a401b803f007a008c30f8eb7003212cc319813f040e03640f782630c5a2ba202cc9b9003e016422c8c6300ae00a402189da80b3015c014803f007a016400c405d80ae00a401b803f007a008c30f8eb700ba1f54859890480bb015c014803f007a1e4c2c440598fb23f9c5044057904600fc01e80290f02407c00c402980b21424014805b00ae20d202dc01f21d1015e01b802900b22b9c1188ae503f61394133803f007a008c30e8e590c3e3adc319813f0356083c21780c70b2e03bc08a402980b200a40258835007e00f402c804b0c6604fc00c84b301b900a6014805900ae0f0401f803d003221344828f4f1f5a048a014c01f00b200dc01f803d0046189428f861f0bda0064014845d0b8a342441189091dbe23940b14059806e00fc01e80230c3e3adc03d89b300b20224049818101d601544fe4059807e00dc01e8023003226cc22e82670c4a13940fd8ae5140205f41e188e113fe06045e989fc80af00dc01f803d0032008c30e8e59201200dc00589da80ab05346f740478f0202944264043807e00f400c84b301ba04fc0998632807f3ac401b403d807a00dc00589dc807b00dc02f87db10a626ec4ee8223028a00f43b5844b18aa119c50584530126176201ec7db10a600dc2e7890b1502285201bc037000600f450588bf10a6415c50a403d800600dc42988bf03e200f43ed80590bf21dac02a89bb1ee601941aa8049009e277422c82dd049e3b3c807403d800600dc4dd8003006e012c501403b82ae055422d842f0ba62fa201cc167114100de00f8033003212cc01b81811152269422c8ee918c618dc47b812908c900de01980371fd2228201bc03302ce3fa441a4033832222e4426878d13ad00a63198879137100961088288803f007c03c8025005200e401b80b909e600cc27a84ad02b6248c00981c31db612ac25788fb02e62c5c590844d007602cc0508a99018a2c6a01dc3031642105401d8b0d008e14942e08aa905fa2c3a01dc4af00d63e4c5878b131f16028c2e5803d153100de00f84f3006613d425680250072056c491801303863b6c03c8415005212ac2578b4f14b22c945828b3b11f62d64226830300762d0c1a18f9316a62d2c01b8f8b0146172c54d803d8a5a303201dc415006612ac17e8b4706b22aa429385c90166146411f82111c2900de01984ad095e02cc06280a11535007e0148033095a00f40ad812f1cfa063c2a3803b006e007c5a78a5915122d0c54d8313158e03145a9401f807a04bc2a380370076007c256815b031e39f403c8025005212ac01f8173162e2a1c5868a99164202ac18982a9158e2c3c062847708462ea201fc029007a39f409785470076007c256815b031e01e42558a6f147a298c23b80ab14f629fc154842314cd00f60128039807200f40418a4e807b05d43aa4039806629640218af2804b00cc25684ab004a111c0e88a7b16b202dc01984ad09ea13cc09680d0804b0094014803f00ae00e40128029095a056c01e8425016d00f6256815b0079015e0128029085210c45d08477175d00e60128029007200fe53d842514fe11dc5374039804a00a401c8b891722109423b8b9280730094014803f084a04740328323007202da01fc18f004a105401484ad091e122c2558435089a0c0c01f805700ba2e1455485c30a6202ac0ba8a9100b62bfa02ec4770049015e01988fb09562e8c5bf83670a4e043c0598b65047e08845b88109156500fe01c803d807a05d457c403d88ee05d457f4025805200cc27a84f316b22d3c2148b47007e00940e881be804b00cc014841514b22d642148b47084a2d745a78025151200fc5798e0f095a12ac15380d71676015c01e8b431f262d2c7c581d10b862c9478d82aa807b00f403b803309562aa42938f13016608fc1108b3f155604240784057805200cc5a78a59168e0c34032841506423e4c5a58f8b055e170c7bf901f065900960198b59169e01dc01f8af3004a0c3402b81d1015d015e02b824b0a6500fe01984ad095600e44c7805b02b62d0c00f8a89031e017201cc03b131d00a601c803f006600a4037803315e6020e0b98aee80df05d4021c171160900a60eb8028807312ac2568a7b088e024401f84ad0956113453d8afd174e00e406940298052024405d4029810600fc25684ab00ca02b44468065006612b425780d314b2297c5338043060e298c172833f069629ac51e835f005201bc0cb846f020204345258e7914ed034e0328033061e))) (q (q (ReplayFast.packedGroup 6 0xce01981910046187472c861f02be17b410882830092190c1ef8bab069a12cc2318fc118c21b3484783c1021a04ac194848906fa0eec00840498322008c30f8e730bda052411940458a3e40f2000c9ed10c601740228919009e00044b18a1f03e627242f0801100ca138c01c87e700920d5202ec011143e00044b18c3d008a2b645f0833f139101160088045143d00060008010808b00044b18263008e27b40228c3d15b20d244e4404593da00044b18263008e17841c18ad905361dfc0228345077d00065198a1f00be0a0c000805d04d609c403388ca80bb01747a6406783f6079c132825902fa28bc23190350ed6131c771815f20f627b41ed8a5280bf0a0c3d1805d05061e8c7a6405d945e16b472c85af02be21c47fc405988b609940fd815503162d5c808403988ba00e200fca290021006e00f801a8057007c0154057803e0fa2028c01f0739013600f8adc808f007c4e04043803e318a020c01f222100fe00f90fe807b007c75a403b803e2a4a01cc01f1a1100de00f81368063007c09d402f803e2dba00ac01f09f1004e01880270996004c00a802f0076052c58a402f962a00c40178013029500be2658085002900a60ab85bf013a433200ac015002600c409f8029183d0056009802f004d004e0138fe9006204fc013806500260b2c20582d3081200541ba800f006e00e42e3807b1f3600f401f8317188601040ef81c9052e0a3c11e9019063d010600f835714fa02cc615807d162a0a4c067821317da04145fc403f881229f4622803f1bd500f60e5803c807f1024205801f053e05cc70c4039802a00e201ec3eb03a205641338ac2807300c409f8c1e806f009c01882cb081200541ba8065186a38a418b8e2c802b10140074013804e004c00a82e3056500c601380630062211439384128063007c013806308b2003c0c0804b18c609ec092402980ca0eb439e4027832200660138019014d009e00c8027004a132c04288c2804f006401288ac80330194018802703222e9401b861f1d6e34bc00c40278062009c0c8806500520eb408f8707012601d2014c029004e2f440c888b8806f3abc6594031806200dc014c1910052009c59480930e4a259201bc03101ca0602018c19113ae06440138b15012601d445c40298746009c014818103221e344614029803e009c133802908ba27040084029832218cc09f8bf11149009e0c884cb089a009c4328f590c3a396403d8fad07824024411402780ca132c11f8a5b00610066420854f1159004601e8019002200a401c802713ba00dc50580f7010a1f6a01bc037002200644ee80671375006600c8037004e416c02088a1006e009c82d80410072141401e803f117617f445c858b01ee21cc02d8794807f00dc013905b008200fc01c803d08ce014423d88b901e622a43848794808300e400c8271004e141401f82871ace16cc1e0851f07a60dac23e403f83ce00e201ec03903ce00dc013801110a6416c3fe8363003100e6014803d0072252a01ec019003e00a401b80270022254482d8883103614142fe894d17de1ea422d80711526237a01cc029103600dc013801112a2416c44181f120a6253a01bc03700721d443a0802f0e7500e601b80290e460044013804d0032141401880f70b161b7c0a3805b0e7500460088039003209b44ed4039802200a449d40118022009c2658029010a00a4019c3f3014d004601b8011109a00c403388350023004401980f9006618cc0aa803701ce1cea019c0291fd218cc09f80330046187c3148eb70b6e083c3de8c77126500ce7f48038802300a42658001006600dc0088750806f02cc01b8065007a00fc02082230c6604fc0b48033109a3efc0114041934a00fc01e8037003201944eb86a91ee6044c4ec403f806e019401f8041044620f2020c835007f00f400c80971eb900f601e8043008200a4021881b012e00fc3d4803700ca009c01e8ebf129a05447dc404380860fcc01b8111007e0194013803d1d7e00a43c980bd051616bc2f68eb707ee45146274043806e0064088803f007a019401386bd0886030c58c87d4807f00f40148027006e019475f8019007e206c42781110972119c11681f704d609c440687fd04ca130c340821f024d00fe0148027016600dc032803f011a025c00c850500820444641890509ca099406a4041806e0194014894b078e24ea01fc027012e00dc0328ebf003200fc0208111190601444834041805208644a6403f804e1414014805b1266009c282805b006e019475f8051136d00f64dd803700ca088c4ee4037804e00a401b803d010a00dc0208043141600a44a88111007e025c44287da808700dc014804112a2044401f8097008604fc0dc4043806e010401e89bb06062352020c03f012e00f454283ad0082010c0888ad309a2187c3138eb70a421262021ca850052252c7c7813f0c66211416e8459129a13344a74041875a2a1401f8097005206440118c250c3e189c2f685551d6e39cc6e48521012a07d409f81530c66010408888df0f52099422e80190726253a020c0cb019a032402082c501d9010629985530bf603ec08180da807f00f4744803710a62a141d6802910361344313852102220124066403d907a00a401e83ad00323abc30f86270c523adc29085b7016a044424c828a807b277401bc027006e1414059803d0082) (ReplayFast.packedGroup 6 0x13041c08d5d1802135c1d283a700120b2c00980110006021c19f8349002a001c12a8268803300440ad8013000600642ef800d0f562ffa00cca5107021304007803f006e01848b140178702004c00884c1180a36cc0b983a71b82367c2148448802713041c080130bea09341d3401389ce005c00884c102b6000c0f68381001e004c557803f1801004e2738017002213040ad800303da0e0400784d7123e00fc6ae4011887e13042fe843d07ce018427784e702622c52007cb1500020b2c0458b9b2242313418d8056801b0c5c032400b87920042004c02f00a1001e5cf83ca80030034000802d00d9000600880010e4a0032000c007001a003c000805f00120f9c005806709c6004c00c80391e3a012c0f38fb70bae00cc135801b00a90066005802b03c640f4306857f1d6e00a4023400f800e003c0a4802b0026001c231805f001a019c271803907be0064194845102be1834833804a803300341e88066801f019c271801300be00342318bab20e217b4306903d005600e405a400980123fa402c800d00ce001c23a83d100e20f942258065065219b47b58e4306163932004c00f00e2003418182d718620ca40038059197a057c30686010bde0f947b5847b00fa018c25c8cef0bfe3cfc5688365021a00242ea400f801a3fa4033800f06e60062007cfe90896016423a809f00ba3412006c00d03020134111805307062c8c04982dd00de003c0a1820e801f0034029804d0302001c011846304460e0c0328b23012601bc007802500fe01a4022858c801f118c0f884bb0a9e16342c3851f1cb2164c1b6902309fe13f47f2836f04ea041a006c0230302014c000806f000e0034027888908c60f7c1fa8b350bd617cc19481351cb2164456282090782120427e400d80a6060459480530302013400780070002008c04980990136009c034845d001a00ec5bc801d0a1609ac5be8ae50af612ec0124027800e01bc00081510151003e000806b00de4644003400d88ba088c167837b216d001e0068027000e021400740278092003401380070086208c07b8fe90001002e005808e8003002c000404f8016013a038c00b0ed501be005885c80db002c4dd406b80162452034c00b0fc1019e00589dc80c7002c4b5405f801626ba02ec00b225d0166005828480ab002c47f40538016280a026c00b1385012e00589448093002c4e740478016211a021c00b12cd00ce00588b28057002c3e7402780161fba012c00b1189008e0058a2a8027002c4fd40078022002c513800b000e138c01c89ce800f001c0078011077a0032007c00b144d003600589f6800f002c513826309ca001c5aa89ce800f002c41187ef028a00040f18be700aa27dc0be856b0c1a273c572817b08fa088c46980650626001a005c00d0016060400989b2801700340c08fe900150036013800b1fd2003400780250c3e008c26784b7116900962bf8eb70fa2078c0148848801f009c005804b001e0094006811a804f004448880110016138c0078bfd00c63b3c5b6400d80220034380800e801b3d6430f8eb70afe011c015800b001a011c7ac861f1d6e00cc01387c508b2010a019cf590c3a3964312851f0065011e7ac861d1cb2189428f88230067402481183c106d62c72015c1e300530514060820e804f1f3402487a0801b002c22d800d04ce011c008400d801a132c0138029010a23f2014c4cb0051009e2658027005309b404280b4804f3d6431485b70c3e085475b800b104601241d080b4801b002c00780ef004e009400688870401009e0318157027e003c02c8f590c3e3adc0138823041e024c4d689b90ba62cb41c88028804f018c09f826d048e24dc40b80ef1762236a00cc3c907aa2c7408c40138032002c0128223002613244638438804b088c0124019801633040058019004b01fc00940198016018c7e784e30032004c3168ecf0d190066875800b803200cc0088027001600b44df400b8032002c01987250049009e4e587251441009650e901f0fbd006600580330f9627bc80f89ea80170064005803313dd0066019802513d6002e019800b002e0062012c04d04ca1394122802b1eb2187472c86250a3e12cc26590092072408c23186cd04da07a41ad810d004e014c13b8211004a142430d90c880a70dc42d440279eb2187472c900909661b3408686250a3e408c1ad80330606009c10882770b4a03fc34880390d3d01360158f590c3a3964312851f096600cc0268065004e084402e867f201240e4366826d06da07a4029405da072077c019802b009a0014013801109c601740238039022e0a944d480df05e6053a02ec4e32072077c1368f590c3a396430f815f0066017c49a800d1762117448b82f9027e05f462f404d86060134133826d00d10136026830300661a7c071404d84460174026806680d300cc34880e2809b138c61c84c921a20e2402680de80cf00cc4eb405d88ba003c28480470aea00e4730800f06e62c7443f83c11e9201a2015c0330d760174133802b00320c0c071402b9eb2187472c90390066091c50d81df0c3e057c2638011137e0604271845d122e0e0c0be802a80bf00cc411826d103d01760198a1d04da2552024cf43027e10e2019c191006601242b14033801600ca00dc4c70035012689381910046187c41180330c4a11742f68cf50586147c2e282cb1091)) (q (ReplayFast.packedGroup 3 0x4c0088003001e0024002850518d6016c0108281024100161c0800b1ed2002c04c809b0702130417f83a5000a070401e82ca800b0e0426083a500060044004800b05fe458c04c809b000a004c007801d050242f40208031000e3e6c165845d006a0712005c38100261304005838521b9002e009801118d5002600485050016432a004c01102b602641c080130982006c2ae8a510012357401b80811e65002600983810982006c008855d00320e9c0ad802314a200240f784490852177c00a8017001a0d5403d402389820e9200dc00303d90066008815b0132004c260838114a2006400b8015006e02041bb40158026) (ReplayFast.packedGroup 1 0x18181003e0002001c001162a003c26080051ada004c00880030702446c11c832f0c12112421080be800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25712 : (runProg 6 (evenMask 217) (s25712,get4 s25712 0) p25712).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h46 h52 h56 h64 h68 h75 h78 h84 h87 h90 h107 h108 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u14 Z2358 14) 46) 62)
  have u48 := (R u62 (R u46 (R u14 Z2364 14) 46) 62)
  have u42 := (R u62 (R u46 (R u14 Z2367 14) 46) 62)
  have u38 := (R u62 (R u46 (R u14 Z2368 14) 46) 62)
  have good : Claims4 f s25712 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5321 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u121 Z1279 121),(R (R (R Z5819 u45 45) u48 48) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2590,(R (R Z6796 u28 28) u68 68),Z2590,Z2590⟩,⟨Z3805,(R Z7691 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R u1 Z389 1),(R Z5433 u42 42),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z6028 u68 68),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u57 Z2941 57),(R Z6928 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4403⟩,⟨⟨(R u7 Z713 7),(R (R Z5550 u42 42) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6400,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7167 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4802 u38 38)⟩,⟨⟨(R Z1044 u23 23),(R Z5667 u42 42),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6616 u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3530,Z7428,Z3530,Z3530⟩,(R (R Z5200 u45 45) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5347 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1372,(R (R Z5842 u48 48) u127 127),Z1372,Z1372⟩,⟨Z2642,(R (R Z6829 u28 28) u68 68),Z2642,Z2642⟩,⟨Z3860,(R Z7735 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z5456 u38 38) u45 45),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1654,Z6168,Z1654,Z1654⟩,⟨(R u121 Z2960 121),(R Z6990 u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4535 u38 38)⟩,⟨⟨Z811,(R (R Z5583 u117 117) u127 127),Z811,Z811⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z6442 u52 52),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z3337,(R Z7221 u75 75),Z3337,Z3337⟩,(R Z4828 u42 42)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5701 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6682 u52 52),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3608,(R Z7497 u108 108),Z3608,Z3608⟩,(R Z5231 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5376 u42 42) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1445 u84 84),(R Z5958 u68 68),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2700,(R (R Z6870 u68 68) u108 108),Z2700,Z2700⟩,⟨Z4003,(R (R Z7828 u52 52) u108 108),Z4003,Z4003⟩⟩,⟨⟨Z557,(R (R Z5487 u45 45) u127 127),Z557,Z557⟩,⟨(R u65 Z1704 65),Z6244,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7054,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4667 u48 48)⟩,⟨⟨(R u20 Z868 20),(R Z5612 u42 42),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1953,Z6500,Z1953,Z1953⟩,⟨Z3408,(R Z7272 u75 75),Z3408,Z3408⟩,(R (R Z4860 u42 42) u45 45)⟩,⟨⟨Z1125,(R (R (R Z5734 u38 38) u48 48) u117 117),Z1125,Z1125⟩,⟨Z2401,(R (R Z6727 u68 68) u108 108),Z2401,Z2401⟩,⟨Z3642,(R Z7559 u52 52),Z3642,Z3642⟩,(R Z5262 u38 38)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R Z5403 u90 90),(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨Z1499,(R Z5996 u68 68),Z1499,Z1499⟩,⟨(R u56 Z2826 56),Z6894,(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R (R Z4269 u38 38) u90 90)⟩,⟨⟨(R (R (R Z647 u69 69) u78 78) u79 79),(R Z5514 u48 48),(R (R (R Z647 u69 69) u78 78) u79 79),(R (R (R Z647 u69 69) u78 78) u79 79)⟩,⟨Z1757,Z6308,Z1757,Z1757⟩,⟨(R Z3123 u108 108),Z7096,(R Z3123 u108 108),(R Z3123 u108 108)⟩,Z4778⟩,⟨⟨Z917,(R Z5639 u117 117),Z917,Z917⟩,⟨(R u7 Z1992 7),(R Z6534 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3498,(R Z7349 u108 108),Z3498,Z3498⟩,(R (R Z4888 u48 48) u127 127)⟩,⟨⟨(R u20 Z1193 20),(R (R Z5768 u42 42) u48 48),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2515 57),(R (R Z6750 u68 68) u75 75),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3753,(R Z7614 u108 108),Z3753,Z3753⟩,(R Z5296 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5328 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5824 u45 45) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2602,(R (R Z6804 u52 52) u68 68),Z2602,Z2602⟩,⟨Z3824,Z7706,Z3824,Z3824⟩⟩,⟨⟨(R u65 Z418 65),Z5438,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6058,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6940,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4427 u38 38)⟩,⟨⟨(R u7 Z722 7),(R (R Z5562 u45 45) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,(R Z6412 u28 28),Z1822,Z1822⟩,⟨(R u126 Z3306 126),(R Z7182 u75 75),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4809 u117 117)⟩,⟨⟨(R u87 Z1051 87),(R (R Z5680 u45 45) u48 48),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6634,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3564,(R Z7442 u52 52),Z3564,Z3564⟩,(R Z5206 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5353 u42 42) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1390 u75 75),(R (R (R Z5849 u48 48) u117 117) u127 127),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2649,(R (R Z6835 u68 68) u108 108),Z2649,Z2649⟩,⟨Z3864,(R (R Z7761 u28 28) u52 52),Z3864,Z3864⟩⟩,⟨⟨Z514,(R (R Z5465 u42 42) u45 45),Z514,Z514⟩,⟨(R u1 Z1663 1),(R Z6188 u75 75),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2964 121),(R Z7005 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4557 u42 42) u45 45)⟩,⟨⟨(R u1 Z825 1),(R Z5590 u45 45),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,Z6460,Z1871,Z1871⟩,⟨Z3353,(R (R Z7234 u75 75) u108 108),Z3353,Z3353⟩,Z4833⟩,⟨⟨Z1108,(R (R Z5711 u38 38) u42 42),Z1108,Z1108⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),(R Z6698 u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨Z3612,(R Z7508 u108 108),Z3612,Z3612⟩,(R Z5239 u45 45)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R Z5381 u42 42) u90 90) u127 127),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1461,(R Z5968 u68 68),Z1461,Z1461⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R (R Z6879 u52 52) u68 68) u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z4203,(R (R Z7844 u52 52) u108 108),Z4203,Z4203⟩⟩,⟨⟨(R Z569 u28 28),(R Z5495 u117 117),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1735 u38 38),Z6260,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7060,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,Z4687⟩,⟨⟨(R u20 Z877 20),(R (R Z5625 u45 45) u48 48),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1962,Z6508,Z1962,Z1962⟩,⟨Z3427,(R (R (R Z7288 u52 52) u75 75) u108 108),Z3427,Z3427⟩,(R (R Z4864 u42 42) u117 117)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R Z5741 u38 38),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u107 Z2428 107),(R Z6733 u68 68),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3649,Z7572,Z3649,Z3649⟩,(R (R Z5270 u42 42) u48 48)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5413 u90 90) u117 117),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z6004 u68 68),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u56 Z2831 56),Z6898,(R u56 Z2831 56),(R u56 Z2831 56)⟩,(R Z4289 u90 90)⟩,⟨⟨(R u14 Z654 14),(R Z5521 u38 38),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1761,(R Z6336 u108 108),Z1761,Z1761⟩,⟨(R u126 Z3197 126),Z7102,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4786 u90 90)⟩,⟨⟨Z958,(R (R Z5649 u117 117) u127 127),Z958,Z958⟩,⟨(R u7 Z1997 7),(R Z6568 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3505,(R Z7366 u108 108),Z3505,Z3505⟩,(R Z4893 u127 127)⟩,⟨⟨(R u56 (R u20 Z1201 20) 56),(R (R (R Z5773 u42 42) u48 48) u127 127),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u121 Z2541 121),(R (R Z6758 u68 68) u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3763,(R Z7623 u108 108),Z3763,Z3763⟩,(R Z5302 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5338 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1341,(R Z5830 u45 45),Z1341,Z1341⟩,⟨Z2611,(R Z6811 u68 68),Z2611,Z2611⟩,⟨Z3829,Z7718,Z3829,Z3829⟩⟩,⟨⟨(R u65 Z431 65),(R Z5443 u38 38),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1638,Z6098,Z1638,Z1638⟩,⟨(R u121 Z2952 121),Z6962,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4445⟩,⟨⟨(R u14 Z770 14),(R Z5567 u48 48),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1829,Z6424,Z1829,Z1829⟩,⟨Z3320,(R (R Z7198 u75 75) u108 108),Z3320,Z3320⟩,(R Z4816 u42 42)⟩,⟨⟨Z1077,(R Z5685 u45 45),Z1077,Z1077⟩,⟨(R u121 Z2128 121),(R Z6646 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3570,(R Z7470 u108 108),Z3570,Z3570⟩,Z5210⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5362 u90 90) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1426,(R (R Z5859 u117 117) u127 127),Z1426,Z1426⟩,⟨Z2658,(R (R Z6842 u28 28) u68 68),Z2658,Z2658⟩,⟨Z3880,(R Z7772 u108 108),Z3880,Z3880⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z5469 u42 42) u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1689 65),(R Z6212 u75 75),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z3018,(R Z7033 u108 108),Z3018,Z3018⟩,(R (R Z4587 u42 42) u127 127)⟩,⟨⟨(R u65 Z845 65),(R (R Z5598 u38 38) u42 42),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1897 u45 45),Z6476,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3373,(R (R Z7244 u75 75) u108 108),Z3373,Z3373⟩,Z4844⟩,⟨⟨Z1114,(R (R (R Z5716 u38 38) u42 42) u127 127),Z1114,Z1114⟩,⟨(R (R Z2267 u43 43) u48 48),(R Z6712 u52 52),(R (R Z2267 u43 43) u48 48),(R (R Z2267 u43 43) u48 48)⟩,⟨Z3616,Z7516,Z3616,Z3616⟩,Z5245⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5393 u45 45) u90 90) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5976 u68 68),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6886,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4235⟩,⟨⟨(R (R (R Z594 u68 68) u75 75) u108 108),(R Z5502 u127 127),(R (R (R Z594 u68 68) u75 75) u108 108),(R (R (R Z594 u68 68) u75 75) u108 108)⟩,⟨Z1744,Z6272,Z1744,Z1744⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7072 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4707 u127 127)⟩,⟨⟨Z882,(R Z5630 u45 45),Z882,Z882⟩,⟨(R Z1974 u110 110),Z6516,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3443,(R Z7303 u108 108),Z3443,Z3443⟩,(R Z4877 u45 45)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R (R (R Z5749 u38 38) u117 117) u127 127),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2500,(R (R Z6738 u28 28) u68 68),Z2500,Z2500⟩,⟨Z3668,(R Z7586 u52 52),Z3668,Z3668⟩,(R (R Z5276 u42 42) u127 127)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z5421 u42 42),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1560,(R Z6012 u68 68),Z1560,Z1560⟩,⟨Z2842,(R Z6905 u75 75),Z2842,Z2842⟩,(R Z4307 u90 90)⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R Z5531 u127 127),(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1765,Z6354,Z1765,Z1765⟩,⟨(R u126 Z3203 126),(R Z7114 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R Z4792 u48 48) u90 90)⟩,⟨⟨(R u20 Z973 20),(R (R Z5656 u38 38) u48 48),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z2052 u38 38) u48 48),Z6582,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z3515,(R Z7386 u52 52),Z3515,Z3515⟩,(R (R Z4900 u117 117) u127 127)⟩,⟨⟨(R u57 Z1239 57),(R (R Z5779 u42 42) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2556 u117 117),(R Z6773 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3780,Z7637,Z3780,Z3780⟩,(R Z5312 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5342 u42 42) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1364 u28 28),(R (R Z5837 u45 45) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2634 u52 52),(R (R Z6816 u52 52) u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3835,(R Z7725 u52 52),Z3835,Z3835⟩⟩,⟨⟨Z470,Z5448,Z470,Z470⟩,⟨Z1644,Z6118,Z1644,Z1644⟩,⟨(R u121 Z2956 121),Z6976,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4473 u42 42)⟩,⟨⟨(R (R (R Z805 u72 72) u78 78) u79 79),Z5575,(R (R (R Z805 u72 72) u78 78) u79 79),(R (R (R Z805 u72 72) u78 78) u79 79)⟩,⟨Z1845,Z6432,Z1845,Z1845⟩,⟨Z3326,(R Z7209 u75 75),Z3326,Z3326⟩,(R Z4822 u117 117)⟩,⟨⟨(R Z1097 u30 30),(R (R Z5689 u48 48) u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2187 u110 110),(R Z6660 u108 108),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3591,Z7490,Z3591,Z3591⟩,(R Z5218 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5367 u38 38) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5868 u127 127),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2663,(R (R Z6852 u68 68) u108 108),Z2663,Z2663⟩,⟨Z3884,(R Z7791 u108 108),Z3884,Z3884⟩⟩,⟨⟨Z550,(R Z5482 u45 45),Z550,Z550⟩,⟨(R u65 Z1698 65),(R (R Z6226 u52 52) u75 75),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z3029 57),(R Z7042 u75 75),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4647 u45 45) u127 127)⟩,⟨⟨(R u65 Z854 65),(R (R Z5604 u38 38) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6492,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨Z3385,(R (R (R Z7253 u28 28) u75 75) u108 108),Z3385,Z3385⟩,(R (R Z4849 u38 38) u42 42)⟩,⟨⟨Z1119,(R (R (R Z5728 u38 38) u45 45) u117 117),Z1119,Z1119⟩,⟨Z2336,(R Z6717 u68 68),Z2336,Z2336⟩,⟨Z3620,(R (R Z7529 u28 28) u52 52),Z3620,Z3620⟩,(R Z5257 u127 127)⟩⟩,⟨⟨⟨Z292,(R (R Z5398 u48 48) u90 90),Z292,Z292⟩,⟨Z1495,(R Z5986 u68 68),Z1495,Z1495⟩,⟨(R u126 Z2815 126),Z6890,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4251 u127 127)⟩,⟨⟨Z599,Z5509,Z599,Z599⟩,⟨Z1752,(R Z6288 u52 52),Z1752,Z1752⟩,⟨(R Z3118 u108 108),Z7083,(R Z3118 u108 108),(R Z3118 u108 108)⟩,Z4771⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5634 u48 48) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R Z6526 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3458,Z7326,Z3458,Z3458⟩,(R (R Z4882 u45 45) u127 127)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5763 u42 42) u45 45),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z6743 u68 68),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3706,Z7605,Z3706,Z3706⟩,(R (R Z5288 u45 45) u117 117)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z5427 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1579 u23 23),(R Z6020 u68 68),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z6918,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,(R Z4367 u127 127)⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R (R Z5544 u42 42) u48 48),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨(R Z1791 u43 43),Z6382,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7136 u28 28),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,(R Z4797 u90 90)⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z5661 u38 38),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z6594 u52 52),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z3522,Z7414,Z3522,Z3522⟩,(R Z5195 u90 90)⟩,⟨⟨(R u57 Z1248 57),(R (R (R Z5785 u42 42) u117 117) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z6791 u52 52) u68 68),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3787,(R Z7656 u108 108),Z3787,Z3787⟩,(R (R Z5316 u38 38) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5323 u90 90) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u121 Z1280 121),(R (R Z5821 u45 45) u48 48),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2596,(R Z6800 u68 68),Z2596,Z2596⟩,⟨Z3806,(R (R Z7695 u28 28) u52 52),Z3806,Z3806⟩⟩,⟨⟨(R u1 Z392 1),(R Z5435 u45 45),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1606,Z6030,Z1606,Z1606⟩,⟨(R u57 Z2945 57),Z6932,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4407 u117 117)⟩,⟨⟨(R u7 Z716 7),(R (R Z5559 u45 45) u48 48),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1818,Z6404,Z1818,Z1818⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7169 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R Z4803 u42 42)⟩,⟨⟨(R Z1046 u23 23),(R (R Z5668 u42 42) u117 117),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u121 Z2115 121),(R Z6622 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3531,(R Z7430 u108 108),Z3531,Z3531⟩,(R (R Z5201 u48 48) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5348 u90 90) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1374,(R (R Z5843 u48 48) u117 117),Z1374,Z1374⟩,⟨Z2645,(R Z6832 u68 68),Z2645,Z2645⟩,⟨Z3861,(R Z7736 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5457 u38 38) u48 48),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1656,(R Z6172 u75 75),Z1656,Z1656⟩,⟨(R u121 Z2961 121),(R Z6995 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4539 u38 38) u117 117)⟩,⟨⟨(R u1 Z814 1),(R Z5586 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1867 u68 68),Z6448,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z3341,(R (R Z7223 u75 75) u108 108),Z3341,Z3341⟩,(R Z4830 u45 45)⟩,⟨⟨Z1103,(R (R Z5704 u117 117) u127 127),Z1103,Z1103⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),Z6686,(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨Z3609,(R Z7499 u52 52),Z3609,Z3609⟩,(R Z5234 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5377 u42 42) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5960 u68 68),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2706,(R (R Z6872 u52 52) u68 68),Z2706,Z2706⟩,⟨(R Z4189 u90 90),(R Z7832 u52 52),(R Z4189 u90 90),(R Z4189 u90 90)⟩⟩,⟨⟨Z559,(R Z5488 u48 48),Z559,Z559⟩,⟨Z1712,Z6248,Z1712,Z1712⟩,⟨(R u121 Z3048 121),Z7055,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4671 u48 48) u127 127)⟩,⟨⟨Z873,(R (R Z5613 u42 42) u117 117),Z873,Z873⟩,⟨Z1954,Z6502,Z1954,Z1954⟩,⟨Z3422,(R Z7278 u75 75),Z3422,Z3422⟩,(R (R Z4861 u42 42) u48 48)⟩,⟨⟨Z1126,(R (R Z5736 u38 38) u48 48),Z1126,Z1126⟩,⟨(R (R (R Z2423 u43 43) u45 45) u48 48),(R (R Z6729 u52 52) u68 68),(R (R (R Z2423 u43 43) u45 45) u48 48),(R (R (R Z2423 u43 43) u45 45) u48 48)⟩,⟨Z3644,(R Z7561 u108 108),Z3644,Z3644⟩,(R Z5263 u38 38)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),(R Z5406 u90 90),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u126 Z1530 126),(R Z5998 u68 68),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u56 Z2827 56),Z6895,(R u56 Z2827 56),(R u56 Z2827 56)⟩,(R (R Z4271 u38 38) u90 90)⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u79 79),(R Z5517 u117 117),(R (R (R Z649 u69 69) u78 78) u79 79),(R (R (R Z649 u69 69) u78 78) u79 79)⟩,⟨Z1758,Z6316,Z1758,Z1758⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7099,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4782⟩,⟨⟨(R u20 Z919 20),Z5641,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u7 Z1993 7),(R Z6536 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3500,(R Z7356 u28 28),Z3500,Z3500⟩,Z4889⟩,⟨⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5769 u42 42) u48 48),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u57 Z2516 57),(R (R Z6751 u68 68) u75 75),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3754,Z7618,Z3754,Z3754⟩,(R (R Z5297 u48 48) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5330 u42 42) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5826 u45 45),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2605,(R Z6807 u68 68),Z2605,Z2605⟩,⟨Z3826,(R Z7708 u108 108),Z3826,Z3826⟩⟩,⟨⟨(R u65 Z421 65),(R Z5439 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6060,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2949 121),(R Z6942 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4429 u42 42)⟩,⟨⟨(R u7 Z723 7),(R Z5564 u45 45),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1823,Z6416,Z1823,Z1823⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7184 u75 75) u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,(R Z4812 u127 127)⟩,⟨⟨Z1054,(R Z5681 u45 45),Z1054,Z1054⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6636,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3566,(R (R Z7449 u28 28) u108 108),Z3566,Z3566⟩,(R (R Z5207 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5355 u45 45) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1391 u75 75),(R (R Z5852 u48 48) u127 127),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2651,(R (R Z6837 u52 52) u68 68),Z2651,Z2651⟩,⟨Z3866,(R (R Z7763 u28 28) u108 108),Z3866,Z3866⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z5466 u42 42) u48 48),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u1 Z1666 1),(R Z6190 u75 75),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7023 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4571 u42 42)⟩,⟨⟨(R u1 Z828 1),(R Z5591 u48 48),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1893 u38 38) u45 45),Z6468,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨Z3355,(R Z7240 u75 75),Z3355,Z3355⟩,(R Z4834 u117 117)⟩,⟨⟨Z1109,(R (R Z5712 u38 38) u42 42),Z1109,Z1109⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z6700 u108 108),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3613,(R Z7512 u28 28),Z3613,Z3613⟩,(R Z5240 u48 48)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5390 u45 45) u48 48) u90 90),Z163,Z163⟩,⟨Z1464,(R Z5970 u68 68),Z1464,Z1464⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6883 u52 52) u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨(R Z4227 u48 48),(R Z7850 u108 108),(R Z4227 u48 48),(R Z4227 u48 48)⟩⟩,⟨⟨(R Z571 u28 28),Z5497,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R Z1738 u38 38) u42 42),Z6264,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z3071,(R Z7064 u108 108),Z3071,Z3071⟩,(R Z4691 u127 127)⟩,⟨⟨(R u20 Z878 20),(R Z5626 u45 45),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1963,Z6510,Z1963,Z1963⟩,⟨Z3428,Z7293,Z3428,Z3428⟩,(R Z4866 u42 42)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R (R Z5742 u38 38) u127 127),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z6734 u68 68),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3651,(R Z7578 u28 28),Z3651,Z3651⟩,(R Z5271 u42 42)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1553,(R Z6006 u68 68),Z1553,Z1553⟩,⟨(R u56 Z2833 56),(R Z6899 u52 52),(R u56 Z2833 56),(R u56 Z2833 56)⟩,(R Z4291 u90 90)⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R Z5522 u42 42),(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨Z1762,(R Z6342 u52 52),Z1762,Z1762⟩,⟨(R u126 Z3199 126),(R Z7103 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R Z4788 u38 38) u90 90)⟩,⟨⟨(R u87 Z961 87),(R Z5652 u127 127),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2030,Z6576,Z2030,Z2030⟩,⟨Z3509,Z7367,Z3509,Z3509⟩,(R Z4894 u117 117)⟩,⟨⟨(R u87 Z1210 87),(R (R Z5775 u42 42) u117 117),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u121 Z2542 121),(R (R (R Z6760 u68 68) u75 75) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3775,(R Z7625 u52 52),Z3775,Z3775⟩,(R Z5303 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5339 u90 90) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1358,(R (R Z5831 u45 45) u127 127),Z1358,Z1358⟩,⟨Z2612,(R Z6812 u68 68),Z2612,Z2612⟩,⟨Z3830,(R Z7719 u108 108),Z3830,Z3830⟩⟩,⟨⟨Z440,(R Z5444 u42 42),Z440,Z440⟩,⟨Z1639,Z6100,Z1639,Z1639⟩,⟨(R u121 Z2953 121),Z6965,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4455 u117 117)⟩,⟨⟨Z775,(R (R Z5568 u48 48) u117 117),Z775,Z775⟩,⟨Z1831,Z6426,Z1831,Z1831⟩,⟨Z3321,(R (R Z7200 u52 52) u75 75),Z3321,Z3321⟩,(R Z4818 u45 45)⟩,⟨⟨Z1079,(R (R Z5686 u45 45) u127 127),Z1079,Z1079⟩,⟨Z2171,Z6650,Z2171,Z2171⟩,⟨Z3572,(R Z7475 u108 108),Z3572,Z3572⟩,(R Z5212 u42 42)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5363 u38 38) u42 42) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1427,(R Z5862 u127 127),Z1427,Z1427⟩,⟨Z2659,(R (R (R Z6844 u28 28) u68 68) u108 108),Z2659,Z2659⟩,⟨Z3881,(R Z7778 u108 108),Z3881,Z3881⟩⟩,⟨⟨Z546,(R Z5471 u42 42),Z546,Z546⟩,⟨(R u65 Z1692 65),(R Z6214 u75 75),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z3019 57),(R Z7038 u75 75),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4623 u45 45) u48 48)⟩,⟨⟨(R u65 Z847 65),(R (R Z5600 u38 38) u45 45),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1902,(R Z6480 u108 108),Z1902,Z1902⟩,⟨Z3375,(R (R Z7246 u52 52) u75 75),Z3375,Z3375⟩,(R Z4845 u117 117)⟩,⟨⟨Z1115,(R (R (R Z5725 u38 38) u45 45) u48 48),Z1115,Z1115⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6713 u68 68),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3617,Z7517,Z3617,Z3617⟩,(R Z5246 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5395 u45 45) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5978 u68 68),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6887,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4239 u117 117)⟩,⟨⟨(R (R (R Z596 u68 68) u75 75) u108 108),(R Z5504 u117 117),(R (R (R Z596 u68 68) u75 75) u108 108),(R (R (R Z596 u68 68) u75 75) u108 108)⟩,⟨Z1746,Z6276,Z1746,Z1746⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7074,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4715 u117 117)⟩,⟨⟨Z884,(R (R Z5631 u45 45) u127 127),Z884,Z884⟩,⟨(R Z1975 u110 110),(R Z6518 u108 108),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3445,Z7314,Z3445,Z3445⟩,(R Z4878 u45 45)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R (R Z5752 u38 38) u127 127),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6739 u68 68),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3670,(R Z7591 u28 28),Z3670,Z3670⟩,(R (R Z5285 u45 45) u48 48)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z5423 u45 45),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1566,(R (R Z6014 u68 68) u108 108),Z1566,Z1566⟩,⟨(R Z2851 u23 23),(R Z6906 u75 75),(R Z2851 u23 23),(R Z2851 u23 23)⟩,(R (R Z4311 u90 90) u127 127)⟩,⟨⟨(R u14 Z663 14),(R (R Z5534 u38 38) u45 45),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R Z1787 u43 43),Z6358,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u126 Z3204 126),(R Z7118 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4793 u90 90)⟩,⟨⟨(R u20 Z976 20),(R Z5657 u38 38),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2067,Z6584,Z2067,Z2067⟩,⟨Z3517,(R Z7394 u108 108),Z3517,Z3517⟩,(R Z4903 u127 127)⟩,⟨⟨(R u57 Z1242 57),(R Z5781 u42 42),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2560,(R (R Z6775 u68 68) u108 108),Z2560,Z2560⟩,⟨Z3783,(R Z7639 u108 108),Z3783,Z3783⟩,(R Z5313 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5344 u45 45) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1365 u28 28),(R Z5838 u48 48),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2635 u52 52),(R Z6818 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3854,(R Z7727 u108 108),Z3854,Z3854⟩⟩,⟨⟨Z481,(R Z5450 u117 117),Z481,Z481⟩,⟨Z1646,Z6126,Z1646,Z1646⟩,⟨(R u121 Z2957 121),(R Z6978 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4475 u42 42)⟩,⟨⟨(R (R (R Z806 u72 72) u78 78) u79 79),(R Z5576 u127 127),(R (R (R Z806 u72 72) u78 78) u79 79),(R (R (R Z806 u72 72) u78 78) u79 79)⟩,⟨Z1847,(R Z6434 u108 108),Z1847,Z1847⟩,⟨Z3327,(R (R Z7211 u75 75) u108 108),Z3327,Z3327⟩,Z4824⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5691 u48 48),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6664,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3593,(R Z7491 u28 28),Z3593,Z3593⟩,(R Z5221 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5372 u38 38) u90 90) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5871 u117 117) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2665,(R (R Z6854 u52 52) u68 68),Z2665,Z2665⟩,⟨Z3886,(R Z7796 u52 52),Z3886,Z3886⟩⟩,⟨⟨Z551,(R Z5483 u45 45),Z551,Z551⟩,⟨(R u65 Z1700 65),(R Z6232 u75 75),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z3031 57),(R Z7044 u75 75),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4649 u48 48)⟩,⟨⟨(R u65 Z856 65),(R (R Z5609 u42 42) u45 45),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6494 u28 28),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z3386,(R (R Z7261 u75 75) u108 108),Z3386,Z3386⟩,(R (R Z4851 u38 38) u45 45)⟩,⟨⟨Z1121,(R (R Z5730 u38 38) u45 45),Z1121,Z1121⟩,⟨(R Z2342 u110 110),(R Z6719 u68 68),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3632,Z7533,Z3632,Z3632⟩,(R (R Z5258 u38 38) u42 42)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z5399 u48 48) u90 90) u117 117),(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨Z1496,(R Z5988 u68 68),Z1496,Z1496⟩,⟨(R u126 Z2816 126),(R Z6891 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4255 u90 90)⟩,⟨⟨(R Z625 u45 45),(R Z5510 u38 38),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1753,Z6292,Z1753,Z1753⟩,⟨Z3119,Z7084,Z3119,Z3119⟩,Z4772⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5636 u48 48),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),(R Z6528 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3469,(R Z7328 u108 108),Z3469,Z3469⟩,(R Z4883 u48 48)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),(R (R (R Z5764 u42 42) u45 45) u117 117),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2507,(R (R Z6744 u68 68) u108 108),Z2507,Z2507⟩,⟨Z3725,Z7606,Z3725,Z3725⟩,(R Z5290 u45 45)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5429,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1580,(R (R Z6022 u52 52) u68 68),Z1580,Z1580⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z6919,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,Z4371⟩,⟨⟨(R (R u14 Z673 14) u30 30),(R Z5545 u42 42),(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨(R u107 Z1793 107),(R Z6386 u108 108),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z3231,Z7139,Z3231,Z3231⟩,(R (R Z4798 u90 90) u127 127)⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R Z5662 u38 38) u127 127),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z6596 u52 52),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z3524,Z7417,Z3524,Z3524⟩,(R Z5196 u90 90)⟩,⟨⟨(R u121 Z1274 121),(R (R Z5788 u42 42) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6793 u68 68),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3789,(R Z7674 u108 108),Z3789,Z3789⟩,(R (R Z5317 u42 42) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5326 u90 90) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1282 u90 90),(R (R (R Z5822 u45 45) u48 48) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2598,(R Z6801 u68 68),Z2598,Z2598⟩,⟨Z3809,(R Z7696 u28 28),Z3809,Z3809⟩⟩,⟨⟨(R u1 Z398 1),(R Z5436 u48 48),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1614,Z6032,Z1614,Z1614⟩,⟨(R u57 Z2946 57),Z6933,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4415⟩,⟨⟨(R u7 Z719 7),(R Z5560 u45 45),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1819,Z6406,Z1819,Z1819⟩,⟨(R u126 Z3302 126),(R Z7172 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4805 u45 45)⟩,⟨⟨(R Z1047 u23 23),(R Z5670 u42 42),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u121 Z2117 121),Z6626,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3534,Z7438,Z3534,Z3534⟩,(R Z5202 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5351 u90 90) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1388 u75 75),(R Z5845 u48 48),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2646,(R Z6833 u68 68),Z2646,Z2646⟩,⟨Z3862,(R (R Z7737 u28 28) u108 108),Z3862,Z3862⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5458 u38 38),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1658,(R Z6176 u75 75),Z1658,Z1658⟩,⟨(R u121 Z2962 121),(R (R Z6997 u28 28) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4547 u38 38)⟩,⟨⟨(R u1 Z817 1),(R Z5587 u38 38),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1868 u68 68) u108 108),Z6450,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z3351,(R Z7227 u75 75),Z3351,Z3351⟩,(R Z4831 u48 48)⟩,⟨⟨Z1104,(R (R (R Z5709 u38 38) u42 42) u45 45),Z1104,Z1104⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),Z6688,(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨Z3610,Z7505,Z3610,Z3610⟩,Z5235⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R (R Z5378 u42 42) u90 90) u117 117),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1447,(R (R Z5962 u68 68) u75 75),Z1447,Z1447⟩,⟨(R Z2713 u120 120),(R (R Z6876 u52 52) u68 68),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨(R Z4191 u90 90),(R Z7837 u108 108),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩,⟨⟨Z561,(R Z5492 u48 48),Z561,Z561⟩,⟨Z1715,Z6252,Z1715,Z1715⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7057,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4675⟩,⟨⟨(R u20 Z875 20),(R Z5615 u42 42),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1956,Z6504,Z1956,Z1956⟩,⟨Z3424,(R (R Z7279 u75 75) u108 108),Z3424,Z3424⟩,(R Z4862 u42 42)⟩,⟨⟨Z1127,(R (R (R Z5737 u38 38) u48 48) u127 127),Z1127,Z1127⟩,⟨(R (R Z2426 u43 43) u48 48),(R (R Z6731 u68 68) u75 75),(R (R Z2426 u43 43) u48 48),(R (R Z2426 u43 43) u48 48)⟩,⟨Z3645,(R (R Z7562 u52 52) u108 108),Z3645,Z3645⟩,(R (R Z5264 u38 38) u117 117)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5407 u90 90) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u126 Z1535 126),(R Z6000 u68 68),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u56 Z2828 56),Z6896,(R u56 Z2828 56),(R u56 Z2828 56)⟩,(R (R Z4285 u48 48) u90 90)⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5519,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1759,Z6324,Z1759,Z1759⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7100,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4784 u90 90)⟩,⟨⟨(R u20 Z926 20),(R Z5643 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1995 7),(R Z6550 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3501,(R (R Z7358 u28 28) u108 108),Z3501,Z3501⟩,(R Z4890 u117 117)⟩,⟨⟨(R u56 Z1197 56),(R (R (R Z5770 u42 42) u48 48) u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u57 Z2518 57),(R (R Z6753 u68 68) u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3756,(R Z7619 u108 108),Z3756,Z3756⟩,Z5298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5332 u45 45) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5827 u45 45) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2607,(R (R Z6808 u28 28) u68 68),Z2607,Z2607⟩,⟨Z3827,Z7712,Z3827,Z3827⟩⟩,⟨⟨(R u65 Z422 65),Z5441,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1633,Z6068,Z1633,Z1633⟩,⟨(R u121 Z2950 121),Z6948,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4431 u42 42)⟩,⟨⟨(R u7 Z725 7),(R (R Z5565 u45 45) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1825,Z6418,Z1825,Z1825⟩,⟨Z3317,(R Z7185 u75 75),Z3317,Z3317⟩,Z4814⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z5682 u45 45),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6640 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3568,Z7455,Z3568,Z3568⟩,Z5208⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5356 u48 48) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1392 u75 75),(R Z5856 u127 127),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2655,(R Z6838 u68 68),Z2655,Z2655⟩,⟨Z3868,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3868,Z3868⟩⟩,⟨⟨(R Z517 u43 43),(R Z5467 u42 42),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u1 Z1668 1),(R Z6192 u75 75),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7031 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4575 u42 42) u117 117)⟩,⟨⟨(R u65 Z840 65),(R Z5594 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1894 u38 38),Z6470,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3359,(R Z7241 u75 75),Z3359,Z3359⟩,Z4836⟩,⟨⟨Z1110,(R (R (R Z5713 u38 38) u42 42) u117 117),Z1110,Z1110⟩,⟨Z2262,Z6708,Z2262,Z2262⟩,⟨Z3614,Z7514,Z3614,Z3614⟩,Z5241⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5391 u45 45) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5972 u68 68),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6884 u75 75),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z4229,(R (R Z7851 u52 52) u108 108),Z4229,Z4229⟩⟩,⟨⟨(R Z572 u28 28),(R Z5498 u127 127),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1740,Z6268,Z1740,Z1740⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7068,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4695 u117 117)⟩,⟨⟨(R u20 Z879 20),(R Z5627 u45 45),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1966,Z6512,Z1966,Z1966⟩,⟨Z3430,Z7294,Z3430,Z3430⟩,(R (R Z4867 u42 42) u127 127)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R Z5745 u38 38),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2488,(R Z6735 u68 68),Z2488,Z2488⟩,⟨Z3663,Z7582,Z3663,Z3663⟩,(R (R Z5273 u42 42) u117 117)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5418,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1554,(R Z6008 u68 68),Z1554,Z1554⟩,⟨Z2836,Z6900,Z2836,Z2836⟩,(R Z4295 u90 90)⟩,⟨⟨(R u14 Z657 14),(R Z5524 u45 45),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1763,Z6348,Z1763,Z1763⟩,⟨(R u126 Z3200 126),Z7107,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R Z4789 u42 42) u90 90)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5653 u38 38) u42 42),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u56 Z2036 56),Z6578,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3510,Z7371,Z3510,Z3510⟩,Z4896⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5777 u42 42),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u121 Z2547 121),(R (R (R Z6762 u52 52) u68 68) u75 75),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3776,(R Z7627 u108 108),Z3776,Z3776⟩,(R Z5306 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5340 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1360,(R (R Z5833 u45 45) u117 117),Z1360,Z1360⟩,⟨Z2613,(R Z6813 u68 68),Z2613,Z2613⟩,⟨Z3832,(R Z7721 u52 52),Z3832,Z3832⟩⟩,⟨⟨(R u14 Z446 14),(R Z5446 u45 45),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1640,Z6108,Z1640,Z1640⟩,⟨(R u121 Z2954 121),(R Z6967 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4467 u127 127)⟩,⟨⟨(R Z783 u48 48),(R Z5570 u48 48),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1833,Z6428,Z1833,Z1833⟩,⟨Z3322,(R Z7203 u75 75),Z3322,Z3322⟩,(R Z4819 u48 48)⟩,⟨⟨Z1082,(R Z5687 u48 48),Z1082,Z1082⟩,⟨(R (R Z2183 u108 108) u110 110),Z6652,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3575,(R (R Z7484 u52 52) u108 108),Z3575,Z3575⟩,(R Z5214 u45 45)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5365 u38 38) u45 45) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1430,(R Z5864 u117 117),Z1430,Z1430⟩,⟨Z2660,(R (R (R Z6846 u28 28) u52 52) u68 68),Z2660,Z2660⟩,⟨Z3882,(R Z7783 u108 108),Z3882,Z3882⟩⟩,⟨⟨Z547,(R (R Z5472 u42 42) u127 127),Z547,Z547⟩,⟨(R u65 Z1694 65),(R Z6216 u75 75),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z3020 57),(R Z7039 u75 75),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4635 u45 45) u117 117)⟩,⟨⟨(R u65 Z851 65),(R Z5602 u38 38),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6484,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z3382,(R Z7247 u75 75),Z3382,Z3382⟩,Z4847⟩,⟨⟨Z1116,(R (R Z5726 u38 38) u45 45),Z1116,Z1116⟩,⟨Z2332,(R Z6715 u68 68),Z2332,Z2332⟩,⟨Z3618,(R Z7518 u108 108),Z3618,Z3618⟩,(R Z5247 u38 38)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5396 u45 45) u90 90) u127 127),Z247,Z247⟩,⟨Z1479,(R Z5980 u68 68),Z1479,Z1479⟩,⟨(R (R Z2743 u54 54) u61 61),Z6888,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4245⟩,⟨⟨(R (R (R Z597 u68 68) u75 75) u108 108),(R (R Z5505 u117 117) u127 127),(R (R (R Z597 u68 68) u75 75) u108 108),(R (R (R Z597 u68 68) u75 75) u108 108)⟩,⟨Z1749,(R Z6280 u108 108),Z1749,Z1749⟩,⟨Z3106,(R Z7078 u108 108),Z3106,Z3106⟩,(R (R Z4719 u117 117) u127 127)⟩,⟨⟨Z897,(R Z5632 u48 48),Z897,Z897⟩,⟨(R Z1976 u110 110),(R Z6520 u108 108),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3452,(R Z7316 u108 108),Z3452,Z3452⟩,(R (R Z4879 u45 45) u117 117)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),(R (R (R Z5761 u42 42) u45 45) u48 48),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6740 u68 68),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3689,(R (R Z7595 u28 28) u52 52),Z3689,Z3689⟩,(R Z5286 u45 45)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5424 u48 48),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1572,(R (R Z6016 u68 68) u108 108),Z1572,Z1572⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R Z6911 u75 75),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,Z4315⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R (R Z5535 u38 38) u48 48),(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨Z1788,Z6360,Z1788,Z1788⟩,⟨(R u126 Z3206 126),Z7122,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4794 u90 90)⟩,⟨⟨(R u20 Z982 20),(R Z5658 u38 38),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6588 u108 108),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3519,Z7400,Z3519,Z3519⟩,(R Z5193 u90 90)⟩,⟨⟨(R u57 Z1244 57),(R (R Z5782 u42 42) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6787 u68 68),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3784,(R Z7641 u52 52),Z3784,Z3784⟩,(R Z5314 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5345 u48 48) u90 90),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1368,(R (R Z5839 u48 48) u117 117),Z1368,Z1368⟩,⟨(R Z2637 u52 52),(R Z6823 u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3858,(R (R Z7728 u52 52) u108 108),Z3858,Z3858⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5453 u127 127),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1649,(R Z6162 u52 52),Z1649,Z1649⟩,⟨(R u121 Z2958 121),Z6986,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4523 u38 38) u45 45)⟩,⟨⟨(R (R (R Z808 u72 72) u78 78) u79 79),(R Z5577 u117 117),(R (R (R Z808 u72 72) u78 78) u79 79),(R (R (R Z808 u72 72) u78 78) u79 79)⟩,⟨Z1850,(R Z6436 u108 108),Z1850,Z1850⟩,⟨Z3333,(R (R Z7213 u52 52) u75 75),Z3333,Z3333⟩,Z4826⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R (R Z5692 u48 48) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u107 Z2226 107),Z6672,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3594,Z7495,Z3594,Z3594⟩,Z5222⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5374 u42 42) u45 45) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1443 u90 90),(R Z5954 u68 68),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2694,(R (R Z6859 u68 68) u108 108),Z2694,Z2694⟩,⟨Z3983,(R Z7812 u108 108),Z3983,Z3983⟩⟩,⟨⟨Z553,(R (R Z5484 u45 45) u117 117),Z553,Z553⟩,⟨(R u65 Z1701 65),Z6236,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z3033 57),(R Z7047 u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4655 u48 48)⟩,⟨⟨Z859,(R (R Z5610 u42 42) u48 48),Z859,Z859⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z6496 u28 28),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨Z3388,(R Z7262 u75 75),Z3388,Z3388⟩,(R (R Z4852 u38 38) u48 48)⟩,⟨⟨Z1123,(R (R (R Z5731 u38 38) u45 45) u127 127),Z1123,Z1123⟩,⟨(R Z2344 u110 110),(R Z6720 u68 68),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3633,(R Z7535 u108 108),Z3633,Z3633⟩,(R (R Z5260 u38 38) u45 45)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),(R (R Z5401 u48 48) u90 90),(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨Z1497,(R (R Z5992 u28 28) u68 68),Z1497,Z1497⟩,⟨(R u126 Z2818 126),Z6892,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4259 u90 90)⟩,⟨⟨Z644,(R Z5511 u42 42),Z644,Z644⟩,⟨Z1755,Z6300,Z1755,Z1755⟩,⟨(R Z3120 u108 108),(R Z7085 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R Z4774 u42 42)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5637 u48 48) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z6530,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3471,Z7337,Z3471,Z3471⟩,(R Z4884 u48 48)⟩,⟨⟨(R u87 Z1177 87),(R (R Z5766 u42 42) u45 45),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u57 Z2509 57),(R Z6747 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3730,Z7607,Z3730,Z3730⟩,(R (R Z5291 u45 45) u127 127)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5431,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u87 Z1581 87),(R (R Z6024 u52 52) u68 68),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z6924,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,(R Z4391 u45 45)⟩,⟨⟨(R u7 Z707 7),(R (R Z5547 u42 42) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u107 Z1799 107),(R Z6394 u52 52),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7141 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4800⟩,⟨⟨Z1023,(R (R Z5664 u42 42) u45 45),Z1023,Z1023⟩,⟨Z2083,Z6600,Z2083,Z2083⟩,⟨Z3527,(R Z7419 u108 108),Z3527,Z3527⟩,(R (R Z5197 u38 38) u90 90)⟩,⟨⟨(R u121 Z1276 121),(R (R Z5817 u45 45) u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6794 u68 68),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3801,Z7677,Z3801,Z3801⟩,(R (R Z5319 u45 45) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5327 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5823 u45 45),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2599,(R (R Z6802 u68 68) u108 108),Z2599,Z2599⟩,⟨Z3823,Z7699,Z3823,Z3823⟩⟩,⟨⟨Z410,Z5437,Z410,Z410⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6050,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2947 57),Z6938,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4419 u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z5561 u45 45),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1820,Z6408,Z1820,Z1820⟩,⟨(R u126 Z3303 126),(R Z7179 u75 75),(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4807⟩,⟨⟨(R Z1049 u23 23),(R (R Z5671 u42 42) u127 127),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u121 Z2119 121),Z6632,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3563,(R Z7440 u108 108),Z3563,Z3563⟩,(R Z5203 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5352 u38 38) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1389,(R (R Z5848 u48 48) u117 117),Z1389,Z1389⟩,⟨Z2647,(R Z6834 u68 68),Z2647,Z2647⟩,⟨Z3863,(R (R Z7755 u28 28) u108 108),Z3863,Z3863⟩⟩,⟨⟨Z496,(R (R Z5460 u38 38) u117 117),Z496,Z496⟩,⟨Z1659,(R Z6184 u75 75),Z1659,Z1659⟩,⟨(R u121 Z2963 121),Z7003,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4551 u38 38) u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z5588 u42 42),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1869 u68 68) u108 108),Z6452,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z3352,(R Z7232 u75 75),Z3352,Z3352⟩,Z4832⟩,⟨⟨Z1105,(R (R (R Z5710 u38 38) u42 42) u48 48),Z1105,Z1105⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R Z6694 u52 52) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨Z3611,Z7506,Z3611,Z3611⟩,(R Z5237 u42 42)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5380 u42 42) u90 90),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1458,(R (R Z5964 u68 68) u75 75),Z1458,Z1458⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6878 u68 68) u108 108),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z4195,(R Z7839 u108 108),Z4195,Z4195⟩⟩,⟨⟨Z564,(R (R Z5493 u48 48) u127 127),Z564,Z564⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z6256 u28 28),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u121 Z3059 121),(R Z7058 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4679 u117 117)⟩,⟨⟨(R u20 Z876 20),(R (R Z5616 u42 42) u127 127),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1957,Z6506,Z1957,Z1957⟩,⟨Z3425,(R (R Z7287 u75 75) u108 108),Z3425,Z3425⟩,(R Z4863 u42 42)⟩,⟨⟨Z1128,(R (R Z5739 u38 38) u117 117),Z1128,Z1128⟩,⟨(R (R Z2427 u43 43) u45 45),(R Z6732 u68 68),(R (R Z2427 u43 43) u45 45),(R (R Z2427 u43 43) u45 45)⟩,⟨Z3647,(R Z7566 u52 52),Z3647,Z3647⟩,(R (R Z5269 u42 42) u45 45)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5411 u90 90) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u126 Z1541 126),(R Z6002 u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u56 Z2830 56),(R Z6897 u108 108),(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R (R Z4287 u48 48) u90 90)⟩,⟨⟨(R u14 Z653 14),(R Z5520 u127 127),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1760,Z6328,Z1760,Z1760⟩,⟨(R u126 Z3195 126),Z7101,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4785 u90 90)⟩,⟨⟨(R Z943 u23 23),(R Z5648 u117 117),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u7 Z1996 7),(R (R Z6562 u28 28) u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3503,Z7364,Z3503,Z3503⟩,Z4892⟩,⟨⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5772 u42 42) u48 48),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u121 Z2535 121),(R (R Z6755 u68 68) u75 75),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3757,(R Z7621 u52 52),Z3757,Z3757⟩,Z5301⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5333 u48 48) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5828 u45 45) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2608,(R Z6810 u68 68),Z2608,Z2608⟩,⟨Z3828,Z7717,Z3828,Z3828⟩⟩,⟨⟨(R u65 Z430 65),(R Z5442 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1637,Z6076,Z1637,Z1637⟩,⟨(R u121 Z2951 121),(R Z6955 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4439 u45 45)⟩,⟨⟨Z758,(R Z5566 u48 48),Z758,Z758⟩,⟨Z1827,Z6422,Z1827,Z1827⟩,⟨Z3318,(R Z7196 u75 75),Z3318,Z3318⟩,(R Z4815 u38 38)⟩,⟨⟨Z1076,(R (R Z5683 u45 45) u117 117),Z1076,Z1076⟩,⟨(R u121 Z2126 121),Z6644,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3569,(R Z7457 u108 108),Z3569,Z3569⟩,Z5209⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5357 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1393 u75 75),(R Z5858 u117 117),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2656,(R (R Z6839 u28 28) u68 68),Z2656,Z2656⟩,⟨Z3875,(R (R Z7768 u28 28) u52 52),Z3875,Z3875⟩⟩,⟨⟨(R Z518 u43 43),(R Z5468 u42 42),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u1 Z1672 1),(R Z6200 u75 75),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7032 u52 52) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4583 u42 42)⟩,⟨⟨(R u65 Z843 65),(R Z5597 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1895 u38 38) u45 45),Z6472,(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨Z3372,(R Z7242 u75 75),Z3372,Z3372⟩,(R Z4839 u42 42)⟩,⟨⟨Z1113,(R (R Z5715 u38 38) u42 42),Z1113,Z1113⟩,⟨(R (R (R Z2265 u42 42) u43 43) u48 48),(R Z6710 u52 52),(R (R (R Z2265 u42 42) u43 43) u48 48),(R (R (R Z2265 u42 42) u43 43) u48 48)⟩,⟨Z3615,Z7515,Z3615,Z3615⟩,(R Z5243 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5392 u45 45) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5974 u68 68),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2735,Z6885,Z2735,Z2735⟩,Z4231⟩,⟨⟨Z584,(R Z5499 u117 117),Z584,Z584⟩,⟨Z1743,Z6270,Z1743,Z1743⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7069,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4703⟩,⟨⟨(R u20 Z880 20),(R (R Z5628 u45 45) u117 117),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R Z1971 u110 110),Z6514,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3437,Z7299,Z3437,Z3437⟩,(R (R Z4876 u45 45) u48 48)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5748 u38 38) u117 117),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2489,(R Z6737 u68 68),Z2489,Z2489⟩,⟨Z3665,(R Z7584 u108 108),Z3665,Z3665⟩,(R Z5275 u42 42)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5419,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1557,(R Z6010 u68 68),Z1557,Z1557⟩,⟨Z2839,(R Z6903 u75 75),Z2839,Z2839⟩,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R Z5525 u48 48),(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨Z1764,Z6350,Z1764,Z1764⟩,⟨(R u126 Z3201 126),Z7112,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R Z4791 u45 45) u90 90)⟩,⟨⟨(R u20 Z971 20),(R (R Z5655 u38 38) u45 45),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u56 Z2049 56),Z6580,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3512,(R Z7384 u108 108),Z3512,Z3512⟩,(R Z4899 u117 117)⟩,⟨⟨Z1235,(R (R Z5778 u42 42) u127 127),Z1235,Z1235⟩,⟨(R u121 Z2548 121),(R Z6764 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3778,(R Z7632 u52 52),Z3778,Z3778⟩,(R Z5308 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5341 u38 38) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1363 u28 28),(R (R (R Z5834 u45 45) u117 117) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2632,(R (R Z6814 u68 68) u108 108),Z2632,Z2632⟩,⟨Z3833,Z7722,Z3833,Z3833⟩⟩,⟨⟨(R u14 Z452 14),(R Z5447 u48 48),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1643,Z6114,Z1643,Z1643⟩,⟨(R u121 Z2955 121),(R Z6969 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4469 u38 38)⟩,⟨⟨Z803,(R (R Z5571 u48 48) u127 127),Z803,Z803⟩,⟨Z1836,Z6430,Z1836,Z1836⟩,⟨Z3323,(R Z7204 u75 75),Z3323,Z3323⟩,Z4820⟩,⟨⟨Z1088,(R Z5688 u48 48),Z1088,Z1088⟩,⟨(R (R Z2185 u108 108) u110 110),Z6656,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3589,(R Z7485 u108 108),Z3589,Z3589⟩,Z5216⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5366 u38 38) u48 48) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1439,(R (R Z5865 u117 117) u127 127),Z1439,Z1439⟩,⟨Z2661,(R Z6850 u68 68),Z2661,Z2661⟩,⟨Z3883,(R Z7787 u108 108),Z3883,Z3883⟩⟩,⟨⟨Z548,(R (R Z5481 u45 45) u48 48),Z548,Z548⟩,⟨(R u65 Z1695 65),(R (R Z6220 u75 75) u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z3022 57),(R Z7040 u75 75),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4643 u45 45)⟩,⟨⟨(R u65 Z853 65),(R Z5603 u38 38),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z6488 u52 52),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨Z3384,(R (R Z7251 u28 28) u75 75),Z3384,Z3384⟩,(R Z4848 u127 127)⟩,⟨⟨Z1118,(R (R Z5727 u38 38) u45 45),Z1118,Z1118⟩,⟨Z2334,(R Z6716 u68 68),Z2334,Z2334⟩,⟨Z3619,(R Z7520 u52 52),Z3619,Z3619⟩,(R Z5254 u117 117)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z5397 u48 48) u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1487,(R Z5984 u68 68),Z1487,Z1487⟩,⟨(R (R Z2744 u54 54) u61 61),Z6889,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4247⟩,⟨⟨(R (R Z598 u68 68) u108 108),(R Z5508 u127 127),(R (R Z598 u68 68) u108 108),(R (R Z598 u68 68) u108 108)⟩,⟨Z1750,Z6284,Z1750,Z1750⟩,⟨Z3115,Z7082,Z3115,Z3115⟩,(R Z4768 u90 90)⟩,⟨⟨Z909,(R Z5633 u48 48),Z909,Z909⟩,⟨(R u7 Z1981 7),Z6524,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3456,Z7323,Z3456,Z3456⟩,(R Z4881 u45 45)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5762 u42 42) u45 45),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6742 u68 68),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3696,Z7599,Z3696,Z3696⟩,(R Z5287 u45 45)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5425,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1574 u23 23),(R Z6018 u68 68),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u56 Z2888 56),(R (R Z6913 u75 75) u108 108),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4355 u117 117)⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R (R Z5543 u42 42) u45 45),(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨(R Z1790 u43 43),Z6374,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u126 Z3208 126),(R Z7124 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R Z4795 u90 90) u117 117)⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z5659 u38 38) u117 117),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6592,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z3521,(R Z7407 u108 108),Z3521,Z3521⟩,(R Z5194 u90 90)⟩,⟨⟨(R u57 Z1245 57),(R (R Z5784 u42 42) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6789 u68 68) u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3786,(R Z7646 u28 28),Z3786,Z3786⟩,(R Z5315 u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5346 u90 90),Z35,Z35⟩,⟨Z1369,(R Z5841 u48 48),Z1369,Z1369⟩,⟨(R Z2638 u52 52),(R (R Z6825 u68 68) u108 108),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3859,(R Z7732 u52 52),Z3859,Z3859⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z5454 u38 38) u42 42),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1650,(R Z6164 u52 52),Z1650,Z1650⟩,⟨(R u121 Z2959 121),(R Z6988 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4529 u38 38)⟩,⟨⟨(R (R Z810 u72 72) u78 78),(R Z5580 u127 127),(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨Z1856,Z6440,Z1856,Z1856⟩,⟨Z3335,(R Z7216 u75 75),Z3335,Z3335⟩,(R Z4827 u38 38)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5698 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u107 Z2232 107),Z6680,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3596,Z7496,Z3596,Z3596⟩,Z5223⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5375 u42 42) u48 48) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5956 u68 68),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2695,(R (R Z6867 u52 52) u68 68),Z2695,Z2695⟩,⟨Z4001,(R Z7825 u52 52),Z4001,Z4001⟩⟩,⟨⟨Z555,(R Z5486 u45 45),Z555,Z555⟩,⟨(R u65 Z1703 65),Z6240,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z3046 121),(R (R Z7049 u75 75) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4659 u48 48) u117 117)⟩,⟨⟨Z864,(R Z5611 u42 42),Z864,Z864⟩,⟨Z1951,Z6498,Z1951,Z1951⟩,⟨Z3390,(R Z7266 u75 75),Z3390,Z3390⟩,(R Z4857 u38 38)⟩,⟨⟨Z1124,(R (R Z5732 u38 38) u48 48),Z1124,Z1124⟩,⟨(R Z2346 u110 110),(R Z6725 u68 68),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3635,(R Z7553 u108 108),Z3635,Z3635⟩,(R (R Z5261 u38 38) u48 48)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R Z5402 u48 48) u90 90) u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1498,(R Z5994 u68 68),Z1498,Z1498⟩,⟨Z2825,Z6893,Z2825,Z2825⟩,(R Z4263 u90 90)⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u79 79),(R Z5513 u45 45),(R (R (R Z646 u69 69) u78 78) u79 79),(R (R (R Z646 u69 69) u78 78) u79 79)⟩,⟨Z1756,Z6304,Z1756,Z1756⟩,⟨(R Z3121 u108 108),(R Z7091 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R Z4776 u45 45)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5638,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z6532,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3475,Z7347,Z3475,Z3475⟩,(R Z4887 u48 48)⟩,⟨⟨Z1182,(R (R (R Z5767 u42 42) u45 45) u127 127),Z1182,Z1182⟩,⟨(R u57 Z2512 57),(R (R Z6749 u68 68) u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3732,(R Z7608 u108 108),Z3732,Z3732⟩,(R Z5292 u48 48)⟩⟩,⟨⟨⟨Z387,(R Z5432 u38 38),Z387,Z387⟩,⟨(R u87 Z1584 87),(R Z6026 u68 68),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R u57 Z2939 57),Z6926,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4397⟩,⟨⟨(R u7 Z710 7),(R Z5549 u42 42),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u107 Z1805 107),Z6398,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7159 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4801⟩,⟨⟨Z1032,(R Z5666 u42 42),Z1032,Z1032⟩,⟨(R (R (R Z2105 u42 42) u43 43) u45 45),Z6610,(R (R (R Z2105 u42 42) u43 43) u45 45),(R (R (R Z2105 u42 42) u43 43) u45 45)⟩,⟨Z3528,(R Z7421 u52 52),Z3528,Z3528⟩,(R (R Z5198 u42 42) u90 90)⟩,⟨⟨(R u121 Z1277 121),(R (R Z5818 u45 45) u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2589,(R Z6795 u68 68),Z2589,Z2589⟩,⟨Z3803,(R Z7682 u108 108),Z3803,Z3803⟩,(R (R Z5320 u48 48) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25712 ok25712)
