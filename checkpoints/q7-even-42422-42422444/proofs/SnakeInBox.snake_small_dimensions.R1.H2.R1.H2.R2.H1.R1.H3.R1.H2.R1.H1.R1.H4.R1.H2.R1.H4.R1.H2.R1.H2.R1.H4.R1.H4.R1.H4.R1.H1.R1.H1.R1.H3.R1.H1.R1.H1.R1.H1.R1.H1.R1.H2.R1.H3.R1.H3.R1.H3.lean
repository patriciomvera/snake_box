import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s34357 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211609) (lf 57349) (lf 57349)) (node (lf 123705863938193) (lf 105565196386356) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235342531) (lf 8412697187890150195264) (lf 15235342531) (lf 15235342531)) (node (lf 130857723052202) (lf 855785094202769428) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 106507) (lf 3408255) (lf 106507) (lf 106507)) (node (lf 11745468587) (lf 126459138850916) (lf 11745468587) (lf 11745468587)) (node (lf 1495239061920104460) (lf 9150666047623862812768) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023651) (lf 8191210140623480274976) (lf 2023651) (lf 2023651))) (node (node (lf 10805715081) (lf 1080949679992307723) (lf 10805715081) (lf 10805715081)) (node (lf 16174686381) (lf 8855392013067104190508) (lf 16174686381) (lf 16174686381)) (node (lf 6376022039) (lf 134700912476192) (lf 6376022039) (lf 6376022039)) (node (lf 3252619) (lf 1071978769453793374) (lf 3252619) (lf 3252619))) (node (node (lf 8043492070650799079562) (lf 1144019867797536832) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685107357) (lf 1026926274868150326) (lf 12685107357) (lf 12685107357)) (node (lf 123709958062240) (lf 6493920523659648335884) (lf 123709958062240) (lf 123709958062240)) (lf 3440941))) (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 15301640246) (lf 11476983971) (lf 11476983971)) (node (lf 14295867589) (lf 8265096220299510841420) (lf 14295867589) (lf 14295867589)) (node (lf 69826572574799) (lf 101165136740374) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112710479126669) (lf 1105974) (lf 112710479126669) (lf 112710479126669)) (node (lf 11611234445) (lf 8855247889082935050268) (lf 11611234445) (lf 11611234445)) (node (lf 7449747535) (lf 1103478674856214536) (lf 7449747535) (lf 7449747535)) (node (lf 2023543) (lf 1071957877524906022) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 837768490630152203) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 1144013269854765108) (lf 12148170915) (lf 12148170915)) (node (lf 1794139) (lf 134702523875376) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 891820483728162884) (lf 3244301) (lf 3244301))) (node (node (lf 86322065875085) (lf 1008926172627337306) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823216705591) (lf 1026940568519524406) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859779) (lf 6272586616372495335436) (lf 1859779) (lf 1859779)) (lf 3359031))) (node (node (node (lf 4630585349) (lf 3244399) (lf 4630585349) (lf 4630585349)) (node (lf 15369412781) (lf 123158187999296) (lf 15369412781) (lf 15369412781)) (node (lf 14564253893) (lf 8855446078252865290324) (lf 14564253893) (lf 14564253893)) (node (lf 17114718383) (lf 6125039693076896153626) (lf 17114718383) (lf 17114718383))) (node (node (lf 647199) (lf 14630871130) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 9371810766343270563868) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502292496) (lf 1103486371706159116) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 13872496543863466164312) (lf 1071957878195994672) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 117108525670533) (lf 105562444922934) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759956) (lf 8265096207105371308084) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1826911) (lf 104461457031230) (lf 1826911) (lf 1826911)) (lf 3162391)) (node (node (lf 2080595991) (lf 1080990363735162982) (lf 2080595991) (lf 2080595991)) (node (lf 1144019321196232862) (lf 1144046255204073526) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 108203214782563847118798918) (lf 882806691430170636) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522881))) (node (node (node (lf 188423) (lf 3424633) (lf 188423) (lf 188423)) (node (lf 1368201) (lf 125358553464916) (lf 1368201) (lf 1368201)) (node (lf 120410416455883) (lf 8486529214475047567450) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507124990128) (lf 909811792493494298) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1695919) (lf 16644137080) (lf 1695919) (lf 1695919)) (node (lf 35737416622125) (lf 7822230229749414133804) (lf 35737416622125) (lf 35737416622125)) (node (lf 48933972254741) (lf 134702523662358) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884563640414) (lf 909834889216999492) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 50031738724379) (lf 918836583665713163) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629402) (lf 8855464075059188760628) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1008928926708908190) (lf 828753600028393480) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3178785)) (node (node (lf 8191210140627843104918) (lf 126454307012636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 869299194305118384) (lf 8486529196882861523002) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 66527500755045) (lf 5903633724897170210836) (lf 66527500755045) (lf 66527500755045)) (lf 3490125)))) (node (node (node (node (lf 548869) (lf 3440987) (lf 548869) (lf 548869)) (node (lf 1008894837821505680) (lf 123157382692916) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1613893) (lf 9371927879724791709760) (lf 1613893) (lf 1613893)) (node (lf 1941733) (lf 999900282278887444) (lf 1941733) (lf 1941733))) (node (node (lf 1155211) (lf 3539327) (lf 1155211) (lf 1155211)) (node (lf 12550758563) (lf 131956831289446) (lf 12550758563) (lf 12550758563)) (node (lf 112713566560397) (lf 9150621013826612281444) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 999887085186564128) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 94561624227851) (lf 1204243) (lf 1204243)) (node (lf 12953460881) (lf 8486529189186280128556) (lf 12953460881) (lf 12953460881)) (node (lf 12618104422856315781142) (lf 1103478676869480486) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 3449251) (lf 7969885257028256448574) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 1117004865827602443) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 1144019866924613686) (lf 12685058221) (lf 12685058221)) (node (lf 1859683) (lf 7305577262904345001996) (lf 1859683) (lf 1859683)) (lf 3178801))) (node (node (node (lf 1335431) (lf 3457381) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 17046683702) (lf 15235113123) (lf 15235113123)) (node (lf 14295801989) (lf 9371954907919625748556) (lf 14295801989) (lf 14295801989)) (node (lf 110621361578709332299202606) (lf 1071957876451164182) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 112711552835717) (lf 12482723851) (lf 112711552835717) (lf 112711552835717)) (node (lf 15906250925) (lf 981870486713974812) (lf 15906250925) (lf 15906250925)) (node (lf 6375989319) (lf 134699301863432) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 999890383721447462) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 981883680853491723) (lf 1220629) (lf 1220629)) (node (lf 837768498751226002) (lf 8855274923874838855732) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1558297154224209946) (lf 134701986218032) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162383) (lf 999910174930747466) (lf 3162383) (lf 3162383))) (node (node (lf 103914654638221) (lf 1144034161448697946) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691405487) (lf 1026943867054456886) (lf 106115691405487) (lf 106115691405487)) (node (lf 1603345245998456930) (lf 7969687071156861091852) (lf 1603345245998456930) (lf 1603345245998456930)) (lf 3391803))) (node (node (node (lf 9463472261) (lf 3408241) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 136352327729216) (lf 1368103) (lf 1368103)) (node (lf 14497136836) (lf 9150611997831264501844) (lf 14497136836) (lf 14497136836)) (node (lf 1974385) (lf 828753601236353050) (lf 1974385) (lf 1974385))) (node (node (lf 1187975) (lf 15301640199) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 8486484144393913319452) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 1103464382010146836) (lf 1728595) (lf 1728595)) (node (lf 136905708437720) (lf 999895880608383024) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 954848892909928580) (lf 119856096297014) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437260579116744491030) (lf 9150539922645040398388) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510338079) (lf 1103512763877933126) (lf 6510338079) (lf 6510338079)) (lf 3293463)) (node (node (lf 6375596055) (lf 1144046255204073483) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028256) (lf 8265006138411358617658) (lf 175926223028256) (lf 175926223028256)) (node (lf 127008828350631) (lf 972878683977744396) (lf 127008828350631) (lf 127008828350631)) (lf 3227973))) (node (node (node (lf 1237127) (lf 3539321) (lf 1237127) (lf 1237127)) (node (lf 1515697) (lf 139652204838996) (lf 1515697) (lf 1515697)) (node (lf 14698520779) (lf 8855473103149164445786) (lf 14698520779) (lf 14698520779)) (node (lf 958515) (lf 999883786651680794) (lf 958515) (lf 958515))) (node (node (lf 2214731789) (lf 810733698323546123) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 837764092583657516) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544308436063486509076) (lf 765696606900404250) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 140204310388927) (lf 108864000032838) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 85232590957989897410068490) (lf 1026922978950807610) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276715) (lf 9150666023434607001652) (lf 105015911276715) (lf 105015911276715)) (node (lf 1144036915530023070) (lf 7969849198544423469064) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3326241)) (node (node (lf 53330676293663) (lf 98967589650476) (lf 53330676293663) (lf 53330676293663)) (node (lf 869298094524989600) (lf 8855473085556978401338) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1621361844068098150) (lf 6272586620770541846548) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3260753)))) (node (node (node (node (lf 548875) (lf 3162463) (lf 548875) (lf 548875)) (node (lf 1008911880453062800) (lf 136351522422836) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 11953868503918561476612) (lf 9150611986836148224064) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16175177933) (lf 6125012669280108625942) (lf 16175177933) (lf 16175177933))) (node (node (lf 1155085) (lf 10469212171) (lf 1155085) (lf 1155085)) (node (lf 1351106279510458380) (lf 139654083887216) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 112713499443340) (lf 9372063007504822370404) (lf 112713499443340) (lf 112713499443340)) (node (lf 991349) (lf 855785095410728998) (lf 991349) (lf 991349))) (node (node (lf 3422740499) (lf 954857684640038923) (lf 3422740499) (lf 3422740499)) (node (lf 8855301943827497320592) (lf 9372026947921477763116) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8120967257) (lf 1103489671985922086) (lf 8120967257) (lf 8120967257)) (node (lf 3178761) (lf 972881979022901310) (lf 3178761) (lf 3178761))) (node (node (lf 18143888187405) (lf 1008922871206674443) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 1080976068271767606) (lf 1564735) (lf 1564735)) (node (lf 6913024035) (lf 8191020978444014092300) (lf 6913024035) (lf 6913024035)) (lf 3309873))) (node (node (node (lf 1597579) (lf 3424615) (lf 1597579) (lf 1597579)) (node (lf 15369347235) (lf 123157785346106) (lf 15369347235) (lf 15369347235)) (node (lf 8412670172895966150788) (lf 8855473095452583051340) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175194287) (lf 855766399552307222) (lf 16175194287) (lf 16175194287))) (node (node (lf 7527046280383705464964) (lf 12886040640) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 7084387479601361141788) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966972619) (lf 1103463281961631756) (lf 14966972619) (lf 14966972619)) (node (lf 974951) (lf 7969849217236121141290) (lf 974951) (lf 974951))) (node (node (lf 46732801187861) (lf 1026919677798285323) (lf 46732801187861) (lf 46732801187861)) (node (lf 169332575739924) (lf 8412580087702768582708) (lf 169332575739924) (lf 169332575739924)) (node (lf 122610245066907) (lf 1103512762401538096) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 1071978764487606352) (lf 3293455) (lf 3293455))) (node (node (lf 846764701413228684) (lf 1117015860944044043) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 140200686117023) (lf 1035953265466703926) (lf 140200686117023) (lf 140200686117023)) (node (lf 15906676933) (lf 720652913172807692) (lf 15906676933) (lf 15906676933)) (lf 3522875))) (node (node (node (lf 10000375941) (lf 3539313) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 123158993305676) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14497136776) (lf 9371981933915436531796) (lf 14497136776) (lf 14497136776)) (node (lf 62129454063665) (lf 828759098794573850) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1302667) (lf 15436144742) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 8486529180390187106332) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 1103478675661520916) (lf 14698586323) (lf 14698586323)) (node (lf 136905573990584) (lf 8781650074967428808752) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 954862087519248516) (lf 125353654517814) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12953526453) (lf 8855419039062914973748) (lf 12953526453) (lf 12953526453)) (node (lf 123710025195727) (lf 16442523728) (lf 123710025195727) (lf 123710025195727)) (lf 3277083)) (node (node (lf 12819112095) (lf 98966515908636) (lf 12819112095) (lf 12819112095)) (node (lf 106115691421873) (lf 9150449853951027707962) (lf 106115691421873) (lf 106115691421873)) (node (lf 135805189808295) (lf 8191210129628363997196) (lf 135805189808295) (lf 135805189808295)) (lf 3211591))) (node (node (node (lf 1188959098322862084) (lf 3391869) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 101166882275464) (lf 131956025983066) (lf 101166882275464) (lf 101166882275464)) (node (lf 14698504387) (lf 9372063002007264231514) (lf 14698504387) (lf 14698504387)) (node (lf 811091) (lf 855785095008075808) (lf 811091) (lf 811091))) (node (node (lf 3288473609) (lf 864776894657298443) (lf 3288473609) (lf 3288473609)) (node (lf 11216124835161333661712) (lf 1008900880973873196) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1098997070630109380) (lf 84670247731226) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140204243271870) (lf 118759604551760) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 102814874558611) (lf 1116994970222805003) (lf 102814874558611) (lf 102814874558611)) (node (lf 855787295844221098) (lf 1008908577555300406) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332689952801) (lf 999873890375827464) (lf 53332689952801) (lf 53332689952801)) (lf 3309863)) (node (node (lf 10625612834976808796176) (lf 119858310889516) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 6644342851) (lf 9372026955618059157562) (lf 6644342851) (lf 6644342851)) (node (lf 15906660555) (lf 828750302298767380) (lf 15906660555) (lf 15906660555)) (lf 3391829)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 13690830902) (lf 1368227) (lf 1368227)) (node (lf 14295802051) (lf 9371981922920320254016) (lf 14295802051) (lf 14295802051)) (node (lf 15906480301) (lf 828750302432985110) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017446539126980612) (lf 12080021511) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 164929965760524) (lf 8043591149838238384156) (lf 164929965760524) (lf 164929965760524)) (node (lf 1695823) (lf 9372063014101892137072) (lf 1695823) (lf 1695823)) (node (lf 2040053) (lf 101166210482214) (lf 2040053) (lf 2040053))) (node (node (lf 12013707411) (lf 1116987273641295883) (lf 12013707411) (lf 12013707411)) (node (lf 3557187619) (lf 981883680853508148) (lf 3557187619) (lf 3557187619)) (node (lf 136904298930389) (lf 134701315325990) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293449) (lf 972881980096708670) (lf 3293449) (lf 3293449))) (node (node (lf 1279039888305586188) (lf 1117009265149542484) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356211743) (lf 1080980466318344246) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369789603) (lf 7231799293808627335180) (lf 15369789603) (lf 15369789603)) (lf 3424565))) (node (node (node (lf 7158066364012550996100) (lf 3228009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1876141) (lf 139650460008506) (lf 1876141) (lf 1876141)) (node (lf 13893165251) (lf 9372062994310682837068) (lf 13893165251) (lf 13893165251)) (node (lf 17114718439) (lf 909809593470238742) (lf 17114718439) (lf 17114718439))) (node (node (lf 647185) (lf 14227767307) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 8043645193033766928412) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 1103473177566429196) (lf 16040845519) (lf 16040845519)) (node (lf 16712130791) (lf 855785096081817648) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516339626131) (lf 1116991671687872523) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170901) (lf 8043699249423435006004) (lf 12148170901) (lf 12148170901)) (node (lf 122060489244826) (lf 134704671424600) (lf 122060489244826) (lf 122060489244826)) (lf 3227925)) (node (node (lf 2214846491) (lf 1080989262411497483) (lf 2214846491) (lf 2214846491)) (node (lf 1144019871287689390) (lf 1080990361923141686) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 61029942616103) (lf 765688907835981836) (lf 61029942616103) (lf 61029942616103)) (lf 3408193))) (node (node (node (lf 13221666949) (lf 3506547) (lf 13221666949) (lf 13221666949)) (node (lf 15503581351) (lf 136353133035596) (lf 15503581351) (lf 15503581351)) (node (lf 50032947060803) (lf 8412724223781565628506) (lf 50032947060803) (lf 50032947060803)) (node (lf 1657386792259289136) (lf 855785094605422618) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1433735) (lf 16107044875) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 9150620974244193681436) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 134700107169812) (lf 14698569875) (lf 14698569875)) (node (lf 1941693) (lf 104465953325118) (lf 1941693) (lf 1941693))) (node (node (lf 86871553228934) (lf 139647037456438) (lf 86871553228934) (lf 86871553228934)) (node (lf 136352328261812) (lf 8486511179185817124916) (lf 136352328261812) (lf 136352328261812)) (node (lf 140202833862815) (lf 134706147213416) (lf 140202833862815) (lf 140202833862815)) (lf 3440925)) (node (node (lf 14966579355) (lf 116558702215196) (lf 14966579355) (lf 14966579355)) (node (lf 106115691323553) (lf 8486484160886587736122) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108012517094375590) (lf 999876089399083020) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3195211))) (node (node (node (lf 145136608681990) (lf 3506557) (lf 145136608681990) (lf 145136608681990)) (node (lf 10994466657705893576714) (lf 126458870415456) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388921869) (lf 9371972933313251541088) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023669) (lf 999900283084193824) (lf 2023669) (lf 2023669))) (node (node (lf 5436219409) (lf 981870486713761803) (lf 5436219409) (lf 5436219409)) (node (lf 16174686383) (lf 9371810775139363586092) (lf 16174686383) (lf 16174686383)) (node (lf 1098997070629994644) (lf 134702523744288) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3162371) (lf 999917876880851032) (lf 3162371) (lf 3162371))) (node (node (lf 120407194820755) (lf 954868679756480523) (lf 120407194820755) (lf 120407194820755)) (node (lf 855786745484361882) (lf 1116994970222805046) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1585320401457250336) (lf 5682263784414951669772) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244331)) (node (node (lf 106113677910173) (lf 136350985551916) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161584323) (lf 8486457142587358347328) (lf 14161584323) (lf 14161584323)) (node (lf 16040681643) (lf 828755799856988180) (lf 16040681643) (lf 16040681643)) (lf 3539285))))) (node (node (node (node (node (lf 90117) (lf 3227993) (lf 90117) (lf 90117)) (node (lf 123708011454621) (lf 112162266251316) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161633475) (lf 8486484164185122619456) (lf 14161633475) (lf 14161633475)) (node (lf 129757540335786) (lf 891813891221798932) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 221195) (lf 3441023) (lf 221195) (lf 221195)) (node (lf 11611234467) (lf 131956697071716) (lf 11611234467) (lf 11611234467)) (node (lf 1495237412451287052) (lf 9372026976508780085344) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023635) (lf 855771897110446112) (lf 2023635) (lf 2023635))) (node (node (lf 11879456905) (lf 1116978477548142603) (lf 11879456905) (lf 11879456905)) (node (lf 106114751766673) (lf 8412697176895033917484) (lf 106114751766673) (lf 106114751766673)) (node (lf 5570617367) (lf 999887086058979360) (lf 5570617367) (lf 5570617367)) (node (lf 3260675) (lf 130854232637544) (lf 3260675) (lf 3260675))) (node (node (lf 8043618172539944263818) (lf 954875280517398604) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953559221) (lf 1035933474257109046) (lf 12953559221) (lf 12953559221)) (node (lf 15101313184) (lf 828743704692031500) (lf 15101313184) (lf 15101313184)) (lf 3457325))) (node (node (node (lf 1597573) (lf 3375461) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 15435874358) (lf 12013854883) (lf 12013854883)) (node (lf 15369609413) (lf 8412670172889455689804) (lf 15369609413) (lf 15369609413)) (node (lf 69826572574767) (lf 972878684648833046) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112711552868493) (lf 442379) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460059277) (lf 837755296490635292) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302214727) (lf 134702523547656) (lf 5302214727) (lf 5302214727)) (node (lf 8523817079) (lf 7969849215037097885734) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013756563) (lf 864790088797028363) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 7084387492795500675124) (lf 12148170899) (lf 12148170899)) (node (lf 52232909840411) (lf 1103486374122078256) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 909835981749305414) (lf 3260685) (lf 3260685))) (node (node (lf 103914386186381) (lf 1080983764853276679) (lf 103914386186381) (lf 103914386186381)) (node (lf 69823216705567) (lf 1035947767908483126) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859747) (lf 828747003226963980) (lf 1859747) (lf 1859747)) (lf 3408183))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 15369347205) (lf 125357211287616) (lf 15369347205) (lf 15369347205)) (node (lf 13356277897) (lf 9371954912317672259668) (lf 13356277897) (lf 13356277897)) (node (lf 140203773452495) (lf 6272613645666841002010) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 647215) (lf 15033491552) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 8412670146501176623132) (lf 4228243495) (lf 4228243495)) (node (lf 12396716465226540220432) (lf 76973666336780) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1693419988264583272) (lf 7969849220534656024624) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 117110136348821) (lf 112159514787894) (lf 117110136348821) (lf 117110136348821)) (node (lf 30239992635415) (lf 8412670159695316156468) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510338139) (lf 134702925938750) (lf 6510338139) (lf 6510338139)) (lf 3211543)) (node (node (lf 4228112411) (lf 1117019160754192486) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 1144050653250650166) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798886) (lf 891813890684928012) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3547567))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (node (lf 12416589991) (lf 126458065109076) (lf 12416589991) (lf 12416589991)) (node (lf 13893214411) (lf 8855464095949909688410) (lf 13893214411) (lf 13893214411)) (node (lf 16175186096) (lf 8781559990880253329434) (lf 16175186096) (lf 16175186096))) (node (node (lf 7600842271574581133446) (lf 17046757502) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62126769446959) (lf 8043591158634331406380) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544308436063486623812) (lf 82471224475670) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1720444884563640382) (lf 107764488208452) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 85231410240267290920763402) (lf 918836587893719098) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814563866) (lf 8855473082258443518004) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1144037465621479582) (lf 855785093397463048) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3211553)) (node (node (lf 1318945) (lf 131951865233436) (lf 1318945) (lf 1318945)) (node (lf 869299194305118368) (lf 8855464078357723643962) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66528037642343) (lf 828744804740546580) (lf 66528037642343) (lf 66528037642343)) (lf 3178833)))) (node (node (node (node (lf 155655) (lf 3473755) (lf 155655) (lf 155655)) (node (lf 1008911880453079196) (lf 125356405981236) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 55531042021443) (lf 9371954901322555981888) (lf 55531042021443) (lf 55531042021443)) (node (lf 1941709) (lf 101165002719252) (lf 1941709) (lf 1941709))) (node (node (lf 1269899) (lf 1105931) (lf 1269899) (lf 1269899)) (node (lf 6862972516324592599178) (lf 136354877866086) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886871693) (lf 9371981942711529554020) (lf 130305886871693) (lf 130305886871693)) (node (lf 1728691) (lf 8781650066171335786528) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 837764092583575563) (lf 1543675923) (lf 1543675923)) (node (lf 16174817457) (lf 9150611975841031946284) (lf 16174817457) (lf 16174817457)) (node (lf 1777753) (lf 101166210785318) (lf 1777753) (lf 1777753)) (node (lf 3482023) (lf 8191246185913173721150) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236565) (lf 1117004867103031372) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685058205) (lf 954875276826345526) (lf 12685058205) (lf 12685058205)) (node (lf 6913040483) (lf 7453151215494289850380) (lf 6913040483) (lf 6913040483)) (lf 3211569))) (node (node (node (lf 1597575) (lf 3506533) (lf 1597575) (lf 1597575)) (node (lf 1417379) (lf 105565599039546) (lf 1417379) (lf 1417379)) (node (lf 15369543813) (lf 8486529206778466173004) (lf 15369543813) (lf 15369543813)) (node (lf 16175194343) (lf 7305766419586253045782) (lf 16175194343) (lf 16175194343))) (node (node (lf 112711552966797) (lf 12483387450) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915728511117) (lf 1035913683047727132) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731143) (lf 134699302060040) (lf 7449731143) (lf 7449731143)) (node (lf 8523800679) (lf 8781650069469870669862) (lf 8523800679) (lf 8523800679))) (node (node (lf 46731190509587) (lf 1008905279020367879) (lf 46731190509587) (lf 46731190509587)) (node (lf 1482805) (lf 9371783757939645825076) (lf 1482805) (lf 1482805)) (node (lf 1558295504352788506) (lf 1103500667773452336) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211535) (lf 118754235842640) (lf 3211535) (lf 3211535))) (node (node (lf 103914386137229) (lf 1026943867054456843) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691405471) (lf 1035951066443415606) (lf 106115691405471) (lf 106115691405471)) (node (lf 1603345245797105732) (lf 6272613637970259607564) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3440955))) (node (node (node (lf 10000343173) (lf 3441009) (lf 10000343173) (lf 10000343173)) (node (lf 56628540137507) (lf 139650862661696) (lf 56628540137507) (lf 56628540137507)) (node (lf 118760544960648) (lf 9371972926716181774420) (lf 118760544960648) (lf 118760544960648)) (node (lf 62129856913489) (lf 7969741122048971030554) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302673) (lf 15301927012) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 8855419025868775440412) (lf 11879702695) (lf 11879702695)) (node (lf 696403) (lf 1103469879568367636) (lf 696403) (lf 696403)) (node (lf 136905708437688) (lf 972874283515314224) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 954862087519248530) (lf 123151745204235) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11437512784544503578662) (lf 8265123228703135580212) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8523604059) (lf 111058526797898) (lf 8523604059) (lf 8523604059)) (lf 3162395)) (node (node (lf 6375858207) (lf 1144046256076603504) (lf 6375858207) (lf 6375858207)) (node (lf 1441187619047604256) (lf 8412580091001303466042) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135805726941383) (lf 999900281742016524) (lf 135805726941383) (lf 135805726941383)) (lf 3260741))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 1450121) (lf 123159932829786) (lf 1450121) (lf 1450121)) (node (lf 120410416439491) (lf 9150621008329054142554) (lf 120410416439491) (lf 120410416439491)) (node (lf 974947) (lf 828753601639006240) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 810733704162213916) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795126800) (lf 864785690750533676) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311307530389) (lf 1103475377529241626) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204310257855) (lf 1071965575314260038) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 87421711769747) (lf 1080966172666970119) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911276699) (lf 9372026952319524274228) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843297) (lf 8191210127429340741640) (lf 1843297) (lf 1843297)) (lf 3162407)) (node (node (lf 35736342732817) (lf 11543167020) (lf 35736342732817) (lf 35736342732817)) (node (lf 1597507) (lf 9150620990736868098106) (lf 1597507) (lf 1597507)) (node (lf 1621361844068098148) (lf 828747003763834900) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3293521)))) (node (node (node (node (lf 286739) (lf 3244383) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 139650057355316) (lf 1335331) (lf 1335331)) (node (lf 11953940561512599404548) (lf 9371972915721065496640) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175177901) (lf 828747003898052630) (lf 16175177901) (lf 16175177901))) (node (node (lf 42334217805837) (lf 10470121500) (lf 42334217805837) (lf 42334217805837)) (node (lf 164929965760554) (lf 139654620758136) (lf 164929965760554) (lf 164929965760554)) (node (lf 129756131049612) (lf 9150666050922397696102) (lf 129756131049612) (lf 129756131049612)) (node (lf 958565) (lf 882806693175001126) (lf 958565) (lf 958565))) (node (node (lf 5570224147) (lf 1008900880973791243) (lf 5570224147) (lf 5570224147)) (node (lf 1466419) (lf 9372062976718496792620) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 1103490771497566246) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211529) (lf 999903577189777470) (lf 3211529) (lf 3211529))) (node (node (lf 1279039888305635348) (lf 1008922874092453972) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35738356244535) (lf 1117004865827602486) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023779) (lf 666609717644263436) (lf 15504023779) (lf 15504023779)) (lf 3326257))) (node (node (node (lf 1335443) (lf 3457383) (lf 1335443) (lf 1335443)) (node (lf 15369412771) (lf 125356808634426) (lf 15369412771) (lf 15369412771)) (node (lf 1630279) (lf 9150621000632472748108) (lf 1630279) (lf 1630279)) (node (lf 140203907735783) (lf 7453367393773962166294) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7527046286980976582794) (lf 13690830859) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1433647) (lf 8043618171436002656284) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 1103464381473275916) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 855777394668585002) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801122309) (lf 1035926877187244039) (lf 46732801122309) (lf 46732801122309)) (node (lf 12416622771) (lf 8486367063997741006900) (lf 12416622771) (lf 12416622771)) (node (lf 122610245001371) (lf 134702926594110) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 1071975465952804952) (lf 3326223) (lf 3326223))) (node (node (lf 846763051944411276) (lf 1117015862219309152) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 140200551866543) (lf 1080989262411497526) (lf 140200551866543) (lf 140200551866543)) (node (lf 1099008066820260036) (lf 828753600296828940) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3309887))) (node (node (node (lf 1155205) (lf 3359091) (lf 1155205) (lf 1155205)) (node (lf 10847144912193109417990) (lf 125358016593996) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14497120392) (lf 9150666041026793046100) (lf 14497120392) (lf 14497120392)) (node (lf 1657386792662138960) (lf 7453277323980437848090) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1433739) (lf 15435874315) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 8855464061865049227292) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 134702523645972) (lf 14295916739) (lf 14295916739)) (node (lf 3113076) (lf 882809992917844030) (lf 3113076) (lf 3113076))) (node (node (lf 3691241495) (lf 126453166161974) (lf 3691241495) (lf 3691241495)) (node (lf 136902151184565) (lf 9150566944242804670516) (lf 136902151184565) (lf 136902151184565)) (node (lf 140202833862875) (lf 130849736343632) (lf 140202833862875) (lf 140202833862875)) (lf 3326235)) (node (node (lf 14966595743) (lf 10469425180) (lf 14966595743) (lf 14966595743)) (node (lf 106115691421857) (lf 8265096210403906191418) (lf 106115691421857) (lf 106115691421857)) (node (lf 1108016365720846534) (lf 855760901994168332) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3227975))) (node (node (node (lf 1188959098322862084) (lf 3416479) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1400875) (lf 136354072559706) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 8486529217773582450784) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811059) (lf 891813892027105312) (lf 811059) (lf 811059))) (node (node (lf 5435957257) (lf 918820090991050763) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783085) (lf 1144008871808253996) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098997070630109332) (lf 134700510019610) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 140204243140798) (lf 122058139484240) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 120407060603027) (lf 1144016568389681163) (lf 120407060603027) (lf 120407060603027)) (node (lf 855787295844221082) (lf 1026922976333217846) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332287299617) (lf 972852293282758664) (lf 53332287299617) (lf 53332287299617)) (lf 3326247)) (node (node (lf 10625756950164884652048) (lf 123156845821996) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5033746499) (lf 9372062984415078187066) (lf 5033746499) (lf 5033746499)) (node (lf 15906660523) (lf 7010483405318030360596) (lf 15906660523) (lf 15906660523)) (lf 3424597)))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 14227767350) (lf 1400995) (lf 1400995)) (node (lf 15369543875) (lf 9150666030031676768320) (lf 15369543875) (lf 15369543875)) (node (lf 1957999) (lf 828753600967917590) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017453136398098442) (lf 12080701492) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879686315) (lf 8264952078723155656732) (lf 11879686315) (lf 11879686315)) (node (lf 5436465227) (lf 1103458883646619656) (lf 5436465227) (lf 5436465227)) (node (lf 2007269) (lf 972878685722574886) (lf 2007269) (lf 2007269))) (node (node (lf 14161191059) (lf 1116987274916986924) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 1008905279020384308) (lf 3959873587) (lf 3959873587)) (node (lf 16711885013) (lf 1103512761730449446) (lf 16711885013) (lf 16711885013)) (node (lf 3326217) (lf 999903577860980798) (lf 3326217) (lf 3326217))) (node (node (lf 88521223397525) (lf 1144030862041055243) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823350956087) (lf 1117009263874179126) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892579) (lf 7453160222693544607756) (lf 1892579) (lf 1892579)) (lf 3473717))) (node (node (node (lf 1089541) (lf 3309929) (lf 1089541) (lf 1089541)) (node (lf 1482885) (lf 112163071557696) (lf 1482885) (lf 1482885)) (node (lf 15503777987) (lf 9150566961834990714964) (lf 15503777987) (lf 15503777987)) (node (lf 16040911055) (lf 999881586957221910) (lf 16040911055) (lf 16040911055))) (node (node (lf 385035) (lf 14228217940) (lf 385035) (lf 385035)) (node (lf 7449485359) (lf 8486367050803601473564) (lf 7449485359) (lf 7449485359)) (node (lf 1071978770998051014) (lf 1103475376589717516) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17114783975) (lf 101166881570864) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108525670547) (lf 1144013269854748683) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916265447573) (lf 8412634130898297126964) (lf 103916265447573) (lf 103916265447573)) (node (lf 122060489179290) (lf 134705074077790) (lf 122060489179290) (lf 122060489179290)) (lf 3277077)) (node (node (lf 2214846487) (lf 1117018059967332363) (lf 2214846487) (lf 2214846487)) (node (lf 1144019871287689374) (lf 1117019159478976566) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 57731273252903) (lf 8781415867995595816972) (lf 57731273252903) (lf 57731273252903)) (lf 3440961))) (node (node (node (lf 1613957) (lf 3252619) (lf 1613957) (lf 1613957)) (node (lf 1035923583015338118) (lf 139651667968076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99739700883462732043010058) (lf 8486511200076538052698) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192107185) (lf 8191210137324945391642) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1695879) (lf 16107266160) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 9371981903129110954012) (lf 16040583343) (lf 16040583343)) (node (lf 981901281160872082) (lf 134700107366420) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16376496316) (lf 972881985465417790) (lf 16376496316) (lf 16376496316))) (node (node (lf 10134634630) (lf 139647305891894) (lf 10134634630) (lf 10134634630)) (node (lf 1531963) (lf 8855446060660679245876) (lf 1531963) (lf 1531963)) (node (lf 140202699612367) (lf 5460866824533992112136) (lf 140202699612367) (lf 140202699612367)) (lf 3473693)) (node (node (lf 12819095703) (lf 119857237147676) (lf 12819095703) (lf 12819095703)) (node (lf 106115557171361) (lf 8412724206189379584058) (lf 106115557171361) (lf 106115557171361)) (node (lf 1108016365720617126) (lf 972854492306014220) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3244363))) (node (node (node (lf 1122437) (lf 3539325) (lf 1122437) (lf 1122437)) (node (lf 10994520702001000833034) (lf 131956428636256) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 42336231399437) (lf 8855473106447699329120) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 101165808025632) (lf 2007267) (lf 2007267))) (node (node (lf 9731940489) (lf 1008892084880637963) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607919) (lf 8043735273822407524396) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376071239) (lf 855771897982861344) (lf 6376071239) (lf 6376071239)) (node (lf 3187075) (lf 118759604682840) (lf 3187075) (lf 3187075))) (node (node (lf 120409073901723) (lf 1008911876090232843) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953559227) (lf 954868679756480566) (lf 12953559227) (lf 12953559227)) (node (lf 1585320401054597152) (lf 5903624713299868942348) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3309867)) (node (node (lf 123705863954589) (lf 139649520484396) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235326147) (lf 8855392024062220468288) (lf 15235326147) (lf 15235326147)) (node (lf 15235375275) (lf 8191120062033862934548) (lf 15235375275) (lf 15235375275)) (lf 3359063))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 155653) (lf 155653)) (node (lf 123708011454609) (lf 116560312827956) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235375299) (lf 8855419045659984740416) (lf 15235375299) (lf 15235375299)) (node (lf 130857051963562) (lf 909828289731313684) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 352267) (lf 3473791) (lf 352267) (lf 352267)) (node (lf 12550774955) (lf 136354743648356) (lf 12550774955) (lf 12550774955)) (node (lf 1495239061920055308) (lf 9372063005305799114848) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023603) (lf 882793494874718240) (lf 2023603) (lf 2023603))) (node (node (lf 11879587985) (lf 1116978478823964700) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607917) (lf 8855419034664868462636) (lf 132504104607917) (lf 132504104607917)) (node (lf 6375923735) (lf 87968782811168) (lf 6375923735) (lf 6375923735)) (node (lf 3318163) (lf 8191237178713918963774) (lf 3318163) (lf 3318163))) (node (node (lf 8043618171440365453450) (lf 1008918476045942860) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559213) (lf 1080969471201902646) (lf 12953559213) (lf 12953559213)) (node (lf 123709958062240) (lf 7010429357724455305228) (lf 123709958062240) (lf 123709958062240)) (lf 3506477))) (node (node (node (lf 1138823) (lf 3391845) (lf 1138823) (lf 1138823)) (node (lf 15235080355) (lf 16107044918) (lf 15235080355) (lf 15235080355)) (node (lf 13758931077) (lf 9150539935839179931724) (lf 13758931077) (lf 13758931077)) (node (lf 13503521126143398363182) (lf 999900282413105174) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 95118293049477) (lf 1138742) (lf 95118293049477) (lf 95118293049477)) (node (lf 12685025453) (lf 864776894657511452) (lf 12685025453) (lf 12685025453)) (node (lf 6375989323) (lf 1103490769484300296) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 855775195645329446) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 918833285130780683) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 8043618184630142189620) (lf 12550824099) (lf 12550824099)) (node (lf 1558297154224275530) (lf 1103489672657010736) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293453) (lf 999907975907491910) (lf 3293453) (lf 3293453))) (node (node (lf 88521223348365) (lf 1117012562409111563) (lf 88521223348365) (lf 88521223348365)) (node (lf 96111964126363120197550110) (lf 1080983764853276726) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876069) (lf 7010456379322219577356) (lf 1876069) (lf 1876069)) (lf 3424567))) (node (node (node (lf 4630618117) (lf 3309935) (lf 4630618117) (lf 4630618117)) (node (lf 15369412741) (lf 126456722931776) (lf 15369412741) (lf 15369412741)) (node (lf 14564253833) (lf 8486529211176512684116) (lf 14564253833) (lf 14564253833)) (node (lf 140203773452463) (lf 828750302701420570) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 81605370723245044590002182) (lf 15033171979) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 8486457122796149047324) (lf 7449468967) (lf 7449468967)) (node (lf 12396716473473078771728) (lf 134699570298892) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1693419988264583256) (lf 855780693203468336) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 117110136283269) (lf 116557561364534) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307581975) (lf 8486457135990288580660) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701915) (lf 108859503542342) (lf 69825498701915) (lf 69825498701915)) (lf 3227927)) (node (node (lf 6375596059) (lf 1117024657037197323) (lf 6375596059) (lf 6375596059)) (node (lf 35738356162593) (lf 7822284280641524072506) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526599) (lf 909828289194442764) (lf 131407143526599) (lf 131407143526599)) (lf 3178821))) (node (node (node (lf 581639) (lf 3473785) (lf 581639) (lf 581639)) (node (lf 11879637129) (lf 131955623329876) (lf 11879637129) (lf 11879637129)) (node (lf 120410282221763) (lf 9150612001129799385178) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175169712) (lf 999883785980477466) (lf 16175169712) (lf 16175169712))) (node (node (lf 1187857) (lf 17046683659) (lf 1187857) (lf 1187857)) (node (lf 35737416605713) (lf 8412526040109193527340) (lf 35737416605713) (lf 35737416605713)) (node (lf 12544308436063486623764) (lf 134700241387542) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1720444884563509310) (lf 972886383511928902) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 85232590831888008332066826) (lf 954865381221548043) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414162721943142426) (lf 9150620987438333214772) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9371954918371161129118) (lf 891813890416492552) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3244321)) (node (node (lf 35736342749213) (lf 136349911810076) (lf 35736342749213) (lf 35736342749213)) (node (lf 869299194305052832) (lf 9150611983537613340730) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 66528037642341) (lf 675621313334919188) (lf 66528037642341) (lf 66528037642341)) (lf 3211601)))) (node (node (node (node (lf 155659) (lf 3490139) (lf 155659) (lf 155659)) (node (lf 8265006124671624773776) (lf 126455917625396) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 55531042086981) (lf 8486529200181396406336) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941677) (lf 7969849205141493235732) (lf 1941677) (lf 1941677))) (node (node (lf 1400971) (lf 9328574471) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 139653412798566) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 9150666049822886068324) (lf 130305886822541) (lf 130305886822541)) (node (lf 1108019663920054450) (lf 828755801064947750) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1812111379) (lf 864785690750451723) (lf 1812111379) (lf 1812111379)) (node (lf 16174686353) (lf 9150620983040286703660) (lf 16174686353) (lf 16174686353)) (node (lf 6510288981) (lf 134702523793446) (lf 6510288981) (lf 6510288981)) (node (lf 3514795) (lf 891817186803892286) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236557) (lf 981901273039798283) (lf 18143888236557) (lf 18143888236557)) (node (lf 12684992669) (lf 981896874993221686) (lf 12684992669) (lf 12684992669)) (node (lf 6778806307) (lf 666609716033650700) (lf 6778806307) (lf 6778806307)) (lf 3244337))) (node (node (node (lf 1204363) (lf 3539301) (lf 1204363) (lf 1204363)) (node (lf 1482915) (lf 112162668904506) (lf 1482915) (lf 1482915)) (node (lf 125908377247941) (lf 8855464088253328293964) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114734831) (lf 7969849206241004863510) (lf 17114734831) (lf 17114734831))) (node (node (lf 6346382602072256233604) (lf 12886007872) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12684992653) (lf 1080949679992520732) (lf 12684992653) (lf 12684992653)) (node (lf 7449862223) (lf 1103512759717183496) (lf 7449862223) (lf 7449862223)) (node (lf 1040503) (lf 101166478917674) (lf 1040503) (lf 1040503))) (node (node (lf 46732801122323) (lf 1008905279020367883) (lf 46732801122323) (lf 46732801122323)) (node (lf 169332575739954) (lf 8043645206227906461748) (lf 169332575739954) (lf 169332575739954)) (node (lf 12765570287405265141786) (lf 1103503966308384816) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244303) (lf 1071975465952673872) (lf 3244303) (lf 3244303))) (node (node (lf 720662262378037388) (lf 1026943869671735392) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 140200686117051) (lf 1080987063388209206) (lf 140200686117051) (lf 140200686117051)) (node (lf 1603345245998456900) (lf 828750301761896460) (lf 1603345245998456900) (lf 1603345245998456900)) (lf 3473723))) (node (node (node (lf 1122437) (lf 3457393) (lf 1122437) (lf 1122437)) (node (lf 56628540203047) (lf 116561923440716) (lf 56628540203047) (lf 56628540203047)) (node (lf 13289160840) (lf 8855473099850629562452) (lf 13289160840) (lf 13289160840)) (node (lf 62129856913457) (lf 7453250302382673575962) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1433745) (lf 15301640203) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 8412724189696705167388) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 1103473178103300116) (lf 6107603027) (lf 6107603027)) (node (lf 1121531563521802424) (lf 8781623053369664536624) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 954862087049461892) (lf 123154631229494) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437512784544503578646) (lf 8412697181293080428596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8523604047) (lf 134704670638160) (lf 8523604047) (lf 8523604047)) (lf 3195163)) (node (node (lf 10805829787) (lf 1144050654123114616) (lf 10805829787) (lf 10805829787)) (node (lf 175926222913568) (lf 8486367067296275890234) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805726941351) (lf 7231979437793722482700) (lf 135805726941351) (lf 135805726941351)) (lf 3342661))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (node (lf 1515657) (lf 125358956118106) (lf 1515657) (lf 1515657)) (node (lf 13893198019) (lf 9371981937213971415130) (lf 13893198019) (lf 13893198019)) (node (lf 974931) (lf 747685504442744864) (lf 974931) (lf 974931))) (node (node (lf 5435957261) (lf 85771235541020) (lf 5435957261) (lf 5435957261)) (node (lf 91882494649641645491191824) (lf 954857684640120876) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 117112149942421) (lf 1103478676064174106) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203773386943) (lf 111063023091786) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 102815008792731) (lf 1080966172666970123) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911211163) (lf 954865381221548086) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690018385) (lf 882780300735184904) (lf 53332690018385) (lf 53332690018385)) (lf 3211559)) (node (node (lf 53328528777233) (lf 112161729380396) (lf 53328528777233) (lf 53328528777233)) (node (lf 4765294659) (lf 9371981919621785370682) (lf 4765294659) (lf 4765294659)) (node (lf 16040960203) (lf 7010456383720266088468) (lf 16040960203) (lf 16040960203)) (lf 3342673)))) (node (node (node (node (lf 548883) (lf 3277151) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 12482723894) (lf 2886000675) (lf 2886000675)) (node (lf 11953940565911115702276) (lf 8855473088855513284672) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15906676941) (lf 693636811356061718) (lf 15906676941) (lf 15906676941))) (node (node (lf 80999653353768227677749252) (lf 11543085067) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351106279510458380) (lf 8043555121041219354652) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1062962225558880396) (lf 9372026979807314968678) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 958549) (lf 891813892429758502) (lf 958549) (lf 958549))) (node (node (lf 10134659219) (lf 1026915279751708683) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 837768490630168628) (lf 3691421747) (lf 3691421747)) (node (lf 1549304248956297300) (lf 134701315129382) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3227913) (lf 104460584615998) (lf 3227913) (lf 3227913))) (node (node (lf 1279039888305635340) (lf 1026937269984591883) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356244527) (lf 1026937269984591926) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876195) (lf 8781316788803793485836) (lf 1876195) (lf 1876195)) (lf 3375413))) (node (node (node (lf 1597587) (lf 3178857) (lf 1597587) (lf 1597587)) (node (lf 1482925) (lf 131953878499386) (lf 1482925) (lf 1482925)) (node (lf 6912794691) (lf 9371981929517390020684) (lf 6912794691) (lf 6912794691)) (node (lf 140203907735759) (lf 882787995705966614) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7527046286980775231620) (lf 13691347020) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 8855274910680699322396) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 1103466580496564236) (lf 14966972615) (lf 14966972615)) (node (lf 974903) (lf 909820588586516522) (lf 974903) (lf 974903))) (node (node (lf 10182836931262867980292) (lf 1080962874132037639) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101716973740181) (lf 8855301945472603127860) (lf 101716973740181) (lf 101716973740181)) (node (lf 120410684874907) (lf 134703463465030) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178773) (lf 1071978764487688286) (lf 3178773) (lf 3178773))) (node (node (lf 846764701413179532) (lf 1144037459110920203) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 140200551866527) (lf 1117018059967332406) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892455) (lf 6494019602851450667020) (lf 1892455) (lf 1892455)) (lf 3350935))) (node (node (node (lf 13221601413) (lf 3391859) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 126457528238156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 9372026969911710318676) (lf 1663051) (lf 1663051)) (node (lf 1657386792662138928) (lf 7969786158045244817434) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1695883) (lf 15436177510) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 9150611967044938924060) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 1103486372243030036) (lf 14295916691) (lf 14295916691)) (node (lf 2007277) (lf 891817192172601406) (lf 2007277) (lf 2007277))) (node (node (lf 10256632915856606773254) (lf 131948911968267) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711622837) (lf 9371927873127721943092) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195679) (lf 134704670769240) (lf 123710025195679) (lf 123710025195679)) (lf 3375389)) (node (node (lf 10671579287) (lf 105563585773596) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389105) (lf 9371900854828492554298) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108016365720846502) (lf 882782499758440460) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3293511))) (node (node (node (lf 1188959098322862084) (lf 3441021) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 32438613270563) (lf 139652607492186) (lf 32438613270563) (lf 32438613270563)) (node (lf 1679437) (lf 8855464099248444571744) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 101165807829024) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 954848888546885643) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849709) (lf 7084387488397454164012) (lf 132503030849709) (lf 132503030849709)) (node (lf 9002984002601856041108) (lf 1103473178908606496) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140203706269886) (lf 12348883024) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 120409073885339) (lf 918839882200645639) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844155546) (lf 1035930175722176566) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1585320401457315920) (lf 999873891047030792) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162411)) (node (node (lf 87046201075363972919820304) (lf 125355869110316) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13356277955) (lf 8486421113790339317824) (lf 13356277955) (lf 13356277955)) (node (lf 15906463915) (lf 7305631310497920057364) (lf 15906463915) (lf 15906463915)) (lf 3473749)))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 14630469686) (lf 1466531) (lf 1466531)) (node (lf 117111747289283) (lf 9372026958916594040896) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826572574823) (lf 747680008495218710) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112709673787525) (lf 12080021515) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390292621) (lf 8412526031313100505116) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 1103473177297993736) (lf 5436465223) (lf 5436465223)) (node (lf 2007253) (lf 999900283486847014) (lf 2007253) (lf 2007253))) (node (node (lf 10403111059) (lf 1144008871808172043) (lf 10403111059) (lf 10403111059)) (node (lf 3691405347) (lf 1035926877187260468) (lf 3691405347) (lf 3691405347)) (node (lf 16711950553) (lf 1103478677137915946) (lf 16711950553) (lf 16711950553)) (node (lf 3178765) (lf 8781650082664010203198) (lf 3178765) (lf 3178765))) (node (node (lf 88521223397517) (lf 1144030862913814612) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823350956063) (lf 1144030862041055286) (lf 69823350956063) (lf 69823350956063)) (node (lf 15504007363) (lf 675616915288408076) (lf 15504007363) (lf 15504007363)) (lf 3506485))) (node (node (node (lf 872488965) (lf 3342697) (lf 872488965) (lf 872488965)) (node (lf 1876149) (lf 116561118134336) (lf 1876149) (lf 1876149)) (node (lf 15503843527) (lf 8412724220483030745172) (lf 15503843527) (lf 15503843527)) (node (lf 16040911023) (lf 972859989864153110) (lf 16040911023) (lf 16040911023))) (node (node (lf 647179) (lf 14630838362) (lf 647179) (lf 647179)) (node (lf 3154468903) (lf 8855301932278463594524) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192783) (lf 1103478675124649996) (lf 62128917192783) (lf 62128917192783)) (node (lf 139654621749478) (lf 972878686393663536) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 117110136283283) (lf 102258474139659) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416622741) (lf 8486421107193269551156) (lf 12416622741) (lf 12416622741)) (node (lf 120410617757850) (lf 16443179112) (lf 120410617757850) (lf 120410617757850)) (lf 3293461)) (node (node (lf 4228128799) (lf 1117018061242564708) (lf 4228128799) (lf 4228128799)) (node (lf 9371810785588751483038) (lf 1144040757645852726) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 56631493189671) (lf 792710507210866700) (lf 56631493189671) (lf 56631493189671)) (lf 3473729))) (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (node (lf 1450151) (lf 119860995244116) (lf 1450151) (lf 1450151)) (node (lf 12175202411205714526218) (lf 8855446081551400173658) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16175186156) (lf 882790196339834906) (lf 16175186156) (lf 16175186156))) (node (node (lf 1433759) (lf 16644104312) (lf 1433759) (lf 1433759)) (node (lf 8781505959783715651750) (lf 9150666010240467468316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1744981) (lf 1103512760522489876) (lf 1744981) (lf 1744981)) (node (lf 2089087) (lf 999903583229689918) (lf 2089087) (lf 2089087))) (node (node (lf 10604437638) (lf 864793387331960843) (lf 10604437638) (lf 10604437638)) (node (lf 34638576050203) (lf 9371954894725486215220) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699612319) (lf 828743704423596040) (lf 140202699612319) (lf 140202699612319)) (lf 3490077)) (node (node (lf 14966579351) (lf 123155772080156) (lf 14966579351) (lf 14966579351)) (node (lf 106115557105825) (lf 8486511182484352008250) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870067985174806694) (lf 999876090070286348) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342667))) (node (node (node (lf 1187977) (lf 3359103) (lf 1187977) (lf 1187977)) (node (lf 10994520702000933650442) (lf 136354475212896) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388872717) (lf 9150621011627589025888) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007251) (lf 855771895499833376) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 1026906483658555403) (lf 10805715085) (lf 10805715085)) (node (lf 12953460909) (lf 8412670155297269645356) (lf 12953460909) (lf 12953460909)) (node (lf 6376071191) (lf 1103489671583268896) (lf 6376071191) (lf 6376071191)) (node (lf 3195139) (lf 1071975470918910040) (lf 3195139) (lf 3195139))) (node (node (lf 120409073868947) (lf 1026926274868150283) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107381) (lf 981890277923356726) (lf 12685107381) (lf 12685107381)) (node (lf 123710025179297) (lf 6124985642184786214924) (lf 123710025179297) (lf 123710025179297)) (lf 3375405)) (node (node (lf 123708011454623) (lf 12080037940) (lf 123708011454623) (lf 123708011454623)) (node (lf 13624729795) (lf 9150539929242110165056) (lf 13624729795) (lf 13624729795)) (node (lf 130857723248842) (lf 828759098391920660) (lf 130857723248842) (lf 130857723248842)) (lf 3424599))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 286725) (lf 286725)) (node (lf 864779649745649808) (lf 119858847760436) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8338874188302428700867) (lf 9150566950839874437184) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1974509) (lf 972878684514615316) (lf 1974509) (lf 1974509))) (node (node (lf 614411) (lf 3506559) (lf 614411) (lf 614411)) (node (lf 12550791339) (lf 139653278580836) (lf 12550791339) (lf 12550791339)) (node (lf 130305886871749) (lf 8855473108646722584676) (lf 130305886871749) (lf 130305886871749)) (node (lf 1859795) (lf 972865487422292000) (lf 1859795) (lf 1859795))) (node (node (lf 792721505079361672) (lf 810742494416699403) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 132503030833297) (lf 9150566939844758159404) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104422856315781190) (lf 134700912672800) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 3416479) (lf 882809987549134910) (lf 3416479) (lf 3416479))) (node (node (lf 8043618172539877081226) (lf 1026932871938015243) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559197) (lf 1116998268757737526) (lf 12953559197) (lf 12953559197)) (node (lf 15101264032) (lf 7231790286609372577804) (lf 15101264032) (lf 15101264032)) (lf 3522861))) (node (node (node (lf 1204359) (lf 3424613) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 16643981366) (lf 12013887651) (lf 12013887651)) (node (lf 15369674949) (lf 9150593979034708475980) (lf 15369674949) (lf 15369674949)) (node (lf 13503584177088541343790) (lf 101165136936982) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 112710479093893) (lf 12483354682) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879686285) (lf 954848888547098652) (lf 11879686285) (lf 11879686285)) (node (lf 7449731147) (lf 1103492968507588616) (lf 7449731147) (lf 7449731147)) (node (lf 991351) (lf 972868785957175334) (lf 991351) (lf 991351))) (node (node (lf 7748434236364146507923) (lf 954862082686615563) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 8486340042399976734772) (lf 12550824083) (lf 12550824083)) (node (lf 1558297154224275482) (lf 1103492971191943216) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326221) (lf 8781650087062056714310) (lf 3326221) (lf 3326221))) (node (node (lf 103914654638229) (lf 1117012563684425818) (lf 103914654638229) (lf 103914654638229)) (node (lf 96114251527134608588390430) (lf 1117012562409111606) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 13134604255219359170628) (lf 7453178237092054122508) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3359035))) (node (node (node (lf 4630683653) (lf 3342703) (lf 4630683653) (lf 4630683653)) (node (lf 1026919682631024772) (lf 131954281152576) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 14564237449) (lf 8855464092651374805076) (lf 14564237449) (lf 14564237449)) (node (lf 9372026984762097385646) (lf 7010483408616565243930) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1187979) (lf 15033524320) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 8855392004271011168284) (lf 7449600047) (lf 7449600047)) (node (lf 12396716473473078755344) (lf 134699570495500) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1693419988130267224) (lf 972874282441506864) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 810733704834072708) (lf 119852807667723) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65424633159703) (lf 8855392017465150701620) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523620447) (lf 134703462809670) (lf 8523620447) (lf 8523620447)) (lf 3277079)) (node (node (lf 4228112407) (lf 1117024658312331376) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028272) (lf 8043645209526441345082) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143526567) (lf 101164465651724) (lf 131407143526567) (lf 131407143526567)) (lf 3195205))) (node (node (node (lf 1122439) (lf 3506553) (lf 1122439) (lf 1122439)) (node (lf 12416508041) (lf 136353669906516) (lf 12416508041) (lf 12416508041)) (node (lf 13758980291) (lf 9371972930014716657754) (lf 13758980291) (lf 13758980291)) (node (lf 958547) (lf 972862188887408666) (lf 958547) (lf 958547))) (node (node (lf 1140957193) (lf 17046790270) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446957) (lf 8486313016404165951532) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544308434414017740820) (lf 134700241584150) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140204310388959) (lf 999907981276201030) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 85232590957989897477251082) (lf 1026922976333217803) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105016045559979) (lf 9371981916323250487348) (lf 105016045559979) (lf 105016045559979)) (node (lf 1144037465621381278) (lf 999900281473581064) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3277089)) (node (node (lf 53328528793629) (lf 139648446742556) (lf 53328528793629) (lf 53328528793629)) (node (lf 869299194036617376) (lf 9371972912422530613306) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1621357445551800420) (lf 6125012668180596998164) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3244369)))) (node (node (node (node (lf 286731) (lf 3539291) (lf 286731) (lf 286731)) (node (lf 1008911880453079184) (lf 131953475846196) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55531042021381) (lf 8855464081656258527296) (lf 55531042021381) (lf 55531042021381)) (node (lf 16175177957) (lf 5903651740395191353366) (lf 16175177957) (lf 16175177957))) (node (node (lf 1663115) (lf 10470088732) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 136355548954736) (lf 26941055131661) (lf 26941055131661)) (node (lf 129756131049668) (lf 9372026978707803340900) (lf 129756131049668) (lf 129756131049668)) (node (lf 2007157) (lf 828759099599880230) (lf 2007157) (lf 2007157))) (node (node (lf 1812127763) (lf 918828887084204043) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607889) (lf 9150666019036560490540) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120901717) (lf 1103486373450989606) (lf 8120901717) (lf 8120901717)) (node (lf 3383707) (lf 7969903271426765963326) (lf 3383707) (lf 3383707))) (node (node (lf 15944730714125) (lf 981901276328181844) (lf 15944730714125) (lf 15944730714125)) (node (lf 7084401006900703232156) (lf 1035940071326974006) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6913024067) (lf 7969660049559096819724) (lf 6913024067) (lf 6913024067)) (lf 3260721))) (node (node (node (lf 1335435) (lf 3408231) (lf 1335435) (lf 1335435)) (node (lf 1876131) (lf 116560715481146) (lf 1876131) (lf 1876131)) (node (lf 117111747289221) (lf 9150611993433217990732) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175194319) (lf 8191210135125922136086) (lf 16175194319) (lf 16175194319))) (node (node (lf 7526974222789667537028) (lf 12885426187) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 15906218125) (lf 1144000075715231772) (lf 15906218125) (lf 15906218125)) (node (lf 13893198023) (lf 666609718516678668) (lf 13893198023) (lf 13893198023)) (node (lf 8523800631) (lf 972878685991010346) (lf 8523800631) (lf 8523800631))) (node (node (lf 46731190509573) (lf 1008905281906409524) (lf 46731190509573) (lf 46731190509573)) (node (lf 1387172460461703188) (lf 8265006135112823734324) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245066955) (lf 134701986414640) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 122052770775120) (lf 3260687) (lf 3260687))) (node (node (lf 846764701413228692) (lf 1035951066443415559) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 140200686117039) (lf 1144037459110920246) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369789637) (lf 7010483400919983849484) (lf 15369789637) (lf 15369789637)) (lf 3506491))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 119860458373196) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 118760544960648) (lf 9150621005030519259220) (lf 118760544960648) (lf 118760544960648)) (node (lf 62129856716849) (lf 7969759136447480545306) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695889) (lf 15301959780) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 8486511165991677591580) (lf 16040468655) (lf 16040468655)) (node (lf 745555) (lf 1103475377126588436) (lf 745555) (lf 745555)) (node (lf 1121531563521802424) (lf 999895881279586352) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7822230220957683957892) (lf 125351036895243) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11437512784544503480342) (lf 8486484157588052852788) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 105785658228184424664121374) (lf 122053643190352) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244315)) (node (node (lf 10805829783) (lf 94568469331996) (lf 10805829783) (lf 10805829783)) (node (lf 106115691421881) (lf 8855301948771138011194) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407143297191) (lf 7969849200743446724620) (lf 131407143297191) (lf 131407143297191)) (lf 3162439))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (node (lf 12416589961) (lf 126458467762266) (lf 12416589961) (lf 12416589961)) (node (lf 14698537163) (lf 9372026973210245202010) (lf 14698537163) (lf 14698537163)) (node (lf 974899) (lf 792721502327144480) (lf 974899) (lf 974899))) (node (node (lf 2214731785) (lf 837755296490422283) (lf 2214731785) (lf 2214731785)) (node (lf 11216124835161333678096) (lf 981879282806997036) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 119311307415701) (lf 1103492969715548186) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204243271902) (lf 111063023288394) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 120407194837147) (lf 1080966174479351866) (lf 120407194837147) (lf 120407194837147)) (node (lf 102816351084699) (lf 981886979388424246) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690018337) (lf 891787498379329544) (lf 53332690018337) (lf 53332690018337)) (lf 3227943)) (node (node (lf 53330676293661) (lf 116559775957036) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033730115) (lf 9150666026733141884986) (lf 5033730115) (lf 5033730115)) (node (lf 16040960171) (lf 6272613642368306118676) (lf 16040960171) (lf 16040960171)) (lf 3375445)))) (node (node (node (node (lf 548899) (lf 3318163) (lf 548899) (lf 548899)) (node (lf 6644097059) (lf 12885426230) (lf 6644097059) (lf 6644097059)) (node (lf 13758931139) (lf 9150620994035402981440) (lf 13758931139) (lf 13758931139)) (node (lf 15906676909) (lf 6125039690877872898070) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000833945388945089052676) (lf 11543863340) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 164929764409356) (lf 810733698457960476) (lf 164929764409356) (lf 164929764409356)) (node (lf 129756131000460) (lf 9372063008604333998182) (lf 129756131000460) (lf 129756131000460)) (node (lf 958517) (lf 909828290939273254) (lf 958517) (lf 958517))) (node (node (lf 10403094675) (lf 1080958476085461003) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 864790088797044788) (lf 3959857203) (lf 3959857203)) (node (lf 15101272277) (lf 1103503965637296166) (lf 15101272277) (lf 15101272277)) (node (lf 3260681) (lf 8191327250706466537534) (lf 3260681) (lf 3260681))) (node (node (lf 1279038238836817932) (lf 1117009263874179083) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823350956091) (lf 1035944469373550646) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789635) (lf 5682272791614206427148) (lf 15369789635) (lf 15369789635)) (lf 3391797))) (node (node (node (lf 1597603) (lf 3211625) (lf 1597603) (lf 1597603)) (node (lf 1417349) (lf 136351925076026) (lf 1417349) (lf 1417349)) (node (lf 12027736546106338197510) (lf 9150666036628746534988) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140203907735727) (lf 891795194960723990) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 253969) (lf 14228185172) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 9371783744745506291740) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 720652914045222924) (lf 16040714439) (lf 16040714439)) (node (lf 17114800375) (lf 972870984980430890) (lf 17114800375) (lf 17114800375))) (node (node (lf 10182981046450943836164) (lf 1080962874132037643) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12685058227) (lf 9371810779537410097204) (lf 12685058227) (lf 12685058227)) (node (lf 122060489244874) (lf 16443179088) (lf 122060489244874) (lf 122060489244874)) (lf 3195157)) (node (node (lf 1302559) (lf 1144037459983581280) (lf 1302559) (lf 1302559)) (node (lf 864796144299262110) (lf 1144039658134208566) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61029942616135) (lf 7453250294686092181516) (lf 61029942616135) (lf 61029942616135)) (lf 3375425))) (node (node (node (lf 1220741) (lf 3424627) (lf 1220741) (lf 1220741)) (node (lf 15503515811) (lf 131955086458956) (lf 15503515811) (lf 15503515811)) (node (lf 50033081294923) (lf 9372062998708729348180) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657386792661942320) (lf 792718203792261146) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1302663) (lf 16107233392) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 8855473069064303984668) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 81371712847892) (lf 14698569923) (lf 14698569923)) (node (lf 2007229) (lf 909831590682116158) (lf 2007229) (lf 2007229))) (node (node (lf 86871553228934) (lf 136347495350283) (lf 86871553228934) (lf 86871553228934)) (node (lf 16711688377) (lf 8412724202890844700724) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862863) (lf 134705073422430) (lf 140202833862863) (lf 140202833862863)) (lf 3391773)) (node (node (lf 12819095707) (lf 112160655638556) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389089) (lf 8412697184591615311930) (lf 106115691389089) (lf 106115691389089)) (node (lf 1071983720075411622) (lf 891789697402585100) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3162443))) (node (node (node (lf 145136138895364) (lf 3473789) (lf 145136138895364) (lf 145136138895364)) (node (lf 90067113590792198824411146) (lf 125359358771296) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 9150612004428334268512) (lf 44535388921925) (lf 44535388921925)) (node (lf 13651122103079349665842) (lf 972878685319921696) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5436088337) (lf 954848892238331932) (lf 5436088337) (lf 5436088337)) (node (lf 12953460911) (lf 9371783753541599313964) (lf 12953460911) (lf 12953460911)) (node (lf 1098995421161226388) (lf 1103478676466827296) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1148553160883421374) (lf 130854232637520) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 102815008776339) (lf 918839882200645643) (lf 102815008776339) (lf 102815008776339)) (node (lf 846779546229620890) (lf 1080966172666970166) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1585320401457315872) (lf 5534689831825006821388) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3195179)) (node (node (lf 10625756967207516225552) (lf 131952938975276) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13624713411) (lf 9150503900445091135552) (lf 13624713411) (lf 13624713411)) (node (lf 16040878283) (lf 828753600833699860) (lf 16040878283) (lf 16040878283)) (lf 3490133)))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (node (lf 1859747) (lf 15033172022) (lf 1859747) (lf 1859747)) (node (lf 125908377182403) (lf 9372062987713613070400) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856897071) (lf 855785094336987158) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 95118293082253) (lf 12080734260) (lf 95118293082253) (lf 95118293082253)) (node (lf 12684992683) (lf 8486313007608072929308) (lf 12684992683) (lf 12684992683)) (node (lf 6376005711) (lf 1103475376321282056) (lf 6376005711) (lf 6376005711)) (node (lf 2007221) (lf 101166210678822) (lf 2007221) (lf 2007221))) (node (node (lf 12013723795) (lf 98959670804491) (lf 12013723795) (lf 12013723795)) (node (lf 12550840499) (lf 1080962874132054068) (lf 12550840499) (lf 12550840499)) (node (lf 136354476007636) (lf 134701583761450) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195149) (lf 1071961172301643838) (lf 3195149) (lf 3195149))) (node (node (lf 103914654638235) (lf 1008926169741606923) (lf 103914654638235) (lf 103914654638235)) (node (lf 34638576148527) (lf 1008926169741606966) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504007331) (lf 6125012663782550487052) (lf 15504007331) (lf 15504007331)) (lf 3522869))) (node (node (node (lf 1409359877) (lf 3162479) (lf 1409359877) (lf 1409359877)) (node (lf 1876101) (lf 119859653066816) (lf 1876101) (lf 1876101)) (node (lf 1035941177349128326) (lf 8486511196778003169364) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17114718415) (lf 8781650060673777647638) (lf 17114718415) (lf 17114718415))) (node (node (lf 385055) (lf 14630469643) (lf 385055) (lf 385055)) (node (lf 4228243499) (lf 9150449837458353291292) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192781) (lf 855760902866583564) (lf 62128917192781) (lf 62128917192781)) (node (lf 2039929) (lf 101166881767472) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626117) (lf 105557411676171) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058197) (lf 8855355988668131672116) (lf 12685058197) (lf 12685058197)) (node (lf 999919527894007962) (lf 134706147819630) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326229)) (node (node (lf 6375612447) (lf 1144039658134208523) (lf 6375612447) (lf 6375612447)) (node (lf 1144019871287591070) (lf 1117024657037197366) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 61029808136231) (lf 855785093665898508) (lf 61029808136231) (lf 61029808136231)) (lf 3506497))) (node (node (node (lf 73735) (lf 3408249) (lf 73735) (lf 73735)) (node (lf 1515687) (lf 123159530176596) (lf 1515687) (lf 1515687)) (node (lf 12175256455500754599946) (lf 9150593986731289870426) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132507124990128) (lf 891797393983979546) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1695903) (lf 16643981323) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 9372026939125384740892) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 1103478675795738646) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826438225983) (lf 104465953521726) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1269787) (lf 864793392365174842) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629418) (lf 8486529193584326639668) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1144037465621479630) (lf 7305586267904576503816) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3522845)) (node (node (lf 14966841503) (lf 125354795368476) (lf 14966841503) (lf 14966841503)) (node (lf 106115288670369) (lf 9371954898024021098554) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129454243941) (lf 5682272796012252938260) (lf 62129454243941) (lf 62129454243941)) (lf 3457357))) (node (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 102816082665643) (lf 139653010145376) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495239061920104516) (lf 9371981940512506298464) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2007219) (lf 7969849211738563002400) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 1026906486276390940) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 8486457131592242069548) (lf 11879686289) (lf 11879686289)) (node (lf 5973270551) (lf 87968782614560) (lf 5973270551) (lf 5973270551)) (node (lf 3227907) (lf 122058139566174) (lf 3227907) (lf 3227907))) (node (node (lf 6862900449933387776138) (lf 1080969471201902603) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685107373) (lf 1008911876090232886) (lf 12685107373) (lf 12685107373)) (node (lf 15101313240) (lf 6272559594774731063308) (lf 15101313240) (lf 15101313240)) (lf 3391789)) (node (node (lf 106113677893777) (lf 102266661453876) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161600707) (lf 9371900858127027437632) (lf 14161600707) (lf 14161600707)) (node (lf 130857723248810) (lf 8191147083631627206676) (lf 130857723248810) (lf 130857723248810)) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p34357 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c1f98436a11b017c21b508b8fc6130a399c733018942262b8907a95f31c543f3470180be1c0257ac72901892bae57a8af907422baa7fccff904a1215643988550ced421e077807980be01e2842c0ef056e0012841c05f202901ce02f804100e5401e1e282ee8ee315c4262400580be001440b8771049e004c0039006800b017c38c87490009407680e8252a01b06240f946fd8032031480686fc8ef7205c3bd5081822a41fe03481dd02b11f2642d87c8a0fb045482347d38fa60312395c72b0189403e1ae80c5201e058a7b9c0c51ee6130283dc0c5098a3dce7b98728a0f30b3c32e5077807e017c077818b00e61cdc09a5075a0b60f32839d04103e141c602f80e7012a01cc837c7150e4141b6087815484ef0d7413b506b899e150c29350698a8631e2833c08504ed415e3489056a0cb0e5c1e350639eda0d84830c8810f5321cc3d4505fa03e1d9282ec7ed0f6a1c9a815c08901fe0a9c815505b90c21eea82cc6c310e31b4c42f887310e1089634b8224a0af1a8c3614fcd9102201e43988068f4f3f343d3486190c62182398c731018941563ff8821110d1fc643987f09f370c5c19747758eea3e6c1744fd1878e3f443d35053862e0cb634b832ca0a31ab42a386e4a09f075c1e04f439e861b4a826c5e11eb5412e7f783e8a0930c6c1d083609fdf03f47f7487d90fe21f47b647378e6e21b43894b078a962c1a812d02507d11dae07d876aa08f01a40ed8156a08b0f5c0808206844b0c5c112477784f203148068776a08721ac3ba476f90b61dba820c7650e2b216c38a4225865a08941b0503f90fe1e9a81ec0df078140863bb902105d51c7e436871e9fe73fcc1754f5f8cee1b4c7af8852a0771c3c3724fdf8d223f7a411cf4b104540e62d48ffd8cee3ff441150379f1a16a2815c05301591db60428063042a40ac13c876d206b21b43bb501da03a1dba819c20307d140c6031902aa03306e40c680c5012e1f4e394886b0e391dae044804901591c16024804b03651bee3b587710df61c1438887d520311cb639680c48e030314394872d0df61c0438887d32033406403a502f818a10dc396902d90b61f4a815c21504a140a60ed902780d20572812c1d10781408e087901a800b01c40028154a04321b43c5501ba036031280fc85b0e89407642d872ca0371cbc3a381548f231c143c85019801210da7f7c089034a3fba3a0c86b0e81405e077901580e23fc60628ff10e211d464218750a007400c3b5501383820552808c86b0ed51d36436874c8f9f21ac3e7500f8e9a4036436872aa0171d840f941838116060a804c11502ad401e0aa8071200b1d04801c86b0e2140063b18fff90da1cda7fec87f10a53fee38287709ff31dc406287050e61061e04581869fef08541274187823a061a7fac2e91fe703143c48ff190d61ca27f7c05101593fb606683c0909b1954385c70b10993fae38786e29fd3022c0c34f51896a15a21ddc6a31ea10ee61dd80dd07713f9e31986f09f871a7421084f0844b3f0c3d34223844608943464fe59fae15d27f1c6b70d971a641ab86ca8d931a6428d86c89fc301f42264fdf8e1e3db27eec0a1092d064e0b081929edb1a8c37247078e0e21c47b6479790e61e5a43ac8751ed93f6e0ef83bd1fb303842b34fc98da615e47e488708e1f21f4387886f90de1b4a7ebcfbd10353f5634c86ca9fa7087c01c4fd18e1e1eda386c577103e1c343df83c89f9f1abc3724fcd8e1e1edc1e447f38f6e1e8643f87a08e131fcc3848fcb90ea1b4a7e4c87310353f1e26785269f8b21f47e1c87f0f293e2e19787998da63e2c3cc4fc187923efe3dc8fbd8e0e21c436946c58d221b1242bc8570ced3eee3ac8fb990c61fca7dbc6b70de13ed640688210f5d3ece3f7880590fe20127d8c6990d913ebe10185869f5b19dc404886310ad1fee43f87fa9f57218c3cc42fb861e0bec0714fa98cf63d927d3c2d305153e9630a842d091d3e8e3058469091d20762ba886110c620727d0c69b09e13e7e10e8f9d84360dda14fc21b053e0a2a619c4b51efd30be1d68372985b0ce408c81468ac70ff42b14c2b985630b42ef85e5186530b661b85e1186130ae6178c2d0bc630aa7cdc86b0f113e661bf83769f2f032c06785609f2b0e1436d4f93819e037c104474790861d1a7c8c0d501b600e27c7c6930b5a3e3636988271f17218c43a421f843a087c3464f898d6e157a7c3c101039e081a7c2c65d0cca0b3c7c1c4b901c53e0608d84da9eff074c2b046cf8d721b3a7bec101039e0822408c86b10213dee08a81488423032406b820c84170844065820a8da314743684f798d321b427bbc6990d6e1b327bac4c10f9e3dce43587e29ee30b3c3234563811e12bc239455f8ac6037c2af4f6f8da60f1c43888730f7108ce122823300713d0e43a87090f3221c4383885f1e853dae30c8f6a9edb1a443694f6b8cfa3da61c686da9ecf19f47b2c3870db53d8e2928f618da620147afc87f10dd3d76110828a9eb71a4436185a91eb3217c412c87310493d5e1498f558da61e0c42788769ea7186436d4f518d863d3e3718f4d90ba3d2e43f887c9e9304940c04c418a22143c6204f478d221aa43624f4589a6135401c4f438d8a19bc1964f4185ce196279fc31b07260d7a79ec22105a2096a79dc5431e73133c2924f3785ce0a4a360c6910d81) (ReplayFast.packedGroup 6 0x17142e5868ca3070b3418851818c5a19728bfc40107fe1a32807c085057e403a8bed00304a10f761ee86daa2f706a436d51798c6a1bba8bbc6811fa945d624f8820a2e707441db5171807a11f48b7d0c722db41bc04b516b8c16180a8b4c7f3078d459e31f86eea2cb16542d951638c0e45863168600a2bf0bf43b550b380d242ca8aec0dd040d456e2508820a2b3077c1db515786ba0afc3a5904322a6004c13e51558c221b6a8a9c35d0386058a8a8c3ab01c5453e0ef8f82a29b166c301514b8ae613028a4c62f01c5451e3da8772a28b1c7c3b15143807a0634038514184a2005c21b512f897244ba89fc4b5087d44f615b85b90c9a18927c1c2db1f0544ee2ca8602a273181c301513780f22be426051358ae644ce03c9131a08207ca897c6ed222944b63a58164a2570c5c1af512988fa025a893c0cd01960eda892c03d218d448e19687970f720f1a890c57303e5447e3a38018a23b14f42b4511b9042440a88cd03f10dd445e34c86daa0172084805508b9042422a88ac2db0c8d444e0198246a22304e41168038a21f138409b4af5851a2bd2886c1df0ac143ee87d83b6a2171e6419651098c0616542d18246a20f15cc53d510587ea10fa881c71100f10abe1ad8162855b0abc1565101843e091a836c0f120d943fe34f869906b143f63818794a1f70b6c37750f98b7643de1f68436a1eb03841db50f38c161992878c58b1eb543be16d90ed896e038a875c421091d408615a902104f143a63f184c0a1cf182c36d50e58dda0b6c1df50e39f1a16aa870c033023e0d0412350df884618547d485b2a12700f484950dd8e2a01e285bc34b1f7a1e8a84cc60d0561424e04a9091a0321c82846c3fb07f21a32842c053055e12340585077838a2082838d0c7200a404a836c64f0942130a80ec7a10f29406638a90c6a00f207c2ba4ff98fc2216257ac189015921fe028906c8eeb0ad43ba47d381021f4a43dc0631ff121e6031901c90ef03a480c4873810e424237dc0650df509de042827690db03cc2604771893e1dc2435c2b9200d218e043909890b7043483b4857810241c2427c1bb216d211e0dd9084908b127484648438102424a3b6c2bd0ed91b4634c86d080ef017c03b45ab8d2616aa0b1c08302c5093e031824e8133020404c4279810a09e20b2c08302c905a60418168886f019421b40958102025222ec08708b9059e041816684ab018c12a425380c6094a0aac06102a9116e043845a812f020404b409b8102026a23fc4bf08fd0cbe34b832e86631a5c19844e98d2a13a2273c69509cd139634a84e484fb021413e445f810e117a361c6910d851b1e34886c689c71a54271427b810a09ea2d6c6930b59169e34985a68b531a4c2d4483f90c6215a418c86310611ff643187fc8f4b218c3d2482790c6209a3bfc8730efd1d5e43987568dff216c37f483990b620e2401c85b10051ce642d8738904321ac57a46f990d61be23ebc86b107d1f0e43587d68f831f0c3e047b18f861ec23cfc7c30f3d1e1e3e187868ebf1f0c3af481f9042207a406c82110191ffe41087fe8fef20843fb47e190421f823aec8210eb920ce42788328fbf213c3ef4829909e20a2381c87f0e051ed63da8846907b1ed441e47ed8f6a1fb23e6c7b50f99205e40b88449077205c41d4815908620523b3c8430ecd1f1e43687c68da721ec369485990f21b4a429c8770da519de42c86768e07214c33b40198e06006237fc6ff00311be637c801880e303bc02f8070a1b70d740e182bf07493fde0318ff6a027043c0309012a1ab06e486a4f9b8d2e3e6a822c1d12089436635c86c89f4f02347d346cf8d321b3a616c05718590a7e046829e88e7023c23940b5811202d2058c0890161096e035825a851702341454f5d811a3d72279c69d09e502be04480ae815b022405640b3811202ca0acc06902b116ce34d85b289f31a7427c44f58d3a13d2278c69d09e113de34e84f686831a7c1a046cd8d321b327a4c08b1e910606045818082ff022c0bf418581160612839c6b91f613cf60358f3ca0db069483647758eea09e2038d07300e1435e0e7900980d2402286ac083021a062c0b150d38b4200e2868c11502b701a40ad42dd8c820b72867c2970f371e6c3c1c84f0f0543361c286db0cf6180a836c0fd011202bc0568619055b0ab436d415780d2055a7a9c2b901ea0f14174415d80d2073c0ae4779870a3d4a3a2c08306ba0b0c10a827d0ef2216c3a2906ca1971864247506d8386018c1a2906ca193074c36d8385040d431e02f8070a18b074c2be8208a18715f4105443f80da10fa860c57d217f074c2b350bd9f26159a85dc62d0de91ece40b87b2a1731a0c37947dd8f6a1f723a5c86b0e9542de0858154a16b00d42184157839e055a859c1cf01c542c601b8430a15f1ab47f550ad896a1772397cba3174a177c5d0425180c60942062c72f018942ae23c8c2aa153018c1a2901c8fa71f4c04c4ab195460e6c55850a785ee038a852c2f901c5428e07083c08e77210c39d50a1859a0f0284fc64f098542761e281f0a1371f3c388505fa0be07da84cc3f308bd407680e80c49fef0af47fb47d990da1f62394c08d0592038a03ac05f018a1ca4435871100ea001c7fc4307860e038a84bc06b0596038a002c3450009425625c8568a12700f404c509181e2128c380508f8936)) (q (ReplayFast.packedGroup 6 0x4c0634891c2a5fb1a4497e9301128a21bc6ef880512924c2e0b0906aa6133ef442f85111e8d4c1e348886f100a41aa982c6030c0a181c32353038ac21bd2980c6a925ff1a447de885f0a221b1297ec51325f71a4497ccfbd10be272e35386c493834be4047808d1382166c302861b0c72272c1d086e2a5f3433406980d10616181c1f08e4707814bde36292c310bd4b9634888589bd737c46f5818d1b05433697290cd112d4bd635491e98d2247a26d7c6111bdd367e197879f10d21b124c0c9811b5e0d746cf52f38a2e13c2721c385011202341828e42a5e30c5419752ef8112022c0d952e1870e022404592e0a5db1c4486352eb902e1cc2974c6910da54b9e6ef88c09bcf023c00e8de6a5cb00741a8828d011e379e046802f1bcd492692486d29b3f02240458d9f1b5d4b8e3cc90529bdf023c04484929b57023c04585530a75260604689811b5606340c78dee9b572604044808d1afe062c6d552e1840606c28ffc6910a2621647e587f723fd4b7e26684e49bbf023c0458ddea5bb224c44f813111754b6e272832f25b31e7c3fc4e0f8112022c0d84de7a276091a6efc4d10a79367e6cf83451bbe383c0c88d969b3f02240458e411bce06446cf4ce9811a022c1b28ce9223137ce1c28089011a37ca866c08f011a18348664e438c260ac2426c84d10a537a642988290b4d2606044808d0116368472181911bd125064c0895b072e25024c0c39307422602963c03d2357128c8d5516190a61c2c32b4e47811e02348b04df385fa0ac26d7c089011636966d292c71be6063c6d74da59b4a391a7b0cf610a4d37b63cf8deca5af02240458e451b4606446f552d58d3e487a837c03d218e41bc42152d38d520c6c197901d06994b462a083a11fbd4b3e1c98fc0a59b00b40688158a53f1a54289929e8e131c2427152cb8c5a1982964c69123a537b643486c29b4b37b40c88da4a58f062c0c68d84a58b015405852c38d2e3ef2960c22704521a3295fc085056a1cc295ec2c303961cb295dc0ff053a02c295cc1d706da05fa95bc6ab0dc54ad608292b383a2038a958c105255f074c07152ad85920a6c955c21b05154aa60e882cd07b20eda43ec87d10b94a9e2668526a54b17942d68f590d854a8e94580e301160dda950c691253f21c47a3529d85ce3dba94dc6550e16219282dd05b1e8d4a66355903a9f9b3f3429352978c0a182c239434f81fa36321a4c3490cde0d3a94ac03d08f2025a949c52308b54a4602b814ca51f173c12d41638382043c0b1528d95f2130a887c047221d4a2e04682d301c54a2630585fe8e6f138439b90c6a50f042c0878d788e6f1cdc09b528580b600e2941c303070a186405182b0a50312ac2db8436a4ff193c177527d83aa49ee08e8158a4f3075c1b682d3076d49de1b68fa6a4eb0e441398370a4e703fc05852719f561eea937c3a11e8e3d34372526d815606d2935cf4b0dc146e61c891b8a4d3162c2d4526789961434272525d8996497281cc58b207149962a39263a0a249862bb925f903e221a92ec50d20a213947dc8882a4b70bf41f4525986ae3de20a8c11702fd052e0a8801f02951d5e3ab881aa4af1a5c43752558d0e16ca929c4d11f85494616983bea49f1344278524d8a3248e2925c69923e149263af8196a48f1a5442952458e121392921c70909d149063078664a47f1a5c429523d862a48ee3cf832ca473134427952379ff2120a91ac70710be480a919c31f06ed48c63f888250b4e19c4271452d8a9614b2917c4cb0fe2138a916c4d109ed48ae1cb8362a453020404291eea44f0c2c32f5225884e13e2911c1050afe074c7c25221862a0e6c1a6521f87061b6a90ec3830681486e3d58fab1f3548661428f98a42f150429c52158b2a17f2909c67f0db5484610183e2a41f0e441b9520d8fe2151c40d8574a41705d429c52098db21972903c083010e46d4266920590123ee427252038d461b12900c30b07d147fe43084e50cda1b128fec5990b2e00e28fdc4bf23f33fe4240430789a214da17ac2f5060d47de1bf86da8c6f18dc071505ba0b60f228fac20103f6038a8f9c105040d47c630386daa3df0b9c14a51ed8f061eb28f5c131032d47a628791c2a3cf11a429b51e5884e13c28f1c4cf0a5547861c883c8a3bf40fc3aa51dd8cf617fa8edc2850bfd47663af86d2a3af1a5c4378317207e0d928eac6a70bca474e43886c0a3a30a141b851cf862e0d928e6c69310dd472e0438081237d47263f0869310b1471e2888691238b1a848e1c8710d89470617e83e0a37f12fc24051bd8dd60dca8ddc083010207bc0ca51b983c60f8a8dbc8610d8946d6266852aa367018c3ea902d1ff61cb40078250894f021c2538820a363022407e80e2a35f1b6424751ad80aa02ba3e8c71f0fa146ae1f9909aa32f12d40e691970a6208042b051a98082469e07890c6a34b166c2fe43a585720f1439887b30749468e020909b886e426c86351a1809202ba8cfc11d02ad467604585570aa6038c0138180a337075408e817ea333186424a51978a623d228cac64b0b6e18928a2c095228a07ca8c9c3c5037a01c28c8c1c7068a05528c7c117039a066c0bf518d81da011423e8098a277182489d518b82fe060c0928536a3131a7436d515f8cf21b6a7c3d15f1f0d434e2d190d2a30f14842b05185806a046408d843f0b8b) (ReplayFast.packedGroup 6 0x41ea9cfc29d273b015405651438d4a162c8a1539b862a3d7a8a1d1430d854e6628688c2a65716fc99553978f8611729cac19d015d4e4e26684e2a7231b847a686c49faf3f5c2bd52bf8a660602833d0670ef64afa898c0ef007e44c29c7c0db11b94e363ec845ca7170b9c1e65389838e4dba9c3c1bb00e14e160dd80ef22614e0e0c880e9012d4956216925509ed4e061a28846a26344c4863537f8c1e27029bec8650d8d170630e85c0a2df03bc8b7537b842a21ea818c2bd20614de643e9056a6ef184c36d53758d5237b49785373804e006c34f869d02994dc642f879725e145be0c6916ea66f1a7c99b4877810621da9b7c2c300094db63cc92f08bb71e5c19845d78bb61a042eb4e41837639028b7c03d22dd4dae35186e0a6d311a42fe53678c3202ac24b53658d46470a9b1c8710d8d4d861c083bca6bf0fcc22d535da67a217a84dc017000e426a06dc0db26a24d3e285806d00ce146c22688b70812132c27187f90f3e0d5444d88a126930c54196533b87024cea06dcfd50d72036c468934900d64d3c74e535b8c1e16ca9acc041218e104c3e38712a6af1ab481d47d18fa2025a9aac6170db54d4e26584e2a6a301b40338450a2470c5489151a387da468a9a6c82d24d1036e06d80d726994d3e2dd8efea69b1adc2b3534b841e0e1c1044f25a6963c942dc8f26a69716ec2df8f34a4d749ac40c534980da3b9a9a3c6e5200f401c443534587363f3c9a1c3c726831f04444533f862a0e6c35786e511024cf63cb832ca4db0e34936533b82ea06ba99cc37d0db54cde1c586daa66b0eb41bd83e4a6674b647cd53318b261762997c2b710f51bee37d8250a65b048c08c81aea6570b1412853298982406680c87e6a64f166c302532581be033c10753238c76166c2e9532189124c7e1fb8472a63b04340c78164a6370e0436d53198a4605a298bc06103921cc298ac0fd033a02b2987c4050d194c36299856284ab0af412a52eb80b210c4973c4ef08a14b960908158a5c706840a852d1a5d6189294fd1f50b05447e88f87aea477057c1b0521f9416277c0988a60a2fb223c45b81311135453651185e11441450e42f88250b4d447e40685269353024c4d450b58d6e3ec27f3c37b0db5394635d86ee9c6b1a943604e138bca415a6e6c51b1f853666336866f25b5365e0e8928a8ce319c426f85aa99d31b644e6c1b1035e014405849c788d212524e0c5930b6526f63f0882a936f024c42987df090911fe7fc847e93670e3430c80ab056126b620d842b007126a60cc8fbb09cd269e00f90b493430e6c1e4499d80aa02d24ccc08f011a45324c9c3e105be19524c5c69725c5212e413884a905b48ec41649839f560cb24a4c235005d23b6047808d227522d635d86390de1225e213844e88b345f4863402f805e22aa095c9051fa900be452802f0256225c9708893219a11640b0808b0112368c04993131169116686688ed25c22414366851908b1241606a80d3011e023434086b90d6e4c1222cc02d003a052446092cd01a60344047808b1b5614ec1e0857d130104ae01792e1114a04ac866891b120a4c4c0478089011a022c4c58093227611644c989a688b326f44c580d301a20224018801d1bbe36ac4cc84310782273420683a11b9900be0958459219a25244c18ddf134e246c0478089003a0234017808b2276267448283870366050c123499d931602240458093132705846d14983811e02243058421092925260958459114a0c6c4cc86951292260c047808d0c16180c2c4859b1ebe1acc4e1498f8d763f9a4c2c3910de1260e047808b0992133429e89a692b70b7c7ab4949a19a04ac22c89b31292271c4a9c30b129b181c3324949931626640478031003a023425f913b137a10c42068ee2911b162c3498f5e88b343344468541128a24bc22c4945811e022c29d49439286367423b8d98928711e423d8e34911b4334452888d125f1adc7ea48f78372450a446d0cd01aa034c06883c10ace2232476c0d3005e096c475c6b91fa9223676e83a111cd116622c89a10a8e26a222cc5430a9626da13ac4bf1fc904be7eb857682574334966808f01161a4444b929f261a23ac476894d11ee251409589491b5614ec29e895b0a82132434186870d4e143c972886f1f7a1ffc7a5885f0a0e1b8436084330b6e186c2e98952825725144468691011201fc046808b02c21b4c437875f100a46d49898943012611646d08d97032e065413a812f0256447c42748f78d3a377c4a48161011e022400e808d0116368c04989430c16487c88448eb912e4a7c96690cd261a23dc475831b0d220224045892f02c21b4c6748da31c261ec414783611ca20d1412e8e48925f4b9c47b48eb91d61b643548691011e02347de885f0d8624bc89d88fe925f1a444378f4b0d5217942f089c091d71a7436d838311d61a4497148f7912e4a7c866930d11ee1a444c186d30f3e414c497869f0706263c8738984931f264c047808d227626b40448031003a11d4049930e9307225c94f90cd261a23dc047808901164bd498989830126368c0b0898f1b5614ec968899ca627023c044931291ef4bd447b53138c16124a723c6071c8d4c4620685a6a61f10c42068dc0a61b4b8446352fd8c1e1b6a94fd2fd253e224c348808901160e1c0d9812902861b4c3cf8f9b113d4a7e452929f1175))) (q (q (ReplayFast.packedGroup 6 0x4ba9e2d3c50de5508e2a2839b1fbd302679d8c08a843151c7ef535d862a4d72a0fc08301024c628efd1eb23be24327ddc131032e3eec933432f9f360cbc18a8b72a83b07bc53b45db8bb61b12a0dc1ef27e15066356854b2075505e06f83bea5ef1a8c97b5415870a445aa09d18f0b0150461c9905aa81f1a748fb540d83ae0ef27afc6b11ebd502e0948f9aa81300cc7f45075a0ea1b12a03c6af07361b8aa02c6a90d85500e01a8023029950060b681b085eb0bd433053ffa0c244aa9fec7f710554fee35d85dca7df10149f753cfa79e220a9fccfc50dc54fde21189c0a7eb10242d953f383aa04740c04fb39e763ecc93353f18a8604ba9f7c3f70b654e7e1d6939ea7db162c9cd4199a3b206626f4c58b0bbe37a29f5c6ab0c3a1b829f4c69923ed4f9e14d8270a7cb1ae42e953e38262279a2edc5db10bd3e067c0868c89c713348da8fb309c54f8609889d4a7bf3d2c6dc53dd83de04ba9edc0dd041d4be628892f890fb21f436252638a8e14341cb81ef24c54f6628e857ea3ff04c48ff53d78a1e4be29eac425092d4f4e0989244a6db04c49b65371a6e23d1a9e8c7f90f3e4bc29e7c86120ad4f36348869516914ade30e92b6a797073407153c79f7a217c82b53c1826227729d5c69502621e663cc8330a74f217c360539f8bf21bd29c1c7f724cd4d3635b86f2a65307bc60d420d839a0832830d0610dc54c6634a813124914af62898a10a56b07bc7eb528f8bbe4d3293fc0f3265149be357926ea28b03a48a2511184764442807c1c3201d44d60799134a1c304548704775810a1dd28a1c5e12285170635585c0a45303e493f521580c64af28f6c0ef03e546562559194a33b07648ce5185896e46127c1c0891f05473e0e29318a25303b48945171859a4ad2296c4cf0a594396076917084ef0afc13b477181ee1dc2435c0f510d53d76251886287771a441dd4eb589364eaa2b2c1d90ac9398e0ec92be9ca703fc9cf4e4d80864e0a709c5df24d136ee16c928e9b730e6c7e74db783be4392427c061109d210e0738842985f0dec6174db5863e4f026d3c609242921461688f5c852b3d5414b41958c0e065414a860d10a13686029824690a302040428851122d26561378662932316fc37d491182ea14ea486c083010a473a3bec4b905aa038a240c4bf0ae9065614a86971ff20a5424081950c12020404384830efa36dc45c477d810e020424084830812472c3be860d0106021428b858709f213c40e98fef09a24e9c6d385f51b41065614a8991032a26540418085122225743068317121a47b41b24911a78e18343048481010e02048e584830efa15fc28b8db7122223d691f87832451065624086970106021c04086091b6a4f1c24185830afe078c28b8db711ea47640ca490d8102021414b890c9b6b4f3424049ab8bea0dda4cad3cb0efa18343048db50d2e214c3be857f0a2e120404380810f061f7c241851d1b6e1a5c4d58fcb10c226526dbc40d119926564ca8e13132d36d60418087010202142c18db50bda17bc6db819d1c9936d66dc85830402183432486d90102021437786f50d0a0ecc1888e5306ee4f3c6dd864f1b69394e041808706da17d4731864f1ca536e604180871d6a1bbc37a86851b720db42fa8e609b731b64040808506ee36e49e7c19d0b053ad604380850bda17bc75a4991852a12044c893cda7921df29e5c4812793472c9e3c7df247d4f1634283709357020404282971239264614a857f0a2e26444d58609119926ae2408697010e02044cfc40d246d26460418081010a183448882970f0a1d742c181e30406065447a49138d4e4b223bec481010e0204042860d0c12244c4d582970f021df43c28fab100a1f842418409081a26444cf93c389ee04a4198499f8106021c26484d10a56267a8e4c5170afd249e1018582924b3f5412f85d48903243c3068480921f02140408851852e1e1c32cc6970da51206305890e852b21443048931010e020414a91c909010a5630489312786181c49b80870102182c49284bf125a0a543ef84830812103432c8926852b221443282950c0e24dc327865127864f142bf850b0a3a1b1c49c53c58a82154c49d86ad0dc14f0e9e3869310b2182c49293c5125a021c04087e1101a4f0a9e3c60912614f164948087278a202c79d53c58c0e24dc3ef91cb10a3182c49246598a2e493a14ac2950c0e24da14ac081010a1834483865905291ef635c86ca8cb3182c49286091262021c040877d0f0a1e1c40287e110a21ef449c85e50cb212fc49693c38906020c0438409081a249c28b93c309e11ef63c187bd0f02209c30589250c1224c49e288d30b16177c2d38409081a249c28d84f10d063ec29e2c6b90d96248c48f83c707220e6c49d86391f6d4f0e26484d10a5624a29e0c37d06e14efe34485d8a52f4a5c2ff53bda00a431a8c9c03f2325426e18f837d06e51bee84d86fa84ab085412a4be18bca178c5f053bb9506295c2068a64a77303fc1538310a76f164c2e94857807a215a7c1c06701f63e0a9dac5730989468607d91a0a767012c7bd53b189a214e29d7c1d902a14eb6346908d0b3f167c01c53ab87de11dc22d53a987820efc1bd8376a74f066c7a44565896214cc2b253a5823a411a9d1c60b0b42119c2fe5377871a4dda9d0c21904b535766fe826b1ab941ee15c80f90ca2) (ReplayFast.packedGroup 6 0x2f441d08b86ab1f05cc29e5571aae22922ac6c0ab092541861cb906106c5562e1c98a38ab13151c2a58a6aab0f150c53a4bc58d7a1a325bdcbc507422dea5bcc39b072e2de2ac2c16f0a79560e08c811b0d19560618b831516e155fe10781acaafb0e5c95b557b89b214e29e7d3cf26d555e68218760aaef1a6caba515187524542abac60d1f2955ce1c6809f06060ac2ab8c50f147955be25a8450a6f317949bc5055805a4152ab6c50f13dd2d8e2f085e516c555ae0f18586aad305d429e556783f6066c928556582521e62772ce231df214147725563819a032c1df556186a24802aafc2cd077d54c67e592c9104e54c2aaec39b078d415600e814d25dd1b8635690550dc1556e1a983e2aab31ae4a284fcd8d5a152c2678fcd0dc1555e28e8586aaab033c2b4555387364a727fecffd1c2555461c083b502da0dca87ec69321f952ee1d994bb06e1553e348954da6ca2a1aaa5c69125f1199e2a286af1b720e6c440903b100e199c2935275a4ea0f1a337c693025d167e33785a88b3b16742cf50eb8c2243aaaa4c17506e5551e2878a5eaa8b1334907c54b241d550e20e84f6a0ab415428446758cea149a907c85f10ba201c7a5920f0a4d548ea91906a90fb1a8c43e5541a6fa16a2a9fc6931f96209c7d58331065a04a433985ab09ed43f618a90fca19f0c54867553d845a08ec01c553b887a1762a9cc3bf05b60b5c2eb55378fee219c4e5483f862a1abc41f55358c22125aa99d05d098118ce319865caa6319ac2d4537d90524df2a97c5e514c9419e15a9066aa5b0c3433151c38d4e1a4c8e146778d6a0c5433b54b3a966038aa95c6ad099e152c7e686e4aa531a4c94e50fd8d6a43f49a455278a3642d2a8ad34d2a2a1582a92c40d29b1548e0af81aea4c34984372511380ae444aa90c50d284d547e25f8fd6aa3b0d54366538b9f7a1ee49c545ab881216aa935d26b0aed546e349903aaa331a4c7de498390b23f2c40685270cea260aa8bcfbd025e1ee48f055159f6e12e49a654f389621582a6cc50d29b143b603690eca54f53cc95351e18a8247849a6551386aa24baa88c5430aed543e332950d84d61132a85d17f087d5426206939327fa16b2a32d4651fa9541e0d781b100a20532a32c60f28c95416a6a853caa071a0c7ea4f4f9e9e1b12492c59312494f5e34893d6a607038416a9302aa0312e42b054ff8242056aa7ec6bb0de153ee22a848ea36f1a8c3488fcb188246daa7cc5471fc953de7de9437910250daa7ac691278d2136173884ca9e720247dc9392a86f1ab42a39436a9e3538c02a81b2a9df1a147ea525186ee49441b954ed85ce19522ccc0370b3153ae17282e1018953a60678566a9cf1764130844ea9cb143c9ae40198ea2006240ec81d0d89538e0d781b301fa02c2867d0cf0659538635486a5172d537e35786e2a9bb0c54354834aa65f16fc99754db88c2123aa6cc4cb28bd009604580252995166601984db0b31535ea618370a9ab12c42b34b558a8e150c5aa54d38a222822a68c3e304d20f92a67c381297e0dcca66c1d1035d532e1b98375011a530aa64c08b011a0dd2a63c0c701a2083c7074e7d9cfa3c4c2b98e809cfb15bc2b68e7c9cff39fc78885711e2d531618a8f8aa9870c941938038a85f50bca5b54c1875a0f8aa5fc1af036603f410754bd85ce0f1aa5dc2d50de152e609b900103e552de1d686f28b331a6c19285990d19408e0309022a96b151c356870f8e1e1b8297ec69b25f952ce0ff83e486270c4c1965343a6861b8a9fbc61527ed52c6a03839b268552be34d8615263547e625f809323f14eb62a393ea9f7f1aec9d643cd9f7e0f32a34c86f0d5618747a59466a73f0dec9cf9468a95b0b9c8914f5b9eb6217c339933c905b179495285ad0cdf19bc41654ab83360602a54c0510159529e21694a58c2a16caa51c545207552860f78576a93f184c8fb4f8b8d2e3e2aa4ecba7180e0e6c638549b8bc24b22984c69116ba4c24590442f814e10bc24b54998a164c02a4bc50b259152563b58496a9271a241b85491892e1dac226548f8a1613c2a46c4d100b6015c27b520f9eda057c907548b8c1e4fbaa44c39b1edd521e307865ca90b3eac9a454838a2230faa40c39b224551fe20684e2a8fb1a547de5437a86e1b82a3ac79f28e951ee206945ea8f31334a2f5477881a48c2a3ac66f065951ce2898ba89b97024c6e554718cf219ec2e9546f8d0a1a242e9546d8a0a3642a35c3150d2e442aa34c3ad278950d641d87d4905750d441554678a8e1b82a32c2690cc941362c586a52099518e2888c3ca8c30c2c1f05079a0f219929e8d3d124cd491634a9244a8bf1a54384545d87364142a2dc30b21e54d769ae8f46a88b0e040ba9444a14b0c34852545983de2822a2bc6b70ddd515635989bd8d26178482c4483890626f42d554538d6e514628e8fb0a85b1a94a16544f80a602d2a26c2df0cc5512e30d9406933f1a544cf530f88064c3aa24c50f09c9511e7ea82630cbd511629c94438cfa1b6aa20c61b0bad50fe91e86d2852b024c14a5237812648daa1ec053015d50ee30d82df0cbd50e61cd8fc089cf19d427354378c361972a1ac7f709d150ce0f79074a86313640be8538a85f1a14617542d8bc21b0aa15c697248b132c922542999220e6c5da4d998d2e04c46cc91c2a84f10349a954258a8e)) (q (ReplayFast.packedGroup 6 0x297ab47c50f28f15016a028a1ead1b0b9c11c89f2abc312e4af0568b8c72515ab44c469122156de0ec95b6ad0f1aec31c85d48c2f1a6c8bd848d0c2e4b12b42c5170861357e02f806100ca357ab41c57103e95a0602f80f1056a031219ac38106ee0cd4193814cacff1b640d84ad18bca2b42a5cc10b037652e2ae6c0492b9959f602c84f0acf70e8418d835eace71834142837506e21a240918e630c0556ee34a8697140939162cd95ba9b4759cc7228da2acf3045c08d8538acef18ac8d256758dae06bab39c1911b4559c676a85bb1d2159be4118a92acdb18242d9566b8586094a43dc2b70b7621eab34cc19179a0e845c1499189562642b33c0e7218d59960de80f70e653f4679f83931fa14d06aef86f293434d044d04dad8a323ec26d1cdad0316368a722c18f1c89598e1c1833d07d11e3e0fa87670f1d59860198146812b00f404a565f8c121b6ab2ec2db2751596e0878164acb30e1c0d852c1a5820a2ab2bc4b10a664c7ab2ac1d706da462ab29c5212ca312c498f5385807a4e12b27c521030159369608fa6ac970d4c7bc564987e6128c21b564786360d82b22c1d902fd590e0ee9026ac8316e4544563f9b0a35dc6bc8d7d0e8a35fab1ec037006a0ca4846505f8376417c0aa563b9d2a0d1476a56398f9a1c9ab1bc38d0c1a445a890ca090a8e284a73fc0f7224139f673e8e7eac6b52fc0e781aeac67012c0a656318202083ab17cc73188a144c64451b3895e0ff421f487ba36610dc008801710f519663cf8658ac5b292c53f81ef13cd0fc630483f09eb71b64332466b8aa614e22cfcf5b0cd6167a7adcf5b0d8558ae35290f0ac530b649d05537aa6e4d4a858c05b2162091ab13c49b09855896303865caa6317943499530ac4712c42395621828648e2b0fc9f30a2627baab6d56d13f1264e3059116909718749348823104a0e4442489928ca7194c42585a6ac3b2f6c1d08ba8ac37040410448858b361752419c83311095866238853690474adc4118e12ac2f0e1418283e4ac27016cad35517a16a142ca8b55f38a1e57cc901501d8d5e4072b06c5bf0b723ba257ac60b263509de8a98af504ed427e07c909eabfb03e417584c32be31fb43c955cb807e04340c580ef02ca572c86351c7811a0b44071517d821a06e40b24229851608a42fe4df58ade06fc8f64de1823a398a39bc03f0e6d22f61e986da91170fb43cec4e108211c0e31c95f087e316542ff4217abfa1ee206dc62d0bfd017674d83451db500669a888a1271e584c8e380db0a821bcc1c888c30a861524285805d1136222c18a960d0a3622dc45e94b7114e37d40c48de1025a04cc19684cb062a1a5c35a87950f3a1e8481f87030fee0d2cb029353042e05941f880189bc337847cd4df5916e226c8be93d09bc34b6493348bd9186150c45e80d901ae03240368069041e22b41db933b111e45f40f78df50a0a3782b0ac50b26b9584e285961191ba2284b05d35d11354e3eb05938eac1f166c8ed560d804e006c28d814cabf757ec06d538f91c6230c2a3938ea37b1a14341817524160e048de560baa96230a91dc539063648eab04c38106e55106035806d288157f63d49604a38f230c8e395fcac0f04c497841138226042c2725605862e0d82b01c4cb0a0d57f6afe88dcac03102422555ff82be4122afec8c301b61adcafdc54711c557e628592fa9eb304c47c54e35a4d23d6471a55f786360e4c1a555f58c260c1432f55f3a45e217a8e8c37f23a157c6036806b0bad476e30691da90ff1b5443f5229857648a2addc6072b7546660559198aac30e0cab04f8383be3e0a4e3c60b138d56ae1be95aaa7371a5c9cd501b80c2406a1d2c1bd0749249635c8924abdf01347e952438d2a490a179c30305e6038a322c6bb0c8a1bc2af6c2590ba957ae3078632abd316cc11789acabcf0e2436d55e58ab2160aaf1c2052bbd0f2e17383ca8c6f18d431b55e1859e4ac2aefc3b1075e038aaeec5530b0553061bd94c0abb715147e744958112023c24a55d98116023c29e41a383461b6aaebc4690a7955fe0458089018e0344abf55d58d061a1409355d385f257463188662ab9f183c34d8f64804b0e0406880d3077e0092ae6c0fb0161165e2cb841f0b654b1e07392c6ab971d3438955c981a2159a2c0c5690b0117362e6868cab8f0e1c10181b4ab8b15042c055c3872e28521dec1df07795646a61959100714f6e06693daab8307347f455bf836a06c408b9290ab7b01640a64bf397e6307a122c03902e2532a119c24504654fe61cb93f920a556ee31585fea813022c04683769d5f50241454dc99d5e3af41478dc8ab733fa40d855a7811e569aadbc1df06e52ba61cd839715d156d60b9957aab67159c29d55b185920b3c2ff55af85920a2aad6c05b0b6544a60229128ab570c7c1a055a983ae3fa2ad3c3f7007156962ca860f0bfe180c317948b08e5100e201847298bf152c2a38c5eaaab032caaa53cd8d2e4f32119c38b04654886357922097e72fcc1c98bc2ab4716543078da70c06086cacc55a188ca123aacfcedb1df21b7c77e4c3b899e132c61d501da6924074910559d82de14e2ac8c13b299f05c4a67423384665654ace4b7996f25642acec1390681566e090868cab33180c318828aab2f04e401c559586420c8c01c4f4f8d463d3a9c8c6a32721564e16c825aab23) (q (ReplayFast.packedGroup 6 0x1f5c39987e3098a07a42a48511025d5bd615d87890fae4652b79cd81057603e44c896f19afa5bbe12f8d82addb12ac2fb8d94add749f46bc56698c9e5baab02c64b1b1937ae90d96048f1f0f140de878e9b470e3404f81b497e718446744be793b2277428989e49703368c6f54af795ee2dcc5bc914317e52de6b348bed07262ef25b9cbb718260e4c5f34af796f22bac8a18af395e62e041d08bca95e70e6c1cb8b7295d759a41cd839716e92ba65758ae915e60e4c57b56eb81f24082ac5d5c32b16292aae1d5c314512f265bc8bf296ff2dfc1d08bc8add303bc0f84f9986fe3e62b73d14d144d4f8e9f18a68adcb27bc4e7813113d1406607990192c4d4ed624e93b4adc7042c80d56e18aae45e26a3cd591a8e16fc68c56df80b610c2837c0e720dd5b76028814ead4f015434d869d2d4d4e3623b9627271a1f92b53c3f72d4d589e23b96269a9303cc80c84c49a27344c2dc85bb1a91344e68d85b71a255b6e82e84c2adb305ec84d48858d7218ac4424f999f32075c1b855c3ab86285a9f1d3e31425481626692050a495b5e1cb839b16e12ffe091817e97ab2e745ea839317fd3e2e30395b10c62197a273c13109ce3e2ab68c1432da15b563488f6eada71f0483256d187164bbaa24c691025d236e2659448919f023c046808b06f21a2c29e412b91b604ac04688ed119d235628b8586919f233c72285e111a95b3e21f8448a44b145c91256cd8d463faab65c51709e5236e09588ed119e179446d51d9a3b2064a4d0c9a11b715b2630686daab6748cc01754098c2219727dac0d501a2023c04595b29ed30deca0449498c323da2295cfb50a5522c69198948825722c409588e0a7bf0d544755327811e023499353bf807a17acb33883d0e35470604984849c1f1abc7f548b191c25b2406980d1011200b400e808b277e5b2c70781ad070204a40a683b71bbe470445888e71156227c46088a51f36152c9ef8794a38342d48e0934cad975b24b6589051f615b2e06880c70a3a083a9dfd6c901a2031c10393bead93034c068808d01161b2c86686850d6e4ea29dfc01d005a051c9df92dd0a365b229dfc01d005a051c9df96c9a16a034c06880890116224c4739259114a0efc458839b1b494efe44f851b0a3a22ec46392670ff21e7c97888a4a38303540688ddf0a3215821e6c1ef0799433686691c093030eb417e802e92d3034c068802f076d254634293be91ff022404581ad12a223fc4c0896882570d5409556c7874240eab62c7dd08bd4c1606a80d3011e023498256c3831a07caae4c0d52b914706b6191c1005d5b0e046808b2d8547061c291c0ad870dec1ba5233811a022c1be9232ad831aecaf5c59b2bd55afe01b803506515af63099116ad7700d426b96458a7a591429b42f3871a0bcab5cc03902fa532ab5bc595006a0a1419391db22763e64259817d08e55ad614e876aad6729f425f8a589f1b3e3470956b18d322a3ab57c9fd143604c44e956ad8cfe1b5c36a808d01125024158802e9c87390c0174b618daa19925afcb6316be178c5b056ab8a663dfab54c0f301e234a284bd0970ba937b63548ded269152ce339832c85e70bcca5956a7891210c2b47c0f300e5518e23c927ea447142c34d94632d1e488cb52d69d2d472a04b50c5e315055a3e289969f0bc229daa31c50b0d361a74b47922329061784a31569f8a2629e2b4ec5e52d371784544569982521b5c34e869f25de4b72b4bcc492d2b314c2ef8c4ead27177c542568f8d361a74b4796918bc61794622568f8d361a74b46cc470bc23132911c6d524455626af0865ca447199491185869117011c4455587ab12561c53f568b8d5e0e847f556878c1a166c2ff566d8c0e4602aa0ce9f1c4e0d1476f540586a25182918c1d3039a50ba8b0c59b124b18e42ff4221924a29dc8b08a7b044248c453e43678d264162110c2210d321b6c3de86bb0b3618e4b4596870bfe1bc412c836722b14ebe34e8f68a3ab18e42cd91d4a46317943499404a3ab1aec2ea50ad875a0f827dfc53d275e14da110c60b044126161e3861b130908864928a7714a2088452f840d215a29f47df93530ff21e7ca898a1f26922822856c92514ee29441108a5f081a458453d85e51f7e1a9c91893a69f7f142c28790b514f908868b08a7b0d763efc34384d1215a282411086390c1a1bc437789f30722077c2b084b10c0a3e9c1d68a41295a287a110cfbf09a21a1c11050ad9f7e134434388c7118642b40a28f4504431aec31c86f10dde077c2b084b5096217741108604a15b134434586870db20d0431c86bb0de21bbc0ef825f215a15827dfc6d522c229ec4928a770d76231c46191d521b229f42f28419085259b450495950d1a3efc2c4813d09e6142caa0566d881220b2af5c6390ba54756278851b124a4584278850b14f629dc34991d514f94cf602880b4a2c3181c3194925a7ee249411e8a08924b230c463892514fa287c8b094e514bd4586213822f047e4d747a2850b1f41249699e95eb14f6294485a892521b2142c30d8a5f0996458411c89f30d2a517c429847d0f060a628b0c69522c14cf6af58a7b2d1a290435d86cb14fa59b411e8a6b1412287c3548315267a217c362850b0a1e297c21384d11f4150164389404acdb164cb4784092cd95a3eaf58a7b0b265a3452086bb0d9629f4b47966d084e) (ReplayFast.packedGroup 6 0x93a1ced0a91aee00d40ed8cb123223614b7a80b7018207240dd81c11b2235ec6bc8123024a465c6be843f073a17141a78773a1de36521cec2551b020b1401a81db196210fc2da85c504a636543b9864f0fda1ed426286290ad60e728cbc2d7232d5bd68548d77021205528c8d0a91aee04240e3815484ab42a46bb81092dea0b3c16582cd059236546be8d851afe364c2dc82551ff61d248c856f5a15235dc1628109004e00b40ed80e32df603940828d5b1af606ec0aa901b0e8e000c38b90c6a32f00b401381db01c642a46bb8035196207240dd81c11b2235ec6bc919702465bd2844d0891b295bd62e4843ea77b1d3c3b7821526f70d1412750efa1de364a431c499096e12e42598d891b22362c2918862a50f43e46c652158b72364a854c1db204d17366ad87010b6e364a2e4c5c90ba21a32162c03319620acc16285cd1b2a096c8548d77023e048418150a9805a0acc01381db0b9a365401982c504b618ec07186392152362403e81db0a0a364427f85671b1e15f4b8d8106a1530b1484485cd1b29422601a97128b9b0b1415d971e8b8f096c181c5c70b990b166be82bd1afe0b0c6c2830306da42241628d9503b642a46c891cf8dda447426c8568a15335f415e8d7f058a36542fc8d8b05863614181836d1af20d6c15b8d8103b600b415990892df6356c01391711af6030c0848523239e1d3c3a987150fba117c0048814860735f415b8d8103b600b415990890586361401380e3057a35fc0198fa706060eda844cd7d0586361415981db21120f041628d950966362c25b8d8907e612e46c882bd1afe0b0c6c280c302120d6c1b68d79239e1d3c81696f4a1130b1431f8d94a0bf06fc844500589420b1c396481581de431a160c2c104f1076e6c690f903b6127c6c888152e5e356a40ac8151b125c14b778d7d1b1a076c24f8d9103be36140ee8d77068a074c6bd81d9250e43e42b9937b20bd076e8028d8503b6077c6bb8d91215213f46c750a9a77a356c40a970aa00b363487c9005277a356cb8392151af65bbc6be8063036e0b0c0628767215235dc0ee8d910ae207dc9bdc3c526f542a6b778d7d1b1a43e4b8381b7058642a2b83c8151b12020c6bc81d503b25c1a9decd8d21f25bbc6be971d0106000c0068d7903aa075c6bb8d85277a4642b8ed2151af6363487c90052dde35f40db8caf2e5e01d46c882c3056e15c403c87170ece3dbc0fb52159b1a43e480296ef1afa06dc2a481cd03a2356c6bc8d8501060b0c03a50f981e65c8a802d72321f25bbc6be82c3049a3614802971ca1f316d487c8d8f242a000cb9550f9902a36240db84411b0e010484180872e4d2056b778d7d2e6635dc0ed8d85058636340e78d7b01ee43e46ad849d0df616fc6ca8d8d2e6635dc0e78d7b01ee12740ea8d79010606dcb778d7d00c6076c6c282c310421f8c0ee8d910ae243e46ad84c108ea422432480c5102a037c06e85b50c8e1b742a785210a46362c841931f0082361a87ccd8d093a5ccc6bb81d51af2020c0db96ef1afa018c0e78d7b01ee076c6c282c30e5a40b40ee8d9121f213ec6c757339b1a1274b778d7d036e5ccc6bd80f70a0a36440ef81d91b0a35e494382c3068a020c80d50f9888e364c87c8d86ae67074ca365005a00a01e290ad6ef1afa5cbc6c880790e2a48546c281db09fa35dab95d6ef1afa018c0db9015010635e40ea81d72e555cc62cd85f90ba95cbeb778d7d036e07740ef8d772e5b4dbc6c2572b800a3612b94c5f91b155c9e8d98d8aae4b03c4b91c5491ab55c6615d9718ae4303c403c571d83b6075cb8e8d76ae3f5c6c6c0571da02635e2b8dc2631b055c6632682eea5db208400392eca1df01b409580e325160acc16b82cd1afe35f46c0821521de09443b987b522795c5e0799082ae2b14bc94b57138b9e5c4625b843eae1f0414859445d89360fbc22e401184ca00446c0570d84ce360ab85c4451b115c2607c86512c4d50d6a1a85e8ae0f35dc6c884fd2e0b11146c750ef825616ec2dc8d8921de3652b81c56b03ed566e0ac811f2b355c061ea8db6a113127c84456ff80f2356ab7ec4a11b1944760ef86ed0bf24472b7dc0670206038ab7cc1bd05722082b7bc085057e1cb2243c0b90182127424d849f094236246c58d911b2a023c8d995e1090e3602942d08d25095bd621b96eb8b76364ab35c1c9038a5bac6bb563f81e6431a8cad195086d4dee6c0826f1b0546a607c8651098900460088d92a32b50d42f35147810a4dea801cd7f24f235e24c8c0f9058a26422a4c26d1b051166001800f08b1121e2da81d3096a01b42e78d7d1b260adc095863d01c636340808d5b0a92121c6c54549810e126c03a44878202356c2e78d7d0b6a074c65891471b0a15246bb8487068a361cb3590032351451e08081d3096a1bb48608453204e121e2e78d771962121c98685f90bda4654b1f44878b9e35f40368d93025657846c082b71962121c6c680f9232a36140e39146a32b074c16d86ed117a0efa8a3cd850b9e35f40e98cb10a9200142218d5a8a930564972811f0b8900160028d76873b1b742b341e9a28e0942008d6f5245216dc15d849d002210dc3ea881723290046008864f057603e42db849d00ca32bc0f487e710821cb426286290a921ab41ce903a83d3004432782bb01f216dc24e8065195e20e42f491950f6a))))) (q (q (q (ReplayFast.packedGroup 6 0x71c6c2800503b607046bc808b00da07246c8914f0ee501d62e38d7f011a00142df8d8900da117cb778d7d056e15246ad972500be076c03a872d010e362c25780e305aa36542e685b508b11736b778d7d242a234a2e3c00508be5bbc6be82b70a92356cb92805f010a1cb403ac5491ab601d422f40059b1a171c6c8845f2dde35f415b97250a92356c85480051b0a16fc6c4806d0942126c6ca8d8b011e453a2e3c49f1b1916fe6c6845f2dde35f415b85491ab65c9424e96eb0df512a6020901888bf17346c043cf859e43b2168c5492dfd0b2e15d872c858b0adc24e85bb23521f9c816876f2281094e24e90f6849f5c6c25a8d81087e0fd46c3804107fa362c80c820d8ca2364a03ad72521b900166bb81c7000901ce9b78d7c802301cc6c480b9250e01cc6c490a91aee13fc6c780111afa0f3c6c880751af2009c016824f0376071c6bd8d850a9215f422f8d5b1b2a08346c689911b024ac41ec9324841b15f406680e121823dfc1d781730419093e0088d7d00e636241298d85049e0b3416982db1b0235fc6ca8085042a4cba127c2c5049e0b2c6ca42c5802235f41298d8500e63624b7580111afa01d46bc90a91aee01841628033228e35fc1b6927724f24ab414683c31fea3602129c0731b1242a46bb80111afa0d141298d95049e5bac162801110f235f2129c253002235f40398d89058a16fc43c82cb80e636240088d7d0b7e186c1e78d9100ea35e4013802d03b6021404388d31afe362c258853301c655542fd93fa84a700446be83cf1b2201d46bc80731b12076c0708253010a021c6bf8d8b05aa14cc6ca85690bf616fc9fd88d284a700446be90a91aee0184162872d0ede094c6ca82d51fee35fa129c0731b120b142df825280230f3c6c8801105a235fc04282c505963604b9290a91aee018416b8d85038e1ccc3ee85c710421d8407081db095235ec1e281c72e0615822e3c0751af201cc6c485210a663d746c544a980220b446bf8085058a0b2c6c09725215235dc03082d71b0a071c39987dd01c20f3c6c880751af201cc6c484ff1b1e15f41d38f7f1b1614847ae401180ea35e40928123006632c42548d8d0022356c0398d892e365bca254c5c71b29004603980111b11117e25c86ed21810e9e25896aa849f021404397291afd01d60398d89215235dca368749074e01d4854815f2baa01cc6c4824f0946362cb7685d8849f1d1c6ca824f1b0a1bb401687491b0212a401381db2e4a117c07190a91aee07040418061058a0424395874d07820d6c0b485212aa9093e3a48d8100ea35f48548d77068a093a3a4c7471b2a01d46be90a91aee070404180731b120b1408492871b1a12746c18505203636441a297011b09117e3a38d95215235dc039845f1b110e9e3a38d95215235dc0398d89074e117e25c946c879f01cc6c490a90a0a35da1d3c0731b1242a46bb81db02be1d1c6ca8d8109520e9c03a8d7d068a36146c1946d005a009c01a801f0dda36dc1e083cf2986473c1bb43a79b02093c6c287471b2a42a46bb80731b1214146c8894d225d093e25497250e8e36548548d770382020c0398d8900c20b14013802d03b61d243958731049e1f643d9850509fe35fc6c88d8f10c6038c2fc8d8b07e6117c29095550ac21b742be83a7078a35ea3a4c07301723622254d7250e8e365403a8d7d215235dc0e080731b120b1408481db01c20b6c16a8d851afe0d141ae93bd049e05a425485211b2219042b44747a50e01cc6c484ab00ea35f48548d770382020c03082c50e623fec2a4932b25da356a2e6c2691b0501d601980750b9a5c946c082cb04b5173603a8747215235dc0e0808300e6362416287491b2a360c13385cc8e9301d401995928e8f01cc6c480330956564c6ca47018dda5552127c0731b1242a46bb80830382042416284ff1b1e14146c880610e621ecc395874d22a60d7486d8189074a0f0c8618d7a80eb01cc6c48075017312746c64075a50e16d48548d770382020c0398d89058a360c13387011ab501ce8548d7700c202e4658807300ea35f41278d7903820b1404192870e62205c6c985cf1b2a16d4b028624849f048c09285c880eb15246ad80730b6a093c8548d77068a01d46c28d83016e06ec0e08d7b1af20f5c93c8d7f206240448814075a15235dc12783451b0a0b1403985b5017215246ad8d830e8e36041ea8d8d21f2451c6bf92791af2020c03a47478a92356c05c80730b6a0b14b92845900e902e605c8d5b049e42a46bb87471b0a0d14b868d7c8e8f02e46ad8499004e00b40ed807d01c60b6cb7e8d9481731d1c05c80788e8f01bc24c824f215235dc013871120223634250849f090e36546c887491afa0d143a38d851b065c04083474780e616d412790a91aee009c0ed8345206236149458d7e80e700d4039843e873b010487c90190986362c23a930c84ab1c5c03c40739b1a43e48548d7700c2126425a8d9103920b142578d8b010e208438884fd1b1e11042228d8700e6356a127d0a91aee0184162824f093212d425784b71b22362c6c68d950392021c87c87330fda13f46c784411b0e364c3259626849f0e743a387170a92356c1278d7d04aa3604b9280788e931284844425584aa5bf4844424f8a92356c1ce87470e2e1d247fd82c50f6a093c6c080b904a9093e162824f218d1ed68d3824f800e) (ReplayFast.packedGroup 6 0x37366e686830d914da63d2834aa6c7517492f94a0a6c3186498d45318d161a0ca5b8531185d4d562888912a6630e1c997c30903fe0fa2995c5472d8d45e62ad9178a5ef1ae412f9330a4d749ac9a952ed88a6441422852e5870e462285ec1d321794b4e204843308914ae60f789a0a567045409084f2a55f4b9480484f29ec305847b0529ba5361b0a949c5e529e94a1e34d9354a4ef1034a13926ba7fa169a932c2d904e1492620695f28f1f03d43c752178eae3cf41b8521598de058456f4f559eaa038c2ae93409eab156c8b3429981263d5414c52118c724694302860d10a1483e1c0817529c5473e2ca919788464d6a8c8c4691f7e13640a4805900a2271a419c58b27d620cc2e051758c0617f416a86468ca71874329515dab1219928a4c1a707b6082a3bbc0850eed1d5e16b825a8327064c3ab9510a11f423c37947f38fe60d2a8a3c6a920b31a4482c5141875a423ca5b50ad86f642b289cc6971f7a3f7c97b87b90ade0f2288dc49d0985440e2869264a1f701142089639012d43e61ea86872bad43de28889caa0a30e5c82842fb85f60832194d0d32271088e11183288f1f1e3c43550ef86120fa286dc2db03be1bb486d86ed03be0b6c25c856902ea0f02876c1bb03e5436e0d8965926c1196e32d86daa1870e0caad46438d76155c32186eea11f0f8c1f095e10de13db67b6867591021ea4403867506c138ce4a18e328fa303b401e87d1211d42a601080330291422616b9158a03303348ae5015827e04e42ce5003867a4a42800c9e114c604c45064ffb8202365a7fbc6bb0de53fd687d86f29f8b11dc7f24f5d9bea410440a4ecf9cfe40048874737821a1cda764c4a525253abe0d88051035d36de02b80530365368e30694149b2b0e1430991889b27045c0c04d91822e07340c04d8f81fa363602880ae9b1753bc1a04d898d3e56543464d878a8a49aa642cc5f1909361630593689b0719e43bc4d81806e0a2c16a93a2877717941dd4bf38c262fca6bfc62d0de135f6af4823f23f935ee9a48fc5280d35e6315960e8c6318c48a44d778c5650226adc0ff04e132de348850b26c532c6b4f9482995f023c25892ae97b71b641f04a2b94563cbc3268ec89457192c3278ece9323151c62d487998ba151c63748738ff629f42868a6690c70764a7947fb8a22551a3cdc3872421066665b81988ca7177c2c586528ee71c44b3342bd857a451a148c2910f360cb23a3c69f2bcd173621084f88a931aec34286830a921d1c2e685bf14d60e043fd850b09e61dcc0a18a772a7e28223fdd203099e483a2e6c5cd14611ed630685fc8b9b1d1c50f85490d761a0c2e687b48fbb1ce409b47b58742561c7e7887d1102142c3cb84f30252050c7cd8a088b9b287c2a483a10e8e1a0c2e68fcf10fa2204285879709e65884a0594d28b9b287c2a483a10e8e1a0c2e6850b09fa13ccb1094d302524b4a2e6c6830a92173450f47738a1647923a3c74714bd1736901885f0f5217323a3c7730d0615243428a1f0e8e1aec2df87b50d0218249fa95f28f6b30f45ed961d0a1e480c43e885f0a821ea4aff85388ee71d1c2a486850f6a30f462c850f0a96480c43e961d07021dca3dad5470a92480c42e87fb1e96287c46186a10f6a133c2a5936b1eda141c30d8391074210cc2eb825714621a04342838106e618242fe8171047e569c2d947b590be1e5c11e934916951ece30d827307e116fe1c085be8ee730f4aa28c588e93182414489ad22c91d1ea8c885f0d42551c36246fb869a13f47e745cda0920e840af921710f9171e901839b10d23d3c3e0861b289a0f1a2dfd20b2ad256dca6a45498d7629fa243d0272ba9117e0ef856688b31834142860287ab11a48b543a7839a3abcad5811729550e7630c958c869f127c0e5882085a30b6c95942cb81ea0b2a127d5c32b160e6c1d08a2a841b0e1c1f241db81ee45d2060c0552b4d02e632384b30c0501ce30591a4800b0014b784011a572368c93b40059b06001415b82691b01001600280c9002201cc243834e80e715240398107000901ce00880c1215235dc00280e50a92356cb7e8d8d1b2a127c0398d911afa360cb80972c80e702e46c485491ab6127c2508d911b2a173c1274011ade201cc8548d77000a03942a48d5b00be32bc00883c305a21c4438b81db0ece35ec0dd96e91042020c92441db87ae360a008c3a71b0201cc8548d77000a15246ad845903b607240dd8d911af60d3c16887110e3640443f680111b1226446db8d94802300148548d77037635ec1a781c91b2207046bc80cf0192031c2a48d5b00220f546c3820d07390f5602d83f50072084c12885b522090b4600280e505a1076e0ed8004874f01cc6c183d5074e1166042808320050e9e8548d77000a04146bd81bb03b703942a48d5b00be446a039d0a91aee001407285491ab636140e380732e3e001407285491ab642a46bb8d85038e01cc8548d771b0a071c2a48d5b00be001407283a710421c440ed8d8708b200ec10c8005019a032406385491ab6004412d85b50072569c1fa8d8b10e6362222cd0a91aee36140e385491ab6017c00280e5074e40520edc5491ab601040ed43a79b0a42a46bb8003001e076c388901126f65bc20edc00501ca15248638d5a80eb15f41d340058b7e362403a8005096a59ac6c840058b7e362403a90a91aee)) (q (ReplayFast.packedGroup 6 0x210e23c88429c4f3bfc77485051c4d3b3632586511d992d7604593ca96ab19f433f812696972d545ae8b4a9e431bbc1e04dd79bae3c8c23d8f20a047020c81151dd8a5e12c42014e6f82c254aa72bce6f1b7a063472b462989420aec32786288e871d0c3e38412a1331a4c34a8c48a0bb126c23c84c120ba026283bc6130cc9411628b84f89e2f0fb48174f099e2e141427e8f089e2f3c2c27f8f16a05f0194255902e9e9b1a34796c4d909ae00e2719cbbf18360e4c5f74d9b8d0e556a4a1c9431c66366c23e8e389e4b186424b43a5810e0e9277ac6f10ad13ab6250864f09893aa62c381d30afd390622c84b323b53206640850d18a5385e5b591ff18a921ee24e887a9c2338440dc81c11c2d38467208e108b4718342d182830bfd38d6863944d007e001270ec37f050a42626ffc50f14c937f60be8dfb89b2049a3bec08d0ef92ac6041907686d7075c1b58bfe954b2ac45528ab696bb152c5ae4df98a9631e2588c3ad10ff0dec1b847059e8e3d34a03406380c2018c70e404f809e10c21e9c1d102021c141e982088bbb181c32f43d382be0f4c2a093b10e0a21fc822810103a2019c2a8853b0a723fec047847108d21a0c343868b09b245c407182d10bfe0b5c1f886d9068215fc7ea850b088a1774588921f2b1240042f08e34962346840338005009a00e41098ead1bf23bd46fe49a99e06583474f477596162c3c5898823161917c62d084710c090f4e382810103a2019c0af8209040e0f4c3ba85510be20ea407192a30d1657622a8c46f0aa11dd61d7866b1b561a0c7aa45f182be04040e887050412081c1e983d9078621fc82283910782038416982db05ae43e41f891a113521b5430686070be218142388b110d061a2c26897150682013412382130da21754a858ea9000a37ec6ff80eb051e1dd2754d21f2b1240042f08f251d512c460af81010a724314279807b162130b64f18131141d2c468d092590862112421f85d50d424de4b3b8ead0a1e2c422f8c6870be214f24d4c2db05a626a243fd045020207441c880670096082410383d91e5a576429e85390cd6453c2378541195e431416b887f1ff626a68ee88bc90ff040410392590412078c36a860d0c12181c305887f0bea17c44d492f30886175c6168bc49353012c09481492b061a8475693792cee2c444d4956c96233bf46e48efb10fa192c5885379acd629a4532937914c159de34a9673a0762a4ab35cc572a3631224d4c50f0996279452c8a85081a26a2b34ca1b0a1e289a796c4d109b20522382c10100ce057cb3590f92ce659dc047847105a23cb49d885392b6a1a1c2ff86d90c1a1c14a7191112c653cb60af966b00ce0404b3b8f2d0cf617c445e81d12cd2154cb185669917a1b6c1c083b89e5b057c03381012cd659dcb39808f03a2038cb349631075e159a763cf2d0c9a3b1a64bcc971932177c648566982be59ac03381012ce659dc04782d10bfe1b6438281d108e2080c2a990218772530c9284ef581da0a3c81096690ca23c0a756cef71b8e3ab474c8ebb1dea16e43b6c28f0ed959deb3981d10a7614f4343860505b60b443768fb504060efab39c0d508de14ec29e914f0d0e1812b35c10100ce02347fd846f0a7614f48a7868709b2135c2fe86d90e0a086c01c45518aa214eab33c6f12bc21bcaad0c4172b4158e604282b50e5958861d6820cac3b199424980ff2739581614283f0a623134c26a953c905710344159310abff13ec27e8e2aabe71a4c369539d89264e7424755ef819e037c10355e989664c7aae5c46900e5085e0af82168fe71fcc1e452d9a5b24b7a3d3c1ef02c21e9aae2c1d903051e9e1c987a72a8d570e2119164ab4f18e48d24217842e0f2258ac545162926862a089a0ab3312cc239555582c255524d0c1e31341564e0168146829f00d4011814ea23f18f48d24f6d82c2133488f96469eb30c547ac4b1582c23db2551cb15154604c45b64ab1954a2ac2557c22b046e00e2552caaf15820e84552558d94ba04c4503558b83c65712999d33325bd4f4e26693d2ab13299c4f281311421556e093859c9d4b3a943b68eb2aaab446482455478726591a557c39707262aba5abcb57153a07bc59842bf85860afc7464a4794f6291c0f789e2a65332049948adc96e73cf412d82d907e12bce5798b72a08f047c823554587423f3a5e1c6ad0d6a2f0a62fcc5f18e103a60dc80e8a423166c90848338bbe20caa9fc1b92b953d760208f5ca6f70b0c9bd53b581ee4ed2a33c6ad28cd26064c090ccaa231194b5d54f386fe59caa6ac1bb2dd152ae0429680a13f128484f51ab81ba46aa9afc4a326bd117623b845c9ff7019c7fd5483896a4302a36c611091d513601e9666a2fb062c8be40db8c0e036a8e3c06b238d009601880249b1f06946c74d91833636428b2c60922c9509e3039676830f07540c3540b80ce57ba122c38104894c0e30395989e871a5c7a143a581ea0e9241fc697107d46ae1d7930281e303c48d550e1803e4382012c01d00494ff69d08270a7eb03f48d653bd8d221a5c5a9539581fa4e52431c53310c53f4e02b8fd281d303a4b6153af828e052c02c924e812b0a3c04a526b80c2071c39843d187a21b6a7e2c58b0bc2143c9354525899a2164a3c880d1f8a14923bbc77706c94dbe2c595210bbe4ff498853478a8e4d1a9b5c613275d) (q (ReplayFast.packedGroup 6 0x645ae565f803259da7a6c0191e993cb600c8f2c9b3700646cd5141803245027e9c0191fa54c4600c9310acab0064b334aaf80322aba810c01920413d5600c8f54a11f0064847515d80324572852c01921490ca600c83288e9300643a44caf803232ba94fc019253d167600c859ca02b006480a4d898032362217dc01905f518c600c863081830064060528580324a12b09c0192c250b4600c82d085e70064179564d80325ae28fec01923f9429e00c90a6a9af0064a6b52238032488aaefc0192bbd578e00c95e28c6f006431b55e1803257826bec0191af9091600c8244ab230064ac84233803208ca8a8c01922a1565600c9594a9870064a6154cb8032532a4d6c0191359365e00c8d968e53006439452b180324ac2945c01925154a8e00c92a2a2e300648b851b1803246c28fac01923e9444600c9110a29f00648a74f8580323e12071c01901c500e600c80389e8b00647a256198d3e5a02b08c38123e1582e46591daac0307bca8f55fb8aa6479a8bcc2d31afd0c3e00c83870c5a181c72391f10cf245e46bf95df061e198285dc62d21761bbc34186810a7249e406d55e78d3e0e2c8f848dd8c5a154c45088dd21761a0c06d92790cd53ff62c586b11ff9462e8c5853a9e7f551c79f815f04e643e2a3bc3c704e60b7c4d9534180321aec3219340a82b1864a0a53a7a8ee4e9aae0c6850d120c846bf8fa701b5264e1c38992924b182c492559787264a72a9ec6192bcd524e3059336a883155c493539f8c164e3a9ccc5e501ad4e3e34f86da85eb0064b7082f484530b4c11484032c994dce07f81b0905b458c41680daa6a35b048ea91678ac64842201c683080647748b3534f8b3618e4302409d8032575c0be91e708d2181c1b683290c02453c04e8492a5eb0a14a498458a5974b2c1b695d6a597182c23483d50c02166c897529ba3ce5a24343929aa41712e42b34e2380320df40ba8e23241604fc7ce529b88d20f54b2a853aa1a7006479696190071388e18f837d02ea5a246db921929c523762a986870d0214dc2fb88a091af232c34648d1864e0c7c0a348cb8032434a45bc6392c1d22862a986ee91370064a9e484b803208b4a9e85a11e9920b62d09622891b181c96543d1a96e1a0c9cf853681930284249406d8c723942035d5c10369019e20e84f08057363c0d281470296046c7e1402786da060a00dc019027e565a00cc01900360d5c01340298bbe212a013c027271e006a013c01b0a3a3de400dc8d1003201ac1c394d10032019c00d80290056009c21892f500da4dcc30583d0804f006c014802700da08f40a6406d80da019c204801925ea0c2c46e88d71136032441688ca819300a445b806d00ce01ac97a801905fa032400d84230162571c9cc961080db2344036806700520064035838725ea00ac00d8351047a10c40da88a1091a0f42468c029003201ac101851f26a101b697a801900ce1a6c34f84090616237446b88cb105a226a033c06d00ce1132014c06b00da019c0148e232dd62342711c029003201b4033835111a3388c2274029803201b4033802906a2388c22840298842109c97a801905fa006c014824725ea006417e801b019202c40358387028606d41ec88a191ba4a6cb6388a0911f17942cf406b91ba01ac036806711425ba4b05406b91ba00641a8888f00d601b490e8951047a1a4497a80190616235c4658f8d11a14a6e97a80190616235c2f2823d1195223e44788dc912f0fb4208488f804e006c0a4801925ea0c2c16f92fb0a16235c44b88cb111e1794468944125354bd697a934ea943182c96a534f9136228446e961526a14bd600c806b00ce0d441384f099e120d02819c38720650c7618e8854a5372374450929b11ad225e0368067112d4ba618f8b109e131a2c2794703828613da00cc0191e121afc38183589ce71a6cb2f47038e0623447398f08a34f404438891a6a287043c29081649e1323749a8934f003139ce11e904d1195256634584f6915b02c40d6470380321c0c9a8934f11b91c0e381806b00da175c30d93510a1622b44ac87051141256628592a112b138663cf92e891c73c2471748c38a225122453c58b2735223e03680672c02450a108c40922c90366287953681af1a9c82c401980da019c10888b70032145c22795fb11ba084445b8409084e232c8a188d10e06084445b80190a2e238c06c88a080d3081c46a401981ae032410788c3042222dcafd88dd115a006487b885f0f5222840348143071606bcad5815f2a8e229a034d5fb11ba230c87b8867103e1444456888f03de01a4a504211abf6237497a88a080d301b403482111c3214147394e2b837e07ca6f1cde31c0614147044e238a2e006206cc8ad01b2035c1cd83bf1c55017602e8e22aa930c7caa456eb82860e2c27b963b8d160d02715c0691c56387c27f8eda9c5701b403580691c5557ee49786d12bf6230a715d63b1c554e3e497938ea5371aa494d56e98a161142b63c06b00d25502b61c42722c95aee2cd863927f55aae35285e320b15a7e6c2868723cd38b67848e2c8b4f162c2ef85a6ad030df48aa4f9d8d163e7479652c18d1a0dbc960514186f60eb4a649140acef577c847566b8bfa180c16a92c0aab7590c814934ca7971e94afb52558c2a49529bcc4232949479630d8d7a9e471a0c28d91e489db1a74ac184ed1fa5) (ReplayFast.packedGroup 6 0x3d42bc0c421245951ce7f78586a04351cc5ca4c218b265ed21ccc245204200e21a6c5111841054e1cc8153069950460f19410889746cc22554cd8a2628c2232c4650a794f86a3e8a3ca3fb4f8451e4141828204ec8fe502182e253348104c2d985a2992ba2cea9040d5be607b94b8915b409c93e90d10196073c4564703adfe1c0aa2cd45913a150764ef941d148509fe016827eadb35b44bc54e23875a5b624a2c9451c453ab607c8eac97871a9c5e1409581ce02528a5c0f72295535e07b94d6aa935b44bc0554387025522013c1d7004d4bd61bf92f4a1331a4484c538d89a6550a37dc6ad0df54b3624d938c91ff4b3447f511d897244723a4c08d0e911f4623c87d0ac9b03d4b7c41db837e076a467c8cf2c995a0eba28a8a8c2f03f430b52238256488a8a5c49d2295535e0df9682a9935324a6b57c9a1a259da90ed0d102b60c8c90e57c78a1e28babe2c4070d061762be1c05908615f068fa81aeae6b1aecb9a57bf9d9a4bcabded1472cd15cd62ce9734addf08b411d833d2ddd261636188690f82219438582e7130a53b2bddc50b0b0e21cabdcc51f1df516a62c485a8af6f21cc4894ecd88521064b868f452d953b1e7668ec6ab8f080cae381172cb12f8e5f485e117c55ed635d8f4cae73032cb9c57b3991e178464a57b18a2e0d2a939c1df21410a9e1539272aecf0d44bb357af8b3a5cba607cc0f0bc23052959d2b302b55eb6b8a9300af575554538569bad362a0abd4d2a114495d9e35d86432ecd2b4e9eb8a0495a32b4c2f18ad0af4f144450f4ad395ae17845694b418a22143c5a057a5976617845dc52558d4e109ca4c925495874d245cc48db91b62b0abd1c511175931ee63d85e10a2231d28f4d1e9188931ee2888c7a96ef0c545bb57a1950e28841cd8a42af3f144453b579dae1617946ff579b973217945ca5799887e543abcbc6bd2b0507861dc820b03c15e562f08aeaaf27151c6fc57918d521a945d85213a4260dc2b9fc45108a610ec21854cb82f65cfa5bcc17b16f214ec34595b696f305ec29e427f86fe00d400f94d7299609fc0bb80e295d72bac5bc578f86b24ff2bc6c6350cc519b6980866d0d521a94a708b8f28f62ec24c8c54b13215e2e1a89780976f2edc2f08bbc97572eac2f08ba8a9231844210949121d55e2665885e12e815e1e5d58513172d37f61938dfcaf0b21cc97d415186d6075c0a88340af0714445b8578182860e2cb7583412eff10a420c9594aefb1554852577b847608b41c5801b2b2a0d0217dc0cd0196033c0ff83c105f55c960fe9724aac30decab05779862a442e348910a8b2f10f42b0442d885a165abbbd73724715dd64378f4b1b720e6c2b78fc0aee7150c633577183b2159abb7c40901b15db6ada9756aed71024a9b57699e5a05e429e5767a11e597caf190eeaecb0e349435763819e0c42bb0c2cf04e15d7e1f8913b0c7e11cabaed58302915d660518492a4ab04acbac84f08b2f185492a813b0b2d5d6e979975989a61354babc23f045e00e2baac51f25d95d4e1738f56ae4b15542c145978b2e1a6c09585b30d0e1a04b925751825626b48fe85b2ae9f18bc98f574dae221972ba5d5871df12f4e2888bd2ae9327840f78a78a9b7536c2b3574793be294c04989f4933b2674ae68452ae8b143c5315491a3665242ba1d4e927395d0653b851314c15cfe796853eae7b144483a573ba27e11326fccdf918b15ce60fc838702de3abc0589658ae6f13447df57359e8a1a32a74c0cb29d15cce303862b0cb95cbe34e84d10d195cb62148453009613e2917d22f11015cae4d3844cac3b1844b0e570d828a5c32559c54b156559f6b3e84f2ae5355ac1e45727825618442bf915d0b0d5c967e984f6ae47143c502571f8a1e29a2b33d66701c5061608b8184ae3b12e416780e2ae3746cc22657158a2229eab89d54b16b55c3609e8038ae17143c5304f61899e152c7b05271a0a649c4832502f87e640ba6fdc1731bf55c1e25c82f2903b151c9c8864b10395086a108a86a5b7132c09892daae0b151c2889390ae07151c4615701840a43baaedc117029155868a894d68ceb0e84aed854502c219d299fc545267d4cae357932aa80b5014ab08fed83a23fb410454a38d521a44a5152278c56489aa02c3832809446688c9546adff5b4498856fda03a13f499f434b82865b441a556f5871a02ac0d8567b8a964cfa937c3a11e9640fc7e785412c8e057c9d85049831641221a5d31109e50836101820c857b0e8418d86a30e0a3d1ca08885f10ba21a493781bf0f521e843e084ad2cf60d2c83280f505795b4e17396d2a64718ec31e80e2a15b18ec99184af234920b693e909a833307bc0498198845318b43038d7f045220b27cecf9d21595bce3059188ade3154c2bf56ef9e8a13caa09c4d1247219ac2a99412addb59e49d75173a2e61bd2771c60d0e8d3b8631f86f09b8b3b8c6e0cdc508f211dc6e04dc59dc211f46e24ee39b8e3bb423d8ee2add30ad474656d992d2577a035c06b03655b1e7f496589b5b1adc6d656b98a8609d2b40c1432b5559de93e9634a4cb0b3c93254cd83ae5332856c3ad06a20e9c85694c12db20c2410450a78612429ab33c2050b0d4ba610280e29f3b0e9c1e8c55307a10e9e1d6909b25d20d4485694c1046a0bdc1d3401980323e72276c01909d91df600c877c96bb)))) (q (q (ReplayFast.packedGroup 6 0x481246bc8d70d261a5462348d790f204bc641941918b917ee2fe860305aa40922e8ce13150916762238270875322c4169911102725b640ac8339047a08ec1a883830d3e23ac2ce843b0a3e318c6b685fb11ae1a0c1d485d1082e361c2eb82612e7d361e181932300fa09c2631c23b045a22c41698139222210ec0ac83511b0e318a6edd5050a71361e46b90a321a5318e16996d906a223ac11d822d067222c409c91110a3e16740ac8235070610ec46b8fa718c6584c81280dd2b525972631c43b0891235e1f38bdb03f207fc99191a50bad17ee21d908d29cd0b4e0ac88b1067208b411d835107061a7c46b81490236045c1698c630d7a361c7a68f2b06ee17ec29f90bd2cc5361e2af88d705a60ce40ac823b0292045c63188730a3e0d44bc28d8698c708b41a8838306a60f8479587571f263fec1bb42d38476235c0a4811702b20ce411e835107061a7c475851f18c63cac84d83ab022e0ddc169811b0b36575cac189a70ba1318e46b835111d621cc28f855f18c6361e62f8ef88ba3174403e92a3087a11222e8c2710ba2113a6bac449230a3b1a631c8d706a223acbc248d791624c4409e889b083213c4631851b0d7a04f44589311067208ec34f88d698c704f4458822d06a2226c20c931102b208ec2ce843b080e35d4631813d113610642368fe122a135d61c18f2a98c70f9c61190bd21a5308ebee83e69057311c96f8c6288d730dc6468c931056314a0acc8b104d60bdc1848c23027244442358d6d02b2038c21c8451087211b4b6c8339047a0d441c1869f0a3e23ac7ea86830b7e3e2425d8d751b0e17bc7b24d8782520ddc6da815f07223af4bb98d870bbe29b4a958a869b0f2a3492e8a629aeb0d447134d738bca178c5404d6d82da0eaa235c8b118464444b6c825d047a08d41a8921d08d649644398efb2fca1194850805d144e28942f28a2088cb135c0b784652e7133a60fc80e30e5f10e4228446b9162308c88896d906120bdc1a8851f1faa1a0c3978ce91bb6038c8c7846b0a7933a60fc959d03be430a397c35118465b6428f8fd50d421a0411e82f702724ab4475850b243a22c4888825d061204a47c48d6d19d242846ed80e303c611b4302861b1ae637e4be7872f2ee6361c5144d7390f25f3c9228b9899d30d44b6c851f047608d411682f711d60c244c98ce91d0935b661196d90a3e0d447ea8f89210533a60fc90c303ae33a2627cc6b25be313a611c30904d622c4094822d047a08ec1a88383078640ac71e889b2f9a046c08b8eb71ae6426c1c883d922a212bc21e84b50a7e3af4743964b1faa110435084911ada37e4bb997ef184649745434d6dab0e35b47948d751cd237747448f2f08ee45ba743c51f10e65d2a6b9ceb71c7a0d4474388eb1ae610fa743d2ad1d6e22c471e889b022e046c1a88383047a08b411d97cd04d604a434f851f230a3a1c8c891b3227e14fa8c8d1912e7d3a1e439851f2fe2114c2048e86afe310f42cd9296ae5730acb9597f121c22c2c14c8ad4a1c321c487057f18bbe179456c829916195cae97d8add05322c3a1d5c3ab213543862f18f4717613ade1358451116238f444d811b070608b41a8823b2f9a09ac11e8eb7217a157ca6890a325965caa75bc383045a0d4411d88b11c7a5f3428f889b022e046c11a823d21c20c2475b909b07224544bf8846f0a7d5fc67ea86a111d604a47138ebd1bf25dccbf78a8724ba2982bf7c6930bbe40ec546577394ee177c53c4df99bf25fb42ef85472ee55fb64c8854318d937e6b4a85df1bf15a564c88c7e9d7b2a44532925d14f53ade1a88383045a08ec4588e3d2f9a147c7ea868111d608f413592ad1ae63dc4226928925d53a1e84c88711d6e272c64b92432d2a3a1a75bc91324863e3c6244e3d84d622c419c823b0d3e00d40a49311083238f492c8ea79cce113a71ec23b006a052428d88b126221a7c19c8e3d1ccf10ec2008bc49c7b00d40a484192a19321671e8efa98bf32142a18c5e9c7b3bc477c8ebd0ca221e23a2cea71d6e38f473387451e315fae8d997e987ee1122bf3c12f18f95f962af974aafc71a24342863f0dde12c430257e190a2409416c8604984737146114ddb9bb60d4a743cad518ca2f94aaa8bb49c43388476c83451d31376e85090c29ae740f47c990c291ef35cc7438ddb11ee399abefc69f23e15f766c8909aaf8b5f142f685d6acbb59743025025a556180c8128bdaad8b1af49424733ad8a1ccabedc1fd07d12c1e5838b12afb329cc2a58a92a09740ac82557d79fde0f9abeacf9307d15f36aca97ccac7758ec27a5083ab0e3bfa6e3d7172106039c6e34eebafaa16e42dd8eeaafab3a542db8ea0a34b4c8c12c91a508da038a05cc0b90bfd20b6814882cafa70b541454e859cba3dc405c85a11f2139762ff8601011e232a1a9c38306a60fa26eac6e90d7935b67428e5d1baa23dc6b657d18b9645fabe7cedd1c4a0d1474e50ef806a008c0a44fef819a03741044fed8d3e48cc18f8f4c8eaf09c43ab83e09e6703bc0fb4f2b87d23fb41f04ecb9fde43bc0564ec79d8e3ccc765864f1e555ed62828eea90f35ed443c57cdae1a0d02be5d0292c861bca43ccc830a9621e2bdac54310f140f6070903ca147077c851845e9e073bac75085bb1e055e2e2ef882b8b1620aa8f9c5871d5247cabadc4272eb53d468e484491d52) (ReplayFast.packedGroup 6 0x64c6324757803602d435095130eda21cc96447458eae0a2c9d087448edb0e0c1a8823b016a08b445897cd08321a84341949709e11cbe2389736816b08d411688b100360e0c1a89141211e3e9c05a977b265e597c27ac63f02a311b461e40b580360d441c188b1211e08d411691411f4e08ec34f951302a2113c3b688730a3e02d42d483412eba3b2c2cd872f25d902d600d95130eda147c43984f506a20e0c458844f2282423c0a88235047602d439795df0612006ca898351070622c411a9141211e08b47d3823b016a147c4398dc913f11db61a88383116208b411d869f2f9a4c4420c85a10d1a0ce427b45f38d2617cc429882924d231f42a18c6a89eb006ca8984f52f6d1cbe1e18f9311ed13d61a88383116208b411d869f2f9a4c4420c85a10d1a0ce465b84f48d8318fc79045f390a604bcbf388291c2631da2d4c68905a65652227c07d04d65f54b2f43c1af66178c2f28c8a86a741a463341599bf221e205cd3230bad00a614580b88037254c1a8801b046a0e0c0ac823b2b560d041e086851faa08f411688b10caa4874aca83230d1652842278551005217cc1a983e108d609ac397455188e25912014c50b0aa200a41a9c3910be100a628583e104ba2a3c1f082df21325cacaa08353177600a45da45518d4e4264964969b0bca4382235d70107c2534417b81fd01c5113e34486852e0210ec2e9895126460974bed401b845a0564458844f00360d4481982030f3622c411d83832e021a7ca5083c11eca0a9c8a8967f08da0db42c190db1879113e0ac822d1162195419c823b047a08d41c183512e021a7c0a4904b022e113c13583e107d21b441c885a906ee4544a508551134e1db422484b5087a11ac360877488d7269c23586a71aea48d4647949b19291db6222857d25aa17d42f784ba8b53056411688b10caa08f411d8149006a235c2d4838302b20d44227826b07c222c41f4903d045a195436883910476052408d8117006a1db4b67857d0a7217c23b6c23d02b208b4458865507060d442d486d10be711acb5289128b530e0c0ac8351089e09ac1f083e92e0222c481e82d1046a08b47d38655047a1b44130823b0292412c2eb84450b6a42641c8811b022e00d434f97f10b360f4cac185390d4215042d496692ce65f1cb8f831b20c516a672a8da91c9e1db4725444f8476056411688b10caa052408b8383046a0d4419c823d089e0ddca5082730da242642d489e513f20a5452c45a986a208f40ac822d116219541c18339046a113ca50823b0292045c1bb89a70da25c041b99151089a12bc21e869f0be612dc2fe909904e604a435396a508a6142c2d446c193ca5f646e58a588b531b0442f88250fe216a446d8a53052a27d22f9c5f32f2d113e11d8159045a22c432a8149022e0e0c11a83510672113c1f083e91f4e07449d482d704e111aeb418dff2e3e00a4b85444f82b222c41c1844f0afe0bdc93994d12ade4ac2227c2f70476056411688b10caa052408d8117047a08d41c183512e0211ac4d58539089d26ae2be927307c5113e368850b0706412c0a482df006a04a42c181fd01c6235c22684af09223714615844e91af5284218446b82b211ac458835104ba0bdc1c1970129a207f4071843d0c76175a32acecd26224bca235c3d92142077c32a444fa13237144898c39089e11aa32ac58302b117c64f297d914e6289c5338f6d146d11960b0947e889f214c42c870b0fee195430e8c4e87831e6c81982032142077c2c1415987060d440ac83412b561a24227920128c250140fc8f8b0781113e1a8838302b20d0419182352b6608ecaca86892b5608b42278fa7207a119488a85f1089e0d440ac95ab207a0e0c11a83412b6608ecaca822d1f4e119488a868911ae0ff430248d786a20e0c11d81592b560d0434482352b665654116844f1f4e40f423291150c0a0fdca868f2a889f0d440ac921d07060d043428fd5064608d4ad9823b2b2a1a2434595ab047a1a7c46b95490a3e119422783fd087259ac5ed85fb84d64bb2227c51f089e0f9c5ed81ff0bf611c423380b100d5113e12e844e91af0d440ac8383068208d4ad9823b2b2a1a24ad5822d0eae0a2c46b84651355113e135844f083221cc02e96e71df526ae3ab80b917b653441358f9325d9119634486850876119246bc35102b208d41c183410d0a3f54ad9868b0a3e5dfc27b45f185a617c4ad494e28eaf0bdcbeb44658bb2097413097e107530fdc226435398e230e4648950918ad0b4e233916a82b30e0c34f91f1046a56cc19c823b045a0b4c23281591e5a16fa0acc2352b6608b4169801b08ca16841d483830672485c1a8814302b21a7c61188d724b23f541a987570b3a1a0c0cd88bd088a26ac20348d790e6147cbf24465846a56cc11682d300360ea40ac833904760d4434f88d708ca3cb46ed918f07ce0d4c85186bd261e14da46bc69f06a208b419c82d302b20ea411a95b30036235c92c86bd261e30a47d3903d222a30f62d08604985356cc00d838317b617ee2d085fa91af0d441698143046a56cc116801b07520564094823d0706142c28f8fd506a61d5c1f086830d021a840f18447088a0e4481e8407222a11549d188d7185230f4543979324c130f663c8c3d18b25e4c9024c298d2630a409786931f1a5fb2614cc3f188630a4bc58c7e987f208c62d8c3f1322)) (q (ReplayFast.packedGroup 6 0x27942f888e105ce1ab481d8f2d053215048f38a5892b725646ff970b25265c7a4acd7a92a62553a47fca8f151659bc54248db9d723b7c7488ed9058a3b52463d5712cd20e6cb8f43c18782325a460caf31792224e8268aea89d3182c24b43cb80ce006c1168235047a08ec44983cb24660c7cad586e90252576cadb837306ee0e4413988c1118e13a47bc8fd50c0e142c350866f299617e44ad865e8cdf561c4ac44e9847a231c11a95ab02520e4446080df21de1a7c11d88ff087e09cc0a4801b0cde4a6c4d384490a1613a2463c6930d2a2982274cfcb0da63d5c4138fb90f0e0a5cba384e91c260b9c52244e9a77613a4532466f80361a7c47f820b2b0e3f54350866f118e507446d466fac5a29a45438a7f0a1a19ba460c8c113f50f2e44983cb1b15256681d962d025e29fa1e5c23b00ce0524449823d046a006c34f88ff23e20ee412788a50caa093c1dc8fbd0f7222044ac96790a823f3c525962d13f60f2c54849598416157cac38e811f9e58b247fc6b90b365d72452c20b1149231e349903b118e162c4c848f79df6056477c48e7989a2bfc79b8bf891b71ab4bc98d032075231e349844f02b24d5a449c23b00ce006c449831f2b561ba40a495b7118d235ebc490f12e81231e28f88731df250c4ac348c193de49744f948939126006c033824f077201a20c2c185144e292454989e526c629f20a8c15111562a2c458c5df151d22ae2f2969a8edb093c3b648a58d26507467d489380ce147a3b6c3b904161db22c0cfd50a3d01a64398eda80cf08b411d80670be6377c06a80d10a2e3c2400d806900fa081c2c045f39e8a5efa034c6d10672145c2f980c701a201a23bac687260a3d123b6d41d1ce11d5ea2a8a8c8e8b3acc762828f1ba51b065799795179117ce34f970d1e8a106475341e1919618ac5e2418590fa292cb16905b1451019ebef801b041608ec11e822d0d3e07840338261030a0d0409e85f324665c347a284191ef2232c224868d08761af22f9c01b03c208ec11683b90be61a0c7a2951d0e8917ce00d83b9046a08f410581e100ce09840c2834104d61dac11685f3011604ac76f8aa515d2250472b896f05ce257a2f9d70d083213c20c2c31f06720ee4b1d84092efe04ac7c788fe80cf078411d823d046a08b400d86c10682019c919970d0832114a033c13d04160ee427a970d1e8a019c20c944f249e06140ad855f049e561c2f995191e0a396c7408d6b1c5e2204b1680ef00823f3c83846c1863e0ce427a977f2c75078611d822d00361a7c285851b0eae0d0409e84eb09de1db403e844504c2078491986db2e1a232c34697c50d7907861a0813d03c2377cb2284712e1907861dc834121a206142af81e10eea04ac36047758d3e5c342d080b917891db63ab834109de13ac28d822d0d3e1dd4919876c8f6b033405647758eae0d0427784eb0a3608b434f84f50edb5c34733844c8eaf0c7c3ab84f52efd1d5e19c89588e8b04ac76f80d7179113d66ef84f48e5f2a3c53e8a932d662f0c9a346e9863e56acaed92508d833b7c4898bc88cab28945118a21104628a22f9d74713be28cc5438a6d197e3d822d4c69f2d911546956827089eb229446388e71156224c33a88c088db0224045824f1b4a224a235cedf02b23b72232c31f2b2a36042d4444f8d2640da1d8c607260617f21d3c0350aa10e0e06e80cb06210d4693e907d06e505461dc820b049e3a0cb168a47283a208c05ad7491489006e00d838306a222c405a970102a21e6ca2095de82a3006c1a88383116202d4b8097671f3a08f411d8151113608b432a959506820ec435086810236045c3358235089e544ca50846b0dd21bac7d3860508aa15fc28583a713ca29cc5338a37150a119452c43a7a59235cc1d3446b88d6155c31f86f48763423cb2f83af0762155c36043a7a7760e9a0a8c01b06a20e0c45880b52e0200dc01a80230caa05241a0868502a1113e18594612f1a577a1d3ca8914ca3f14541419394fa299c5428a8b14b24dbc54741518b4200dcb2f81930c7e11b43da40b59162006ca89838306a208b411a80b52a925dec997851f02a2064e8a0908f2cbe3e9c27a40b5847608f4458801b2a260e0c1a8869f03261a141a080b50a3e052401a83a708a6439c21843a780fa09acbea95df07c102d611a838300360d4411d81930d0a0d047658f9d016a08f4116869f116247c4a8997cd08325bcc35d83a70dd23e9c61e91b308da3f84aef43a798560f84135844d07fa37120c9c01b1f3a08ec11e8235045a1a7c1a883831162544c847844f1f4e064c28f83a72eba0d04bf185a92e7e4bb21d3d08f075e166c9fe83092cbe114431f84b50ddd064e11a822d06a20e0c00d88b1211e3e9c1d7823b0d3e5f3498884190b420b4c34683392fc648b4aef935106124ff205ac235045a22c400d951307060d4405a81932a925dec28f815182a246f41d34151a65e17cc3748fa702a2577a2f9d32f07c60f8417b826b19d1064e1c18351016a1a141a0801b0d761a0411d823d046a08b490e95131f3a064c439851f0292045c3a286e91f4e4a2430289a7236611220c9c757046a0e0c00d8351047602d434283411f3a04a411e822d0d3e22c48f895132f9a1cbc54784190d06523c35d85f303261ba47d381e3187a0fa423683092bbd17ce1f181e3032717cc63b8be515aa) (q (ReplayFast.packedGroup 6 0x9cc991856900fa041c16f825d10f65f3c513487b9eae2c1a16cc06701e248ccbbd801b00ba0c7cad5823b046a0b6447b93a30876559c2eb826121a215ac0c4887910f523de16c80f104760c7c033823524665decad5805d00361a7cbe890d10c7618f48fa88db10f2231e1b988c702da01f499148db882e182c233c467091d231e2b5818910f70dcc0d083f890f3558ca9c80b128010b66078806700365a049ef88c725f503c600d93df00ce0ee40788235068208f40a182d92ef6023404480c701a604ac989831110f22f243a2891a90f304ac1dc8edf0d4e04ac4a0814915e6231c9d389628753491462943038e8a2c1c78d42d98876019c07883410286006c02e93df0ad60b64130826b0fa20ee446d42d980ce03c411a801b0d3e0b644288303075230f21fccd631ce2387c9c28dbe86070c0c1fc844c8fa32f249eb814885b30ee42da818904e2175c167844d27720fdc1278d631daa3b6476b87d11b7d03c603380f12ef60ce497740f188760ce411a805d00ce006c4a8825d12a20984a3782d9004600c419183b90b6a18ec23291f52f8206d4058824f01963fa42388d631c023b5475c8ed7007e03c2415c3bb104742bc54943bb9bfe5c2c1dd971e8ce3231c5e441e1a5f62f2202ec0672bce019c02e92332ef608f4b40867103c2135c2af88f71ef221ca26bc17509ae11c429e41e180ce017433892332ef6078421d85d704c21142338c05d00ce0c7c11a92332ef607849d185a12b560d44094823b047a08b4b40801b0d3e142c28f896f242e27ecab184950162460c22f8271128a111433881d12c6119c624a845f2ac6460c1c886e308aa19c4ac38eff104628ac76886511e61208e62a8c831f6631ba371c5a1187a17f493c967e8ce31b8c98786a10dca22044118a2b0ce238fc0dd8e8a90471fc4a8c882a8dc721e44fa88232f2519c63718881104a19c47688f351e4e3aac79880f910f527ee02e822d063e019c919977b0b4207849d196810a3e25bc90b95ab06a208f4aa189918abe561cbe78a1b144a288c50c8a2126de287a4b7c43b27c912de30e870e892b0384a0b41e183c2492c02e831f00361a7c25b8159092919c643c89f51c265e4a25bd3df03c3017418f8067246612dcad5977b027208ecb40869f0a3e19c41fc81e08ce326444a644b780ce017418f801b0d3e12540ac801b046a558c5bd92332ef65a0421d851f10e611241fb83f92ad2157c642449586e210e62f786da82b3445416d941680bb019c00d84b700ba019c0ac952d004600d401b801b2746181c2d085fd1cba11c411a80b1051603744fd415980ba4e8c02e801b00ce056424a84010872008c01a8031006e17f461e860d0516033406e8670920b03349fe4159804600d4018803700ba019c00d85a102b217f461e860d0516033406e80e10ce302c44fd856721a512ae8a3902082b3168402e867127ca5fac033805d0b4219c49f283a908e20fdc11e96eb006a142c0ad82350abe006c1dc81892b9a01ac0948ae9095605647858f131e0a3c746e885b70c9611f461844ab8abe3c7c7868f151e0e374c78d8e3100ca12ac04080ed225227d443c81c90e3a187c410467187ee112403383f72dd6147a1ffcdd31e2a11f4783405d8036019c02e849507fe531cbbd83f5080d0ffe033801b07fe12dea63977a87ff019c02e8495006e10041ff823507610ffe02e80371b760ffc25b843b1ee209c42228f7887ff01742008067092a12dc1ff860d12dd0ffe02e83ff004600d403384950d3e10ec35e890507f645fc058833900d5125604783fd2ef511ae429924328be20a433844078c1612548cc977b0b420b4e6c082d280bb4e7c02e40698a3e01a202ec46b00ba101c7ea8681046a08b41d849058a6e14f425c9770880f017400d846b00ce101c11a93df148e111c7bc458197be302c1c98bae880f53bc8bb95030d3e101c34689052ef50fee06680cf0c8d017677180670b020d2c235805d07f601ec5e1822d047a16b42184bc38b0211222d6c5a107610fee2c0845080bb019c2c0834b08d6114403d95cd0892102411e826108620fec439801b077201742d68aff9e1e3c4478c90ab1b9d16b636085ac80bb006c033834b077225442ec88ad06821a8402e812926022bfa5bdc2cf0621235e46b8cb08b5b2bcc5e4937d0b592bfe9218b9a948f4994323976327f9160603395490a3d11ae033808f2ef60fdcb75801b0d3e160411e930f08920fdc28f86b9148e11aa574d2450291291e2f6950e88d712cc1dc864701ba11c42b3824f08d516062c08a4695ab1b0476d4a4780ce023cbf4977a8b031a14033808f2ef60fdcb75858093f7083cadc49f78d5e1b8c9b4888293eb5fb4b4a49df98aa54c4625496f887645d2374cbe5191a3044648957d19110f2e56b8be918d255545dc4397ad1a314a0a4cbd516f60e5c1cd8b6c80cf006c03383cb0da225bc18f95ab046a08f411d95db21321ba41b9837701be0e44139814913be27be54789f92ea629224efc01b0da208f484c823513be55b4ab8929d1bfd277e84c89ef2f52244ca9889df150d27be4fb953113e9277e857864d1ead052611d95ab21de052411e96190c0e5ccc4d3979892df0f2c36885a912dd26aeba2858692df5f7c4b7499184d6114a4b7c01b00ce257e116823d12b708ec127909912b62a3c4fc8a491526) (ReplayFast.packedGroup 6 0xc7c116923304763d1434685d7087610f444d95d51bfa05dc94b8287020e038a169c4210c164e3427b899909aa226a0c2c59b251221442ea4037803600a41aa818505a6142c01b861b049e426420342d3806e18f430d801b030a0ee41dd85b500520d54169826d04d24aac12783111d4638347618d691d6200fc8d390308623426441542d384ce173c228403780360614014835521320eec2cd932705a6142c28f831104d2097c12785d70baa10ec22086830d42226c1a097f126022a4c81d85410b0614e40f1815f1f8200dc5c3831b17a10d06350944f0772093c84c82732556037481395d502be4c0454983410da60fe47f587b10c9a0d8c5f743118b364a2442885d7088213a411d87b525550b4e1698029047609b4b9f42d3a64e06141dd859b05a63614039928910a25cc4955889b01ba060c243418580360df418f81850c7a0efc2f78310877f0dc420b83be824b1a7c21d85c5024a226a203d2fb10450616214850b003600a41aa83bb0b3648cc416806b080e097c2eb85d5087610f4350889b1bfa57540bb85690b06078c9808184885300a4136823b00d65cfa20bc37103ae0dda203d09910e64bec54789e514fa5acc95a8a488803307ca958c0687ff3f3462b43f98da63dbc3d8836317a10eee19e8028876354a460f43a9a1324c047f58a92874b5c549cc979e86c337fc547435197262fdc1cd8c3886830ffc78a8ec51e3e193c61b432196160c8419bd42918210c8e1c496c88643323494e8c1086231a7c99c4185950a2a4c5138a490d2650e20a8c69318ee31946088bb50cce3242078c38b21cd01ae34f805d86fa439a01bc86f1f8240fc1b08bd0805300a400d805d06fa0ee41c4838b0db20c8c1908037047a01ac8798425082e0c34056939d011e11a444d826b01e21b447bc8fd50a161a8412788a50cdd03c690484b30bee11a4047861b0842105c212837d07720e2c12781510ad647cc28583410d7a36242f881251e9e03c451c8a292822292a0a8c4212ea901ae014805d07120e2c01b832100360df41dc8151134e01ac368820b08da226c11696130b5901ae01b8151134e0c8c00d805d07161a7c0c28311045a08ec19b86bd00d506160a88037134e006c02e838b041600dc190832306fa0ee434f846d045a0e920a8c32300520cfc02e83210d7a006c36c838b02a20d4401b837d0d3e13d4bbf93110d1a13cc28592090bee06142a083072b0d0e9619b96c486a300dc204832300ba0df400d823d15ed00de02e837d07120c8c01486d90cba543c8d99711006e10041d8433f8a363de2191d73300510546332851723e501a60e792ae805300a400d805d07160c8c0344029805210a40a8806900ba0cfc11687752d9505460348151003601741c583238da20e241be895e862301f422389aa82a300a402e86d9133208b47664069805201741c4837d0db2006c03493df1faa3de4340844706a101a60a88069003601741be83b9047a093c18883030d4e235c76d43118a3e05460148427003601741c5837d0eda0544034c01b00ba0c44191837d077201a2191c01b06fa093a188c05d0052109c210801b06fa1b6434f89990b365dfc19f931109e61a3428586a10622256439743118a160c42014c32300ba3de428d8fd50d021a0c00d838b0da20e249ef86d9047a0df41dc83510ed6125c116826100520374813824f114a3f2c3698fb90f6219544c88ddb02be591c5188a33145a54845174351948e17fc42885508647006c02e837d07160e2411e83a5067e0c8c1a843a580ba1b644cc833f05b208f41c4838b06fa006c1a8c22d12b50d06b219027039e160a19cc1450be50c8e27b822d04761dd2190c33f00b90c469808bc885b34c4427b41598e8a3a92078cda507f1034e2cd911f2556180a02ec69f23e20172035c067089a4234b42845080cf45fc7c8950a80c70b64035405d81a60c7c34f806724665dec02e86d101e21af4846930f22fe006c11692172b56559c11d823d046a236c0ac8371050e0dcc0d0816d06a20d6c226807d04d6038c24c80631db23b7c6e08c2a80c7018c615894300c237047768e211d760e9473a406380c63bbcaa08e7b074a3afa0acd56302b202c4371430391fe289c549839b1491034e02e86d100ce0c841a08143027208ec11e822d046a006c1dc80f106465dec7c8808d0112031c06880d302564c4c98283110d0e2304aec85690c760c0a191c1390d7a050c11e9099003604a411d869f00624234987884b080e18ec42c886f10a61fdc7a588290dd20c8cb418e13151d0c8e1d48e13189d0c8602e86d100ce03c434493052ef6008c25d847106420c8c869823d00360ee4aa488c106720eec47f433981e21a2498280672ef6008c11a8465067208f402e8671036a15f457f4671854e02c4ae689048c7719b433883bbad0637fcb8f861d077512ee19c8235064601ac23294e305b302c40658fe881e3006c033805d01e20c7cad595672d024f7c11e9099025208ec11a92332ef6135c16c863b274610ec2eb887904c209741b9837102be05b40d08451089a041c28583f7238e12ec2a088c718e252749ab48c7899e149c4048fb909ca299a31dc01b00ba4f7c03380f12d020c7c11a823d2b56559c919977b05b208ec31d88db118e10ec43c48c7a1a2231a31dc63b21a2559c26b909907220dcc1b8816d0342)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4264116831f00360fdc94284f589ea36d413989ee8b870e941c580630476538c0b8815089eb0db46ea860480c70e941c592ef006e006c116823d047609b4a718063006a17cc21884f508a615f4226843f2e2203848b943a59dc60e9227ad73b0b050e961d284f4897712ec60d44f586aa01ac27a855b847a02e684c8a8f14b22a2c53380b9150906661058a4913f229644f2819914f913d62ad823d09e9168629385a08b5b160454745a1951e27e452c96b3136e279227ac01b06aa01aca2784f5151e0d540358581ad262a2a27ac20b0b0213d461b8b0f15ba4ca40498db08b03082c349941d1a09156e2ad812b0a2e5bba2adc06b06aa513c00d8a8f13f2292452c89e505ce024c1348dbc8aa315641db454983a21bca2a2d29d13f113d627a8a488a4f1a4c54244f59f7a21244fc96b31e8113561458fa701ba038432084d488cb119494e44d59dea1bda264d5a91fd2076437a44bb982255c460b8bf72f162ff2243c5ff0c021684239446d8306075c0ec86f288cb28dc1c98a2688af4564377406b847a01aa21cc6e72c4617f21dec5f90cc50d4631885fe868350341de853886770c0c11680370d3e08a2035c3a500d508a6303862d0452198434095af01b505ae6ef816a8293162c2e1406b86761afc34f8037087248cc18f81492d025dec1698465006e1a7c21c831f24660cec0a4977b05a65a04035866c82930cec21c822d2b5648cc0a4833908ae10e418f8037067608b40a4923304760d44ad586bf0d3e43bc1a08465ae165a0cbce962a88af10e419d822d029248ccad58339006e10e419d822d029248cc11d83512b5601ac18f869f21de0d04336444b8896123a21cc01b006e0f04214c6bb0c72166c2ea86390d7601b484486f0882f2ecc2f18bb0880f53345e944018d4a1aa4bc343ff981e17942f18c0c87f32f845f1433b86760e96b368036860700dc723801b217615742ad830286770e9401b833b25f6142c0a483f924665bba1fcc50b2de24d441e0c6a707770eecb51905887771a9c455905886cf1a9c1b34151ada2054438143b18a2e504a19dc3a525f6142c34f90e706761732114c62d04521bba1d4c62d28110e9601b834bacda0d2a1ccd70b25f50d8e8e18dff0d7e1794bde41858d7618e40c243518aa650c4869434ba5f61a9cbce905886831aec19bc59b1f010c0e852848c85a7168435d863922fe174a00cd1bd02ea0064346412584be475201bc23d003600a409282d306aa2f2457980372e66224a169c33705a600a41aa8a9285a700a41aa8337024a0b4c01b8a37144e2a14b99830315150cde01b9733066e28a43ab8a86866f00dc16986a70c0e1a44b6a943b1fd50b4e01b8607266e0b4c00d802906aa2afc608812517a2307c5c380372e66305c3499555180e0c6c35786930da640ec44687b10a82132491d42d3806e006c1698c1317121aa4b9989bd18310b4e00d8037024a181cb9982d3266e5ccc34889d51486285c5229555285a28fc42f885d24de4f82169cbcb05a62f32190c6912ee90c462c096d716fd0c0e2c586930d5e3ef47f587a32bee16e422741e18a8a4ae20b5c8cb2e5d05661bb84171b25049601b837d2fbd00de11e803681e30e6c7f54037806e006c014835501e2049411a8159191a3264349816a82b32f240ac8c9107622c4a0acc16b0d261ba45f28b0b18225b4c4444125846a00dc353801b00520d540f0812502b22a0c169c5e129e9078600d802906aa00dcb55815983c2056454441e18d4e04920acc691252605620b5cbc9064205ac7de8fcb0d561e8c44088271fd64adc60d8bbf17de57dc2dc926882ef150430d969e82d7305c6498bbb2aa62c320accb09190e3034aa98bb081e3006c014803706aa03c418141518832226a078c0f1047648cc11685f302931a9c1d2930081e3006c014803706aa03c4181412587824162078c6a720b222acb4d85e323d102e62068de8806f3b8c1dd803707164bbc2cd802906aa006c34f80b9045a08ec12f833301e25ec438196ff06965f242048419084253c4346850b05a6226c0af86a10c3637ec0928bc915e615249529705260e31ba092d30102a2208a078c02906660eec01b838b25de08ec13680b900360d540bb850b01e2538c0b5861b024a1134204814902b23d3ca9b89de82d700dc1c5802906aa0ccc1dd92ef047605dc28f80f129c6057c456850b04be02e400d85d7087610f444d8dfb02d615a42c181e30fa2426497d8fc1080105de014826d04765cfc078c69f01e200da0a4cbc92a6e05220acd099104502e601b801b246608b411d80b92f621c0c20c959081731a7c00d802906aa0eec01b838b246608b411d8af5241e0c7c416825f04d209b42cd90990852142c28f856b0732538c21d815f02da175c2ec8d5f2a7202e430d86a106e208040838273089a024420483a9260252741a88337099e0ffc27193932a12021c22b87f50fde1f7c40284850a4e072c83d887a806f3b8c1dd802906aa006c01b817702b2142c28b822d0476097c0f082d3a64e175c7a282d283c3186c1dc81e1114a101a169c44109ed05660148037003605dc1dc83bb05a616d44ce824f04d2097c188863d2556056409596ee86234c9cb774177877600dc169801b00521a7c919837d063e08b411d826d04d2097ca27882d0be6082c0bb863d08720efa0bbc69f0b36) (ReplayFast.packedGroup 6 0xf0c1b3866d064216aa336c66707860d9c2f2904d0cda2d8c5508b1f126e24d40f284e716d6145c8ea80672e5a0864123466dae662a7c58e88d3126607942f9466786ce199c33685e10ce61794b999779170919ce348943f170519c6a1f8bb88cdf3d0c3488fcb1f564d24bd1466d86ce179433389530d223f2c7d593491449199e1b385e10bca199c59a97331665199e1b389530611195618b8b768ba72b6c2e98ade8c871c4c03b43db8d0e0f6a31ec45504e6180a31dcf4b0f421bea300c889280d019e45b80668b5717842f28b63163e24d45ad8aa1166a24dc0f281ef16d61444461905b0a820e447fb43218bc2181c00c85ab0d520c84300863b0c66123454f8b5905be07bcb9e463b80324c22300c019166e18cc59943218c9248d43008321153624ac49681e48c03552c59745ab8c0e2c5c58d8a97163a07bc3199703164107ae198832d025219cc2d5904483cb1a44a1c839b1ede07940f583a71fbe0aec25692d089cf179435386910c02139c06c979b18aa0c5445a91d50722092485b44e78bca1a4491a8fbd1f961e8c4408fab1f72139c5fd979b07360c5437d44e7881a139c9a48aac8c032d1c06cc40d01b117f62fe97330c0e460461a45fd8bc2181cb99801917ea2cf45c791e50cb917ce303801923022d9a2f8d791260117be2f28b5f26ba5e922e9c607244d1746348951e8b87179491a85c1a6ba2f022d6d3eb09f617022d4d79120b1168632795fc824b22d4b6091d5024a0eb48b343098bca283a17bc30905ee2604071437da19a0df41f242dd8d760b7227bc01f09ed165e79186c88b031ab440e455d803244022adc6931ff9154601e87728a8b03dc82f452787de4b3227bc0d12ed100ae028802a813b0274965929a89eb070481144dbadda48e2255c4ab122512ee14294f32789119622c8e4108e5115e34e9574889f493c7a8443bad7e4c3a200c0ed20b90fee2ca86090c065d3c1f843db880617f20a0c687028213da1d8c2032b8e5b1a1d3c6912d990e9614488ce87170f6c36d437d83fa4ba21aac42b083609121a0c2892b210cee32186390d76569c450931e867305845a8433788d2361422c91750972037c8c5433388d236141fd939c85eb0fc46d3828b01c24c7a16ec59b124a166c169868c806f00dc4fc42d380da47749a742a78c720fc211ec3b3050e0b7211dc6130dd61bb417a42359b6e538a0ccc6410c7e038a0acc053054d01ae35d863900da1bc4035910c828b1aec72886f10ba6077c2cb413f827e244a0a1c3af0c8904fe2009058827b309c2868c24824b36ac09241398d12366a092c5532bba08149a0406b8c72166c21e84b124224fea02ec43b2fe100de28889f2805318b430391630bfa1a0416c401ba3564aaa00cc0372a2600a401b805d063e0df4919869f024a006c80a813f00321a7c02e8029006e1aec18f81252466006c80a868d0272050c26d805d063e00a434f82d2803708d400d806b005200dc35d8125028a04f40ac90a9025201742cd86391fda3614028819882b300a435d813d21de017491985532862226a09ec05d063e48cc014948d027a5eba0a2c05d063e04940a280290d3e00dc35d90ef066d051634f802900ba48cc1be831f006e04940a2813d2e6a0a240ac4125805200dc02e81252b55019e31c968700da53f4140855080bb00dc014801b085100a60148355125e00da014c69f00520174014949300ce00da116c55d02f255ea033c067075200a2033c0290d3e54f400d806b047a08ec19c823d005208b403395111bbe5c34bc04067803601ac5428693151e160422780670b1604a460b974906650ce6035823d003608ec01485170b9a108428b947309d10b668bc82d88477426454789f908ca29220c9d1830de902e6ab792ec80c70b6c1a0402980c600a405c869f07161b6c30491f1047601aca898192847702e4031954881730ce4031892f0d3e02e4031831f046a56ac1be91f1067608ec11e806b0036426409495db09760dcc54783910a890cee0358063017208d400d95ab045a04a411d92330be6513c0cc433980c600a2199cbeb15b2476463540b980c602e401443038d26438a16cc62d08ae35fa114c4b30ddd05ae30185fd0c824aaa0a8d75f07ee44ea05cc063125e01ac05c82352b8208f429381508173544c05c830300d6156c05c823500d6006c1148129267a04f40a2816b0d6e0ec40cc4229847a02e40318235125e48b491c84d1074e08ecb42840900d60c0c2d040b985b20ccc11e869f2152018c11a822900d624bc05c433385b2051409e8063046a1a7c1998f770d6e13ac28c868d119603444b4951486670b6411a822d003601ac09488e1267a0ce40cc42d980c608f411a806b125e59b416c8a8f0b02019a16cc23d00d60cec0c9d09902a33f2c413815080cf01ac5428067089e10242c589c305b1054654785d11515018e19e83a5071616a41d2806300360e2c27a967706aa01ac11e83331bf60544af3819289eb0e9403180370aa656d41c592ef045a08ec869406380d60d5411e8063006e13d4b36819289eb01ac1aa83a5006e1c0c204966d00cf2a142d68f8e80c70e94af3835500c608f42e19099074a0e2c977823b29c605c4136822d063e1a7c035801b119617bc22691b309ea019a2f7c3a500c60e2c977823b29c605c444d869f047a01ac1aa85c31196)) (q (ReplayFast.packedGroup 6 0x50e4a9814284473d3c546414386ce1794b8a83670bca01cc09582ab057a0b642cd83870d76050c31c96c1028a47543788f5504ae0eb40ff8fa70bfe0b4c36a85c9265a088a16cc5c32e250af62d285ee855701cc1c3860b0726462415e807307260aac1b385e5141e0e4c03983670b4a249c2a083870c164624bce85e505b2457c7d485ef0b8221f49c883910c361e6c10682630ba90e4ea2d833986ce1794b8a91c28447088c3464229995e08a2190c6191be60e1c8af87790cfe0ce47d48f6b015649b4b2c8117064256a46c286ed23cd0ce61c383ad2aa252eca5b97070de10ca608b95bc8643457c37981d91fd214cc2494309a7464a241448038860b11a4ab442fb8b3e2d0217bc4691b0a5a245bc920a85b301cc101860b1ece57ec49385570ab20bdc1068e232c4202841d842bd8156080c1c395be8557080c2c1861125c20c2c32e820d229e028486d42a389ee09120f5c61305f60786142957281b70b6406d4073803201cca3581e083cb19c4a6e407381ae01cc18441e181ae01cc2f285e106522ab42f285a50d264eac33781eb2f35028e929851709cd01ce19083a900e618aca04832080e701cc06b85e102560c1419085a501460a8c8a681e1079a0aac546839b2272178446985e5135e0792155cadb1592508c56741e196ce2a7c5a785c70a165c9c0f08b588547182c234809d2b423e8c249939d084a0334ab180ff29863d6c1d283be814717845c1946b166501ce06b8305014601cc214969c80e7028c03982a30d52035c18285e506421a4c15582bd0b360e4c19c83cb07aa485488c43d58bca1a4cbd543cb8bc217945f8896b12da079219cc59b146a0ce454843938d262f3c60e9555074230146c283d50c3609cc9ff42bd860a0aac05180730546035c2f085e5064216941ff8c9517d20f2c15e8f3f08d2142c3d597771f56581c62640a3ae660c1419080d70b4a0ea415580730546178435f86c10726028c1e6844f0ba631b43d38c7e8ba7178434995552272316a227cbed17b2528c5ee43cdae4e113c28593710b8e4f8a051c0a30ccd0e4e1d485e10d262f3460c9555180611a487593ab17f10a8e06b85e10bca0a8c19442ab80e6035c15185a50bca0c141908aa505562b4456f8ab5157a166c19c967b15950ce679f85d31b090aae2f082ab06720e4c3158e450cc609cc16f83cd1fa22adc5599344879b2b044ee94a315710e4e56d8ac915764cfc5674339ac2a5c9a155c5e108d2509c87594e515890a8e2d285e506420c1415183a908525e92151c5e5144a0c8418285e50bc216941518693055611a419c83930bf618ac33186a705be18041e68baf062239bc5cf4601af0650cc5b845fb8d7e1b045de8b7517462c545d54393ae4e5ccc227850b1b322e5a19cd73317050aae2f0942721d64eac5cb42a3955a5ccc555407381ae17842f2830506420aac19486a900e60ea45b18b3516520a8c8ea87ab04924f2a039c321060a035c2f285e106520aac0398339166a2ca45b58b51072639ba19cc5a500e6178419c85fb0c0218ac722866304e62d2c16f8fd1268a2caa300c6bf0d822d9c5a78b27162a2d622fdcb3716462cbc33a8b2c86731784b9396252e66142c30d8b670e0a2cca039c5e10bca11a419c8b63166a0a8c5b580730ba71ec430d8600867311a4305942721d6123cbb78b4486532c7cb998b1c85572a84b998a9e85472cd45948f3f0672551a0bbd40702ee36e2051cdaf0c1611a43398fa30926015405182ab0546198487c832902f218c227bc28929910c1600c86a70642035c2f285d3060a19b418285e52f590f2e2f285e10d260f2c64a42838b36182c35785fb08d2544403983d5050600e427b9759264519b61c2828d0c160f0c23a856b08ae1b6c0a58c2d19b20bf466880f905e257c42634305860a43ca2e9c32101ae182c2e9866d0dc61a747f386f68dc716942f2832107521ba40a28c7b0dc5051631c859b02891bde1d481850ded1ba62d283a90c1617942348c412b4e17ba336c5e10bca59b4336818515111b8e2f085e50d262d8c6348ad727a631322e9c0d70bca0c8437485d30dc61c0c6418b6b0a221702381c6e901ae179419085d30dc65c5491a46f78bc217943818bb88dc735dca4845d381ae17842f283210dc6174ca2d86f68dc7035c2f286e3236d1c0ea358b628def385c64146e98642182c37484210a2e4114a3984968dd3035c2f085e506421ba42e9945b16d62f047ac8c548dd3254c06b85a52a32217cbce92028dc7516c19046af9f6a02722d5c61926263e5433f867b0b5519ce30c846921ce19f433d85370a7a36140ec97590c6119c61c888b48cdb0dec87386790cfe182c1d68c2f162252eca5b86f1233a17e41028493091e394c1f2466788d258722fec7c321d1113e210844e8bf702a421289c6813b11a422c92f50d0e02722d5c28523a23904941915089cf11a430584d108420c1caeb81d929b50c862d280190641113e28b844e88cb0c7c142921908ca3e6401a818086430c842d585e509ce295c2f085fc89cf16ac2f284e706421a444a9943f172116ae2cf84e786420d9c2f285e1167e5ccc59e43218642139c7a1946b2f4d139e33383210b5617ec2cf83c30d22139c0f5c8530da620a43cf81ea8bf7167c2f2904d0d2219c22d5d7330c0e3d0c28586650cba18bc2fd43218cce) (q (ReplayFast.packedGroup 6 0x36cc07d80ff01fa3a3c4138d611cd63a640728002905b49f4724400380be1f9c3f1871503b6000c863482b904e3a6240ece991d3a127c0728081103a386c03081c910421f8c260847d1d2613f4414c4411d35207674c8e9d093e039406780cd018e207473581012e1e3584747803d218e1c6c3f68827a3523a7a411cd61007a3a6424f9462903b020474c8e9d093e20740ed805f00fa358240ece9901ca1c443f184c108fa3a4c22191251ac1205e0308e1a8feb37dc3f9c7d11d2d1fae72487d5a4fa386a3e8c189031a392408b92be8f6b41bc14787a78bf23a323d0d44d1ac11de666d86da8c331a6457a43218c320c843bc8df303fe07e433d81991b091e6e796958f00711e6617394808eeb42947ad4773abde40645ae90b3024d1db6945877d1de9195e8e795a4842f0e4437986f10a82186c7e483c50cad06ce0d981291f361e543cb903f0f7251dc89541b381560e3493681b303c6085a0f0c1e122a11d5e00c8b650d2e50fc5dd412f8a862164097880d03c6548a3a2c0ef20151d0e78097b51c511cbe4cc93228e0b09a47bc45ad8b5a38b2381c547200e519a37bca1f143212fc51246e994b62a4425f8a7e8dc714ccb1146c189de56f235ec0b90afd194e5058a130ca6283a33ac50d14110ffe34983fe8ce7282c50685df141d19bea2c9516874b0e94337402180425982337c01914150af62d285e103d62d8cbd28c15062a1aa415e87f28ccf1afc0f583588b6f192c94085b7232a1f540f5883b0bd119767c190da8cb7192c2614143977e050c5d946018ec61d3408781650b0714842af45659b4e158c9db438f8d221b4ca3a905886030e1c73942a5811e183c9f782a508e60b6606780df07a90a96920830b054a160c30085650c1e4fbc047976d06020b64956869b00320e3c32d83f085b30a942c186010aca183c9f7808f05b113664e889e90532280a16cd4312ead0a9630793ef011e0a9429c84d92ead0a9618585330c1e4bf432e85f7054a17e4047860126b60fdc02d80190cce06dc16c866d1c8a45740ac85210c921a6c2d2838f2eae09a40c481ad0212560c35e86bf0bd620dc3a68165049e396216cc60f0cba17dc9ad85330bf20fdc047860126b6016c336830b04d20b62336d4c306f10e764ee89e7073a2762333c4b1011e42922c1c08f0c1e4904155c65d20f212cc2fb935b263e016c33385330556160a333d77d0a7208bc7964631a55a197a300c60f230106d62ef8412836306d40d881172c6517ee02d8427066d01362fd83370046181c026805b0c02509cba6844c8c2700641ac45fb8d36183c2fd46018c0e17e432e45fba636086c14592ad2ba10cde10d8019048d0cce3058337066517ce90c868908b117be4449050886b132c35585470a1a519c1ce86e11102220c44387f10ffa207c93385070aee011c42784350e85174e34b879882830504a5245d1870e439a2e6c47d1eea094a248c491235e432c0d780ac81d703acb1c45c9893611dc43645c781f23fcc845828d08ea57322e1c041218e5a3c0778e6c846b0ab411a4353af260d4a2e0c1d103a64d322d6d5ff11c515d62dd92c689ef00cc273c01f048d125e2858faf10e5124eb598a8e88d7144c2e8446786524d9a231d1b3060d0d469558350889f1334a3c8f63081253ea217c595294d10762a3841c884b1a5434b8b46883b15d492f93ea87ff1a5434b8b4287ab181c318865c879b151c3569425237240ea1e5c69308d50efe30580cf08c64e721dec8d522ba47221d8c69328d10e965b485df16c90e76917946687271a4c81c434da24228242408a028683143c1a6433980ae091a17dd323251102a605484251e490bde41788810b590096012833900e60c044d983bd0739036e341868701b50aae0828b5c804b0ce430580730b4a00946d782ab0bc25c9ca0495d323025ccc285861b0c5e4a7c2a09391176e4d742f942ab8d7e01cc0f5833900320d641d4860b1a7a4c6c17b402580320ce40f5860b00e61afc2d282ab085e0d0417d85e12ba6460401280a306b20e4c9558e448727157c1dc86c113ea3b721a0c60b083a119a012c381004a530c1a083be86cf2be403c42fb8556006419c81eb0d7e0ea405183590abe3bfc2cf8b4a85571afc43981eb0d7e169417d83390752574c2f0812b06ce4c940f1801906b2182c03983050a3e1a9c15586c50b363914315942710be3614a9693a32412198c22a8caf100e365c16f8edb0546567c188907518110d9e35f887303d61afc2d282fb06720ea42f0801906b2192423a80730312147c3538ef11cee1b1407b88690f820aac2cd8e450c56509ca9686631dfa361423182df0e5212842af84c31df21fac3f48571102e1d9c31281b703ea0b1c1e342ab86ce0aac1dc8ad486cf157c4fa8ef885f7006417d81eb0d7e00641ac97b886c75c6c247432981560e34936832903610ce6039860b06c64bec28584210b9a125c0d59188860b029c9ea42f787720b661278ede85a7091c10d9108857b0b1c31242ab87020c1434382f68447182c1c09443060907ae00c814392a601cc0a181eb0a163eba0f5c2ab03d6050c1b380730446145c7d742238bca088c59f8b4724922daa111c5e526ba28920f5c3670b4a050c15585e5024a5a6a0a1c3670bc204ac0398143067259b49b595f503d6186c315863103f2585c1c88cb10445) (ReplayFast.packedGroup 6 0x334063828d051e3a3410e805b29860a2a0a7d44d0e261c7c01e80030d0a1a2c07280cd018e34348378097051a0a3c05f81891d1a392410e805b0aba0a2c0c794c3083e0c7c0a78df682cf031c06780cd019646c46d981011ac2000c342868b1d320394686847d02ce3924872906f031e0a346fb811900ae3f4c2ae83eb0b4a4d620b3c0cb019a033c8d88db31d3211f406392b11d1e04046b080bf20dd03ae29080ea817f000c34486850d160334686828d051e02fa075ceb51d2d02fe9608e8c80c7421c6b04003804e018c06380cf000603340b38e6b25623a3c05f8d611d325134837871b051e1fb4746906d1d4217e4075827b89363a5a031c0c7019e000c06681671cd64ac474780bf1ac2020402f85411d320394685847508f211f474b8e9307ee1b8c72480631d42128415d864f289a1c443eb88210c4e18940e1929880c711d40018e9908f23a5c23e8e9307ee1b8c724965123ba031c06780cd02ce39ac9588e8f017e358468685f90bee17b4746868d056a0a3c373806304f6410c2a840639a1a0d6c1ae8e91117a018a0b3c0bf1ac200f40b38e9b00063a642b988150e261c5c38d871f0ece1fb40748e490a8a3a4c2ce847508f20e522cece9901ca032c7268097098237dc24d87f28a8b02fc6b081671d3600f440a871b0fda1c4c38f8e990ae6000c065847d2252172472687f4818b1f446fb40bf82ce3a6c0018e9901ca032c07d81011b6639ac2b980c51d2611f405f8189032206346fb8e490fa2364c74b8521093617f475a40bf81f636cc74c80c51d2611f40b38e9b020239ac2b981031d1e039489487270fda02fc26340c5818a061e2218e94818b03ec6d98081020239ac0818e8f02ce3a6c0018e9901ca061c749854508ea11e474b83f72ca21b8c2908e49031a06e406281650212043c83f8e1a818b127403285730ea61d443a587ed018a1d849da82e303e9151674c81011cd603ec6d981671d36032c8a587e50e3e39346fb84ff2012386a1b6cd931c91061e0808e6b01f636cc74c80e508fa01148a587e70fca1f2438f84ff112e222c04b8e1b09ba37dc0c493b282cf000c74c80e5030e3a54032849d06da36cc0b3810302023a3c73585451d2611f4022859d1d223a7c328911b0fce1f9481687d90e3e094c2e28eeb0a421c022cec1011cd6040c74780811d32039415c81bd017e422a2a2c44702cf0db46d98e99030e3a5424e8003019e03340638d61020e39ac9588e8f01d6000c1b68db31d3211f474980c7019e03340c38e95020e39ac958859c820f36cc6b0803d1d32127428580e503c614d408387210e9e1d943ed87e705be513438885451d26059c26080e908ea11e42e6ce49072b595c74b416781023a6424e806501ca342c2b58f970a42171423c8e970a6639240c681b903e2059c41083951edd171607280cb1c9a025c9af87f48a8b513438987c7007a11f47269245112d0db607d80fd1ac239ac8438e990006061c74a80fd1cd603fc747849d01ca033c38887190e361f5c3c887ed06da13142b58e9f10d63a4422f86dd0dda3a84775862886db03fc74780bf1d31061e0c38027804e36ca0c3cd0d019e000c74f84411d263a64072847d030e3a3c0818d61106e14bc750836d2366542c74b86e72c4e19247b8452f8942196a1b6ce931d3211f4048800301ca34342e2836d1d2e126c260856b0c7253a21b6c4e923b9061e00184411d263a6423e80911a1a033c74f82df0ca211146b0810701d615f47bf84a909423a5c75091b30a5e1712075ce9901ca3a7ca2686512519000e0018e991d3a15c47358101020a09c2001ce9d00063a540138db3030e39ac08080eb10463a5a075c1011ac200f42e68e99093e49fc0828e8f0202358404080651d32127c07280cb08fa17e47498e8d056a03ac81a877b0e564c5c0e28e1b24f63922075c28f056a019413c82132c2614d407581c50392392408e8e1a830f02040328e99093e03940df81870a8a1cb429a8d61020602fc74741878b9a3a6424f861f1ac2040c74782b9056a3a44746882b0fca1f642fc8e9707e611e4764845b0a0a39242908e1b06da061a30fc1bf0b9a186c74c849f01ca033c68585350fce204c260847508f211f474b8e93263e17e429082bf215e153a2e6ce99093e0394750883b1d1e040c6b085cd1d2e11e441b84c08b9b3a8441d8e8f020635840828e6b00ca3a643d085cd106e1dc22e6c83b1d1e041473581bf0206358474c849f01ca033c30f86230b9a3a4c29a87e7102613042a784750a424c7a3d0ce6b01023a640ed87110f4120ee04080651d32127c07282bb1d5a1f8c4108ab10f4f07243f540bf8ca23a7a013c0ff01f609c2001ce9d0006009c74b80bf1b6603fc3d340bf9d3a000c0138e97017e358408187a79d1e0aec15a87a71d4102fe74c849f10763a3c08280be907720ac41bc7e70a6b1c54a2640bf804e3a5c05f8e99093e03946868e6b289a1c4438b871b10221d9c3f684c1098a11d423e85631d2614842a786232366110475085c51d3614d46fa882f831a3922013ce99093e209c3f387e50e2a1f6438f80271d1e03fc08187a11b65009e74c82b9056a3a44746882f1b66009c749944d0a47110c6b040279d6a44a429085230312009c724482f81f65c846b048279d32039426084791b6603fc4138e8e80073a6474e849f103a)))) (q (q (ReplayFast.packedGroup 6 0x37dc724810d031234341f082351f0611d474e81c501950a2e8b88270844f057470d421d8a0a386a0fac4fd1d35072e0ae8e6a829f0b3c25990b2823f0454360410798823de4640410381da5b6c04b40fb8942127c75095e11d3903960008475016209ac74f8e8f0ca2171c15096e88197020c74f8e8f0ca2171c26182b9056a1f947488e8d0e9a086c15082af1f4d031e08b8147029a06240d084dd1b66031623e90fa817f3a547508eeb2502192ca1a409982b6007c2228e9500ca3a6424e80f71d3e00d40168033088e3a4c7248df7021a062c0dc8e9d0ae203ac6d9809920523a4204cc083072241ec8078e8f1d1a0b2414e96b5048a0a2a013c0190295004600c814c80030004013400380be06fc24f96390e2a421a000c0111d3a000c7358e990ae2127c0728081013213043f287e30fd21c7c3b380bf29ae025c000803d03b635841358e8f05c2026a05fc0bf1bee000c73580c5019606240c6836c81333a6423e80991d2502fe74c80111d3a000c7358571093e0394021819101d63a4c04c9533012d02660628e99019e11d423c931f1d2d000e0088e9d0006033c06580cd236204146d98e8f018e37dc07d874f01320a3414780bf1d1a39240e282270516063c08682ae813303ec39080cb019a033c8d88db30202358401e80c51d3203948c6884301323a4c74b8475263d03ee06580cd019e46c46d981010a6a3582063c0c500223a746c88e49038a000c10e80cb019a033c8d88db3010204046b0803d020a3a3c74c80111d3a127ca268dc70e260ae415d82b50e3e3a447508e8d06d20a2c2fc828d10863a5a062c01100061a2c2908539018a062474c80111d3a127c00180cb02460dac0bf8e9106de072c74680c71b6603ec07f80fd1ac23a3c73594ab0ae20f143b38f32818f000c06281890246032c0bf836f1d1a02141b58e91057e004474e81cb018e35840808e6b032207d46fb40c79d32004474e849f007a5c5a062c003018a36cc0638e6b0202358408181071c36053cb2d811f1c91053e29a874e823f041474781011ac202fc42b4107823e055a081c0111d3a07143d340c7818a36cc74c80111d3a127c00180e50ae2031c74890471c3603ac74980111d3a141427e88291d2903ae23e95332251031e0088e9d037e3a642b880c51b6603940f980111d3a06fc74c85710102127c07287610ed220443f6854f09821b7c23c8ea11d2e17e415f881d1042019474a40c59d32004474e849f0006039407d80ff01fa35847478e6b00be03148238e91078a0ae4a6b8761156220b2062ce9900223a7407e8e6b0ae203ec0728e1b21da1d9438a80628023000c74c80e5029e39ac16580111d26040c6b085c300821c4438987170e961c7c3b380c71c920314894807103e636cc2b580ff1f2e3a3c29083c502ca3a440878106818b031401340c780223a4c0a781031ac2170c38887c3018e000c74c80cb0246060473180ea818b0044749814f020635842e187110f86031c73580031d32032c0c680c51c923a5c09181810a423ad2081c0c7029e39ac00180cb01f636cc081818d032239246fb8bff03eb012c468410380223a4c74c80fb1b6611f40818e8f018e000c0a78e6b059644a438e87270e961fb484f8ea103ea411c1b587011c36450c72441f59d3203ec6d980111d2644a4391876702063a3c001814f1cd60b2c072909d1d21031e0088e930006053c73582cb1d3203940c480c71c920c7c08180fb1d1e36ccb3f804508fa44a47ee87230e4e1d9c3f6909f1d42197474883e7078a0ae44ba81f510ee15cc24e8e9b06bb111474a431f818e39240c480111d26000c0a78e6b05963a640728d610b86010487287110e2e01c46d9874b0ece03fc0f98e8f0ad60f147cb8e910a42411c176c165021e386a063c18900223a4c74c80c71ac2439401340c7831200447498003029e39ac16586890d0a3a6407280cb1a1a040c07d8e8f1b66011423e9129017e1c8c39287270ece1e443f6909f1d42197474883c5057207d417684bd2b36205c3e940118022358406384471d35031e0088d6101f636cc0818e8f0006053c73582cb1d3203940658573018e06240c680c51c923a5c05f8bff093610041ad836f0002001c8338e8c818f00446b080fb1b66000c0a78e6b05963a6473f87690fda0c7c06383f507ee3a5474b847922950c7e74c814f1cd6000c1658e7f0ec61c7c2b980111ac203ec6d981031d1e03948a28097063e11e41fb8e96859706f40dd8e91020f411c70d40c781f636cc00186850d16031c68680431bee0464a054011829e39ac74c80cb00de0d7470d81bb00223a6c2b980630e2e1c6c3b387ed23da041c74b80c51ab636ca062c1910189041e74c849b104d0306a9f8e488023053c735835d1c3606ec037805f00063a6407284411d2a127408380ff1d1e421c38a96391d1a089c008808701063a5c724812301810046001806f029e39ac2208e95020e03fc747805f06ba386c0dd8e99093a039484387152c723a34113868b01960e5474882cb1d420da488e812325c600421cac06f029e39ac2208e95020e03fc7478e99093a017cb26871100c50d76001811f20fd059e497851e829f059c74980c7019e03349588e8f019646c46d981011ac2000c342868b1d3234340a7847508f23a5c1fb86e31c920c7c42b818f1bee04647e9431f8006) (ReplayFast.packedGroup 6 0x70401e80e700ee513423a84790e221c6c74b874b0fda596c290931f2bd21264750864b0989031e0228e93088e3a6c0638e6b08863a5486b82c8818f00ac0228e93088e55aa022c04501da3a62022c189005615ac0228e9b018e111474c8e95093a03aa063c1891ac2439474c40118a2e0042022c50b008a386c063810f1ac24acc008410f9c9200ac2b5944d0e2e1d9c07490d71cd5031e3ea80458a1601140c4802b0ad613fc27e8e951d3a031c0cd8e6b21da1d8c38f809708ea11ec9868e96818f01140c4802b0ad634340638475012e1c8c3b390ed1cd6069c87340c79c9200ac7d78045031215ac68580c7012e1c8438e8723203e1d2c3b3901302c643b49678a3a818f11f474c4077a89a039c8b6406f8566038a02cc0771ac100ae0378e9b018e3a6402c85731cd606ac74e81d3005600040b48450818f3a6402c806f1d3615cc73581ab1d3a00ac25a810f217d016602c90d71c3606ac74e8059018e3a4c0378e9b09fe3a541fa84b5227e088485f405983563a740158e6b00b2004408c8e1a80b33a6473580c71d2601646b081f504aa059c6d9425581ee00046c6823388ea122474b849b226d07d66b08e991cd606ac74e80c71d26062410481f51b65082607b803d289a1c4c38b871f0ece025c94a80e908ea17320fac1891ac201bc74d8e99034239240dc9134835701bc74d8e99005606ac0c481f51c3600446b08233041239aa119c1f5043b435c70d4209837e44d20fac06f03e906ae0378e9b018e3a4c02c802b1ef60af20b3c02b2bb620bc4ee411f81ee0d9a063c06f1d363a6401580c71d3a15b424f811f1cd613f470d80111ac25a3c7ae871b03121fb4038886c823f031c74e806f1d363a6415e802b0002073c008811e818f01bc74d802b0002031c73581d302ce05a6b0d820f24b2125a0b3c001018e39ac0e98e99023f35841658208818f1024037802b018e386c2298011822a012c00840c7818e358408cc1bb00de3a6c74c802b0032052cb198189022e39fc7248601021f3ddc43940c79d3201bc74d857301ee00acb4787170ece43b40c48026817f43746b0406f9d3200ac000810f1cd603dc08f8e9300de3584222804b1d2a3a7c00c83ed0256052cb1980c70312046408d81151c92384470d85051d3a059c0f883c30a3e1afc49780bf0abe453c2df821c82cf059c300413b81ee43b407587691b661fb407284c080df01bc0b44071800211d423e8d8d1b6501be08f8e932d1e1c6c3f687170ece1c443a5806f1cd603dc0158129000206248728db3035606847248083037207cc2b88e9d2102147c70d813b2cb601c453296271f65047e73581690466386c00c811e8467110474a84471ac203dc01585050a3e3a7449782550abe14840dd81890ea21d9cb2d94d51c920f0c0ba8fdb043b093c74841698056009a087ce99005600040878e9300b2111c2208e9502d243147bd81b5843a3a720b4ce9f02563a646b080f31d2a06240d2819b1b66392401e944d0e221c4c3a5871f012e4a5423a8e9707ee4bac11986c1023e042470d81c10a0a0594b298e9c821f00ac0878d61088a3a5474f801907da12740a58189034a36cc022847d2252040c1ee872104a61f240da410f8056000402f80f32d1e1c443a0874b059643140a5820b04123a740db81cf039a074424f8e1b1c920eac748810f20262ac41cf8a310a8605a2165c189034a43946d9407181ee358402f80412d1e01c4388871707861d9c0f984bd10420acc17193b91d1d04ee5f99116806f0b2c74d402b9d3e04ac09d8e9b1d3200040158037084e0b84221831f07d610f420085730ada39ac74e81d3041e4d2c85f86bb2cbd100653b8a7d0bca5cccb8a43eb9d364bb405c80df1d3a402415e431f9eee1b3c18f80b908c50b8609d82e0872b420470d42ed94a629642f08a54806f3a6c74c8e93249e11242b18e9708ee29442b9856d1cd630cc74e402b9d3e04ac09d8e9b1d3234347e184212e5a1a0c7a284530d9a006414e9367006e09ac10d8e8f1d1a19441478db3005606ac7359155220d04ee26e8e9909d613bc749813b08ea0bb46b084451d3e3a541ee82530a360e541e286112a1d0f7681687e704d63a3c07c865122350f161b696a115090e5630a842d047252521b6c5e111610bb668680f300825a3c389871b0f8e1fb444b84111d2a0fac1f78e971d3e023c8d9852f1d4246142e58fd28277142c74c851b0276296435386c510be1e5c094801914064bc450c413b89de3a4c09d8e95093a0194000847d08ee36cc6c780511b1a39ac0c481a11c92020c0dc82ed01ca3582176c1b901ee342cb4787110e2e1d2c3b381f30ae23a748408e1b0a063d8cb2d413b8a3613bc74984dd000211146b08e9f01e60104b4787110e261c6c3a587c70fda0db423e84771b663a5c6c78d8d0ac639ac0c481a10276148472493b120fe06e4176436d94b2105429785e10bca3a8452a862b14ad0dae74e8e9506d313ec74d431f8abe561c74e42e19d363a54165c4ff09f6386c8408e9c859313fc70d42bd89fa386a15ac4fb1d290abe27d8e9c853b052c0a3811b09e108d66b080831a1a08d445e83dd1d223a3c15c9716846b000484241a99d3e39ac1e180191d2a12740328e8f01f219440d48ea11dd6198c2eb97190f121e4c41e87d70bce0af42f441a9833a06a40d28e8f01f2)) (q (ReplayFast.packedGroup 6 0x774304859501c656c474791a90ca21f9c41c85ea81d7137474d856b097e041a04bce991d2a127404a8e9b01da00446fb8043012e1c8439387390fda03ac09b4103812a3a6407680111bee010c74b8479012e1c8439c8137002237dc0218e991d363a5c23c80ed012e1c9c3f6849b01d7143426040959d3203b40088df70086040c6b080951d2e424494a40958206358428580151d3203b40088df7008602442208e951c6a01dc38887130e361d2c7ff87ed026e058c73581ab04420044076809108823a5471a871b0fda12741fb808f0afa03ac4318094835739ac2208e95011e142c00084bf03ea3a74a248e9f096243040e981992d7624bc775875682c73a640088df7002a10240d581631d3a15ac431947922fa3922081c447002b3a6474991290e421ce48728d61002237dc02181031d36005426f8209026a0d7489487210f9240b438e847d0102019410e83ed04a6104c37c86b10bbe0c641c94209802237dc062c10b021a1faa00ad1290e421ce40768043018a005409b4103a2521c8439c80ed09c2443c00a80c481d33a6407680111bee010c1048e9b01d23a4c2709129018a1c8400a87dc81d3192474c80111bee010c0748e9708f2126c08140e981d2082474d86491d3200446fb804304aa3a742b6849f1a92148a12ac0e904123a6c74c82551cd615cc0b1852284ab03a41fa85230467023c0088df70086513403b84750ac61b8c04ac521012a3922074c2091d36192474c80ed002237dc02180911d2a1274081847508f23a5c04783f701d239ac11986e323ba594472484f30a4209546b080951c6909561fb83d3054a013a119ce9504433a74282822681d312740088df70086040c23c8e9708ea03b42b993b50fd21d9c0f980e9037e39243718e9c843b1274110420984120d743248e99002237dc021849d043a3a4c110c47d0205087622382098c923a6407680111bee010c6b090e51d26513403b87110e3611d423c874b0fda3a5c04784411d2a1274262856b03ea3a7443196511c9214848be80951cd507d63b88505044e39aa0ddd5e905e906ae0088df7032215c40b14095802237dc0c7810d0e221c4c3a5871f02ca00446fb818f000207140e18e9d1d2212c46cb91710129069e16782db1d1e3a440b4c0f5213904ee28287d4804f009c22180271d32358407980111bee00fc2b580010882431c74f87170e3604ac3b387ed0276059c24c84a101c65d8475041678256000426291a90c963a3c1e78ea082773a6c2b5802b1d3a161427e81cf1c3500ae0088df703ba074c0ec8e1b1cd639240c590ec804f15ac74c80111bee3a4c013802b036e11146b0968f01e61c5c3b3813b093e3a742be81d91cd639240c581f282773a7c74c8d612d1e1c6c3f6856b10da46a423a847d1d1e05646d9402b804e3a4c2b58e99005615f474e849f02ce012e000968f01e601c438d8e970fda023c8d984c500963a7a015c0271d2615ac74c80111bee000473580f7005611146b0805f2d1e01c438887171d2e1d9c04784af01c6147415990271c3643b40c58e4900c63a740ed93d711bd00ae74c8e6b004e3a4c0158e9d093e06fc09d8167888a358209dc0f70ad600446fb80012d1e1c5c38d87670fda07cc4368189032211d4a1e8db2805715ac015811bac86386a038d68f15f21722015c4b51d3239ac07b80111bee3a4c023800100c206eca5c818b1c924b5c07182b300c600ac74b4063896a46cc29991d50ad100ae043849b08ee3dca013c587004e386c74d802b03a613f474e404b8c964c8c750402b9d263a6c0088df709c2000445d8e9f1ef2299c8b283d52a5e2982013c15d0b0d004600880630056046c2788026802300ac74980110002343474c8071009635840b38db3055a52a2025c04b0032051a01bc041102900ae0158e9500c600da075c4b12c464c8423a8db301da1302015c5231d3204ec6d9803d01d60fd4015856b289a1c6c3f6816708ea11e474b808f095e158c0b48d490c92069c750864b1d3d069e1fa856b00023a7c8d48e8f059e038cb928aaf16f505a6000849f09423a747508555264610fa0b3d44d0e361fb438b876701ce0044015856b0982127c250849b1d3a3a8474b8e63011e1ed47248e8f01d203ec735413b9d32110c6b080f306ce04ea075c011005615ac00080eb1b66363408c8e988277004474c80011b1a00ac2b580f3018d04662218d6101e608ca075c1151c36045c72481c10106018401680631d3600ac2b580011a1a110c6b08e9f1d32039ca2680eb0e22063473584fd1d3a074c25a918501c63a84159915a80c700ac28b80278022009a022c517004d0046015856b031201146d98051034a06847358e49010606e40318e931d3203dc0f987650e2a5a3c6b081191d3611140088e951c36019424e813a823300ac0228db3034a142c2c34063808a36cc0d28e6b034239240dc8189005615ac74c80f703e61d9438a806302323a540228db3034a00ac2238e9b0b0a13fc1ca41198a4601146d981a51cd6068472481b9005615ac0c48e9901ee44ca063c475091209ec2604045805606242b580451d26031c6b081191cd63a640b1c0e7289a082438b8e9d0ece38aa04ace8d012a3a3a08cc0c7008a3a4c0c4802b0336392410e8d610ad63a640758e9e821f07043a0874b1042404c0b182b3073e0d6c1db8e9081d7) (q (ReplayFast.packedGroup 6 0x133c18b85911f59008e74c80431d265a3c38b8767093a019401380531cd603dc04780111bee000401580e30566012c72485330dc615a401a8023080a066426491db0161012e04181b903161d12013c0531cd63a6407b80431d2600446fb80011d3a127c0df857100de07cc0fb818903160f0c8d080af1c923584011968f08e61c4429088110a9e1b74013813b1d29009e74c80431d26004491680270096075c0bd83111d2101be0218e93001a1d9438a968f1ac20d740218e930eca1c54b478d611d3a014c735800d002204ec28280598132386a029c0431d26023c0008e9900a6358402f80f32d1e1c4402c8e95095e01bc0718caf16ba074474e8e491d22127c5588075858e0afc2fc8ea080df023c74c805300b23a54257815d1c36010c7498d612d1e1c5406e8e991ac203cc02f800105163a440e3827101f61ca4b7b8e8c80b3089c24e800d00863a4c0298d612d1e1c54079805f0002141474e857d10c632bc72482b301060704396405380a636cc0218e93001a023c0008049088a3a5474f806507da127402c83dd041210dc77584b305a23a440378e8f01f2194415c95fd051a4c543b58e490312070c065406f811e00040a795e10369016600680531b6601242228e95093a019423a93951c92020c07281c50382046c74e4053802237dc04b800d233e386c03a8e9d039200446fb80610102010c749804700023a640768505093e3a542578b5d088a0acc7f88058808700340088df7008636cc2208e95002a06440c78e6b1c92467c70d850500ea3a72021c001091201ba006c04300a6003400bc4431d2500360488189001a392400b8e9d038a00446fb810d1d3613f470d8e991d9e072a048c053012236cc0218049002e3a740068e491d3600446fb8001015e122427c8e991d2615b427080b30a2a13f435f80271c362f9c7be818b1cd502ce2b6849f009200040578475002237dc086880110063ffc3f3910f09fa13040c58e1b01f239ac7c38e8e80a7005c1b54043802e3a7422a80431d31005e05980911b66005c05580111bee122c0068e490002343481580530316432473540539d1e02446d980b31d323a7c3288017015600446fb8e9b09123a4c27084f920ee2b1a00bc0111bee3a6c0488db30166122474984e1008e3a6423a800d1c9204340008d0b00a602b40c4910f01d61cd439e873f0e7639ac821874b0f221f3438b8caf082a1044b4782b30b4a005c6b0826b066e3a3c7468e9f01f209dc3288fc105dd02ce25880111bee0034724810d012236cc74d800101ce3a4c07480b3016257340c480231ac2443c39b84730e6a02dc290912c81d302446d98053012236cc00080e9015d03ae0088df71d360034724810d03723b3c74c40e9871a3434b6440e7812236cc000806f9a1a4b148d6804f871a5b22006c0911b66023c0008e99001a3a74258853303b2038c159804f0312398c0c1801f024602bc05691d108ea0a348a782cd1d423a3c25085a0809f3a6474d80911b66003474e84b10a664c8474980111bee138402381d90002023c071804f1c36042c88787350e7e410c3e684ff1d2a158c23a8411002e01bcae2819d1cd615ccb7c406f85660d6c143827d1d19013e0068e9d023a41fa006ce99012236cc74d84550086039c081819d1cd606fc07484fd1c36075408e800d1d261224027808f000203ac071400d81ee15b40df81f30eca1ce43b0808f08aa00446fb8001221e002c006804f00de076a081c0e7012236cc22a8e9900863a6c0088df72342122474984f909c22762073c0911b66115474c80431d3615b424f80111bee06248d0847509123a4c02384e101ce13043f387c910061054039851481cf3a6474d818908aa010c07b8e6b01ce0af2021cd6101e6010a075c2b30092573401c828d0502084c2d18e8d04f255e40d340e987fa0ad2048c0111bee02440608e6a812300446fb8091012f39240c780148123115404880971d3a3a6c0748e95002a06246f082c881d3115404880971d3a074c0008caf09623584047801107fa03a47248533002a06247a481810306007c09182872ac21dca074c3fd002237dc0c78232812303a422180911d3600446fb80150312063c72480e71c3613f474e84e9261903a674a8e9b002237dc00a8189031e392416480e79bc215fc7be40c5802237dc060c1910029025e6b080e70085025625a83fd0ac611d404780111bee000489f8095005607640e981df0ec21da47248e6b1d221fb40c591571d323a342fc84c109423a8204ac59b01c615a417d928b0c89010e74d8e97009e010c229404f9d2e12bc15a40439d363a642b68d61093e00446fb803f218e1c6c3f684c108ea4c7c2908d611d363a640088df7007e431c27e8e1b00861c6c3f6856d093e11440b38e9e808700446fb81cf03aa03047354015802237dc0628095009e11440088df700860054081804f1ac251343898fff026a0cac09b84dd0e221d2c42b828d00ee11d41fb808f095e158c85885af04e2182429080111bee0004ad880e3036e5d5c98e81791c91013e00a8443002a025474d8103002237dc0218e95012e11d402781370e6a1d2c15783f7002237dc37196511c9214848be931d1cd6070c1e98e90809f025c23a8e991d2a127400a80951d36040c1fb808f01d2000426e804f0b4a3a7c07584fb09fe143c74e8e1b0962) (ReplayFast.packedGroup 6 0xfd402a80171ac200446fb803f01e6431c3898fff03124e54724810d026e137430b84308047005c6b080111bee00fc74c80f3218e1c6c3f6800d1d2e126c74f80231d36002c73584c1098615b474e81d3009500060088df7002e358401f8643002237dc0118e9b09c2005c6b0800d1d2e0fbc01f800b1cd600043e38fff082211d423d8db3287a06240ce8043221d008e00b8d61002a003474b84411d3200ac7494017802a110c00b8e9b1d32003474b80111bee3a4c02383ef08ee138420880270f89005e2228015801639ac0ae800d1d2e3a541f984a3001639ac0008e1b002e141427f8e9d1d36074c2be90c5041e062400a80891d323a7c0d485b72bc23a8200ac0151b65005e6b08017002237dc01f800d1d2e3a541f984a31d3203cc01190c680575a3c38880278f86117200bce1b1d3211d40068e971d2a002c735847908ee36cc749805527ea4e540c48e49002e03cc6b0844709fe3a6a00bc1c1002237dc0068e971d2a128c032800b1cd6021c28284ff1d3a3a6c0e984471ac200fc8638235021e1c42005c00b1d3215c407b800d1d2e12940088df7002e3a540138e93008e0fbc23b8071098235843f384450f921e7474d4027802e3a540628db300163a642b881bf002237dc00084431ac244c408c8026802f002c00b8e9300560da200bc00d1d2e002c74c857100e2005a015c0c51b66002c74c857101ee06fc0008447017e1d943f3807503e5009e0c491ac802f35840058541002213ec09d850500b23a6a005c00d1d2e002c24d8e988017014c75080171d2206f40138e9b1d3a003474b8087002237dc000800b1ac200fc077881501221c5c15f87670efa00ac2b98e98801700446fb8e9d00a63a8400080171d22018c0058049057e1df40ec8e49031604340ee8e1b037a009c74d8e991d9e13fc0c38e928017009c74d800d1d2e00446fb80610016019470d8e951d32110c74984e108ee01ba024ce9d00a63a8425c80171d2206f40138e9b001a3a5c04380111bee00043988791018a36cc0448049012a06240c580ad1c920a340ec80e3059e3d4c7474095837a003474b808710421d8473f8e9880a7014c0628db28123017c0484053802e3a4416381bd001a3a5c04380111bee014c6b0805f007e405a048cff11029014e0298e93002e3a4416380271d36110c74a80651d3206f40068e97010e000407b85732cca402c3f680758312031c8d64053804e3a6c0068e97002237dc270805300c2002c70d806f08ee3a62037c00d1d2e0fbc0088df7008e10443e287cb0f861cec22d81370a4206240c593f31c91014e0138e9b002e3a44029806381ee3a62029c00d1d2e021c0de82c7006e35841f780111bee1384023872d0e56129c39c87c9206a1d84208847508f636cc02491a12b9a06241468169221e3a3c00992bb05823a3201bc05f01de3fc401b4043821a392200bc0271d363a740068e97002237dc0008e99018a03dc2b98db30112453c75080171ac200fc03888151a923a4c38d864f0fda3a3c0638158802f009c74d8e9900023a740628db30112453c75080f7002e3a540068e9707e63a7c3259281205a1f9c9da4017800202248a78ea103be003474b84b501c60b34747864f0a4e005a013ce9d00a6010c0088df700a63a4c023800d1d2e009c74a83f3094615ac28e8e9901ee11dc26087e7205a1f2474f8253082616d42d2836d28da0bb2029c00d1d2e009c74a83f30946019404380111bee00042238e991ac23a7c07b803f218e04ac05f87110e9e1f3c3a084371dd6453c74881bd2c9a5bdc746877d03b207747248e1b021a062c86a93871fa20552021c0271d26003474b8e9908ee03dc74a8e9f089a010c72481d90096446c3f387e5205a1f641298eb51dd61484a80404b82560004328864b1d1e5c747504043801a3a5c74c80111bee342c021818b0372043423b804707e6019404387e70fca40b439c87c90dfe1d34129813508260c642c68165099e3d7a021c00d1d2e5c241358e8e804f003474b84411d260fbc74c849b08ee11146b0968f00474e5c388400d802237dc0298e6b001a03046d9400d80463a640298e6b00863a742b8849f004e3a5407b8475001a1304222811f1ac1010e0138e9500a639ac74c80f7001a00446fb8043088a46cc7248d612a7e148404a856b23aa157a021c1d900c5009e0088df700a639ac0378e490372020c025802700463a6423a80431d26023c0008d0b01220acc07181df00ea3a42048c49d07da019407b804710421cb484587c5205a104c7c6825280df008c2458d0d0346009c000808f0096076407185331cc6571400f80ad04fe0ecc2b4404b9d32014c73580f7002237dc74e806f037e15c40f9818b02763922013c0231d32014c73580f7002237dc25884611d3a01bc0df857103e606240c58e490a0a4fcc70d402380a639ac0218e93002237dc0008e9901ee008c06f8499095e12c42598e951d3a01bc75081bf0ae207cc0c4818b234202bc7248d61003e5a3c8d1811f03021c443b88521102218742a74023804e014c735800d002237dc0118e950ac64c3429084451c9254fc6b040239a1a008c6b091a1009e5732011ce99093a010c74983ed00ca009c2a080531cd603dc0088df7008e1154685968f23461c443a586b1004615ac4318e49010604340dc818b10b6059486a86f91e72))))) (q (q (q (ReplayFast.packedGroup 6 0x29cc2678f630da611543cf91af066204a40974091abf2146c547851714fa15042a18a730032012434b830708aa13448f38a5908fe1b4c204879f278501d6afc851b151e145c53e850b0d3a279403a8a850d26024426880950a82006404c860d23ce3e5452c9601149102660248a850d260264ab29780813327e44f2830708aa2a3c3498a7d23f2296204ac0912bf2146c03a85170a162a143498a7d1f963f947d584932f0204a400c833100910246afc851b14e657e428d851714fa133c2a18075150a1a4c2858f631fca115424984210c16123a03ad5f90a36145c53e8a8f0a1601d453984cf0a860064024869704ea296404c8f6280eb109cafc851b245a04a45138019298a0122038d255122501be2f0973314f1012e00c80498086011c025804900c6282c02380f10129018e02180470206012e7f18a108087011c02480950086284423a810301e6282a021c0470096165c021404b808e010c0238a01009242d428e809100c5012602380490087010c5054049809228442cb8a03009228440258047125e0d5c500806f2169012ea29804680935b0c5694047809601c450980751406012450581031422011c08d404980ea280cadd8071141e012407b916504720c0420480eb13d103de07b8a00809301c450795bb1426041c506861d00922804426823913d1012650980490a16041c50686ab24b241645084107942603dc50087bd29ea284207bc23913d201c40838a0e809308e407b89e900e2283c0248a01020f0b9cadd8a13291227f2024ca130226012207bca11254227f2075c9d109b219444db4075ab76284c0388a0f0d5a01d450880eb2e46474a03aca13009255649ec851d141a150403a8a0b0c2a108c225826d0da101d60388a0f14264fac440882510664b4c2d340719426012c03881070092040c03a8a1080e3012c509807101ee0124023c0470227147492c40718096044c509404b9426047c0258a1102065b0c505404b8b2e146c505811d009601c208fcdcd1422040c2178a0a823b496402341139422040c083ca0b01ef03140244063ab76041a024ca052b76282436e91210cea132c024806314161c2432484cb0d5a227444c840b081e10345018611281250dc30d87f128ce1c0c37092671106221c08987fd103e580c2bb849d01ee130c3f3901f0dfe213c2c6831c80c7183ca1b80538fe208449a94049941e0124031810300a62842031d5c31415012650286750dba2824501834d10361fc4a90804926a5014e2d28a052b76282436e8a0f0236280c89086ad0cea132c02987bd141a19cc4fe858b0c3a4eb437088811106215441883430291014e50286750dba4484add8a0914024f744e8806314022814add929d2206014c4f4411b941e282425f85a50dba28142068653141a01c43de8063140101c635686dd2242546a025c103142227f41cd92591401011e5008a0b008e284c5019559141a14740258a050232283c36886bd132a186c0384119881a162c2ef85a724ee209417b404b9416011c5099557239226844fe40479fc6011a021c10314223f8c023810314221adc7d8850b02062844500851b0096010c50141038232040c06b4119a732283a081c5e10205043e4e384d1245a0144aeb4047821e28345008dad008d043ea29869310e250b450841078cde2822081d733141903ee21392250a2e015c14e40f3940603c607593f7141a1a94964889f29a65d6cb9140eb8bc6179450693f7141503a6551833081cf281451e8a691af6286a072c6ab2685032e1ef8612818b16548cb80c4818f17e433640c5a48223b430782ab284e369c317860f0b2a16cc882860305360134476826b02b20974316827305be006413486d1077a4bb4285814b00020314ac496e527c6480c42f877f052503160028e0b1aba38142ba8e028183181c31883f0817f3bac4d440b7a2a221fa059c6d70cfe0dda057c3d92c1102b635685470996143434a9425248a53e442c870f207606f407b87ff09420b1cb718508814f57340d840a18b2a116411882432d6e11c401c409988aa3e9204bc6090676459204ad66d141d014602881170342051a03ac07513f9010e5048a012b76010c30c866e812352bc02140758c22502434c889f00ea284c36d86350eea1704af240758d6a43cc16f94090c36009c1858a0080e32834355869301e227f2037c50b0095018e1cd89fc808f18e402340439402010c4ff40598b2616cc02ac44125ed011e7db839128ae150434c9559125e28245028675008e1c32025ca090096552c508404bab76281402584cb1412284c89094b504ea51ec30d8a0f290e282a025c699141256ec49780472a2d01262048048808f010c4ff95bb140a227c0f19459008e0e0450386db267605d4a0195071d5e00cc19a85f50f35010e50495bb140a21bc7de8f4b10be010c8288a13216a012ca8b4047941219d40234043a57a010a029c1e308cd012eadd8a0528b2142c0f188590fee011c9a98a0708123e8c501840d00934594505404790b220343fb947925be1024094854320d63cec7f2815f08aa11dc0d68a03014e0284248404394223d1c4fe402b96be0e92013c39b2685008e8fa80178aa6228416d86f2802b147c4398d548023005cb068f02801b59c476f400b819a0b3c84b4001801639ac011847500023a4c00a8e99001a3a5c23c8db327ea) (ReplayFast.packedGroup 6 0x2047dd417f8032496434c817f031e146c4b2418f9242020c0409319032a3d94477417f831a01220a9c019032903fe00c893902fe240c4d8818f044626240ca80ff2792271207fc175070e01fc0418087010202147f394450cfe33ac6778cb50962054c2fc80ff0cc1063e0c789bb003224e44b8890d207e47320c7c17f1206573c4e2801912721a5c4d88087010206344b8822323f626220c6c083010a475a0bfc17f0317006449c417f8d2e05fc48c86d30f0e06320bfc697283e265c7fc817f1362021c0408d95138a46fc4c48083010a1abc0c3d1d712e105fe0418081003205fc7f18939030e25c448687ad0f5e1e0c3ae818b120647ac0ca8997031a1a747ca8918831b020404282968317006449c818712e224343d687df0f060204042829712320c841878989239627120c3c01906f60eb42988187120605d4ab491bd06ea17e437841879272020c040819523123eec4cb417f9fc626c2037c06f2a96287a037d54b0d52169435f9301228e01bc200809281b3009406c834125f5036634880d925f2297a084c5e5021105ee66c8cd10c9e337200ec01d2b2505e6308866082d31b4c82c879f01a64d245af41678bfe56643014165865a01220b1c98b009105860a5812b25ba382a0aaccd30db5054e8a8837282232b6c0988c50821f45c4b2a41098032283a069d7a50bca105a051c3972d225a5a049c3c515122a042f28a8a80cb15642a495e480c318dc07186f1059a198201bc6930da60c0c3cf94b28027151c05184bf0ad61ab423a80d30c42188c032827520764cac7e483a310de40fc42c87e103da472c36e861d0eba01840c4835b006e024c0c68e65233638ec935901b0ef6004c088827906c900de23a84851bb200dc8d08d7080c311d40c4835b29d201842b384b1096a04240c68485081200dc78b8dd7234235ba084c109021e466c730902f1cbd043e71c902f1c6d042627f901b1cbe04240bf406188ea07640ee810f1c2a0184b71901b032e004c08880930eed043e0c4818b031a13d46f28d8d1b3901960518475097e034c31186210ad61b74087855f0a42054c0f681e700ca117c2b38d4103b207741d08cf109ea338a032c4b1096a352c6a2808700ca0fcc39941538dba15ac08780a3097e062485e8cfe821f028c25f85471a9d034e2a386ad0dba15aca33870f110e207c2bc8d4f031253a46a984b90ace0764678818b031a335c6c68cc28147054c0b181550312043c069816102ce182c32486dd0ad611a40518fa30666102434391e72e865054a6c8bf882c3034c0a9816302aa1b748289263110254640b280a31889034e0aa860b133206241ad86dd0ad60584234828301a505860aa859b02c605a40b0930b1f9a203c402861b0f624a2413983650cd221ba0b4ca6d0d264cac50e416795021a4c7b08a6e82cb054c0b188072a324c2c630410f82aa054c0878a8b02c6151c3568165150a1a4c7b08a7282cb1b74ae580a30c364264387415382c6055430e93ad0762220444387a90fe2201c40f930b02a629b436e80a314c1058eae1815582aa151c50c954511025464529415582aa0594459816282cb165c52641638a8e51f444095450159055652c810f821e4d520a9c5470a1a132c21a84e5209215da0a7c6b90ac9052625f8695248e3dbc3858216828300645a2413b8cca1b44aac851d04de1af209ac019009251ac50a412f80320124348943f1429048eb458a18823f0e84a6f411da5b24bc2067c62b019d028647680a080ef00f403b40b79ed202da076c0ed2529046e0e0965a821f14442c041078ab208ea081c681087103de34d8c2081e71ad40a940f18efe0fc41398f3681d70584295922a819f1ae44428607288d016630480588133178c04ac6c310be21943bf870b00ab3cdc3d994ec808b0a5431e92368047165430495a3291611cc07080cf01be0d4200bc6b91faa41cc02a937e8023154c03695dd1b56154c00880450402066c335853b0d06005c1148022808b004400c85532cf24ebc0228011812a23746d5855300221bcc37a86830cd607340cc80110aa61bcc341866b24fa14dc8d9934d003203c404a820106b247246f1802bab1201cc90f40118132154c00880cd01d500460e880951b56154c00882d105b612cc07b83b6802307441c880f1013203cc16b83b30aa60254a2b801906b209c42a99457003202541ac88a10d0619ac93e815f0a6e46cc0088e27151600ac11283f881e7154c45086830cd602546d580f301c5026604a8dab020a026495481d122e2040c45091bd040d040e0e880950aa612cc07bc911040d026608285530de61bd434182cf0a6e12cc04c40f1812a154c06280f1020a03dc943837f25521bd416797652bde026207bcb7b032503c604a855301e214ec29b86830de649e489d40f18aa603c404a86f511421a0c335927907e103ce07095ef02ea45ca078c5530966190404c80eb8afe040428e8019012a5e3a04ccdab0aa62d7416890b90cd502566d58553012a57740fe95e3040a038c32086f4812b577406f855307a2080c237918a81230664b05407580ea57e428d80190092145c34b8a7d0c0e53dc8c08a9280eb0064afc851b00ea296428b8a7d151e142c024809109024b0c40d407580ea57e428d88e1084202540a08a84812b146c28b80750842006402480912bf229f42858693021e)) (q (ReplayFast.packedGroup 6 0x1fc007808311020e6ca03861b0c9a58148918086810301fc007801301660274050885f0d521b0c2f188d30bca020c4408915116e583ca2589be80ff004c05980a10f72027400782e7078e0e4442f955d010202148f787810d521b0c2f188d3290a22d403f409d801e02cc00c891f013a253c11c88f51211027600c891f001e223c009400f8142217c009800f12aa02744a7942d2e66234a04ec00f12aa028442f8013018a43dc4a5400f8142220442f801301660f0c35f86a90d8602741cd94071b72186c00785b50b7203041f88f3d0c260002007c0a110be004c7a387a3001e02f405d862510821dbc12884fd0691030600980a110be1aa436187a3285a16e4a6e80ea813b004c050885f0182234ca1680ff013a59b44df409d847204bc04e966d123904beb36807e81ff004c050885f0182234ca1680191372283c11c809d122d030600980a10f4603044e4801923aa283c12481e48183020c3038d790c66247404e807e8107004c059808301fe24f4050885f0d521b0c4b987b9025e0f1c1c8815312da18b44c780c111a650b44b34153802602cc04180ff127a028442f86a90d8625cc1e185e30852234a097c0b300260b7c246896d05ce1794485823912cd03fe050885f0f46004c059808501fe1aa4afb8fd10d86092416f818d00fe006424691d5126e178c46940ff8032063448f40838142217c00980ff20ae04bc04180850166004c35190610c3602843dc906505be19342ee8954825f020c04280b300261a8c83080a110be1e8c00780bd017657dc7e8818b20ad03fe097801281d7006449840b3802602cc0f588cd002603fc07586c324aa03fc07580130d8a143c45c40ff8d4e004a075c86110ea004a059c17f127e5de400940a18e0e004a043c019120d004e04380131129021e4878086813b020404290ce810f00640598042802703fc0438013003203ac050809d11f223ec4748f3b032a203c3d8890d281e23ba04ec013117e02cc457809d01d6237c4628083010e46ec0f787550eba20143df91e10a5103ae46f80130106021c05085190afe1504075880f0a5222fa075c019032a237c34c91f70f6204d448680488143020c04380a10eb21d547d5880523c6006400980ff11f224a44c6813125e2251a050c01901fe22440be88b8813b239400988bf013a237c34c96c90106021c296880f0f62133c059808507120dfc05080eb02690286491890d12b9027604e880d0141027600980ff013a23e2050c60d11be1ebc9f48190813b020c043852c8027012c46f832b00261a640ca91f70269004e07f80130032063447440138026237c34c809d014205dc4da924d0252054c191893a82ef004446240a1813a020c04080a10032004402491df14bd028600980830102266c05087af0eba47ac03f40a18026243403f409d832e46ec3aa903f121a012a03fc0191275004e07f80b30dba064c2b5807f11e202744bf80a10d5e004c4ae40a180fe02cc04e897f032625dc8e587df031d027605980ff00fe23c40c981a10c1a237c34c808301024624873897912ee02744ae80a112fa09048ef89228143021c040899e813b01fc05988df0d32064c0d090e712ee18348c48979010e02040508d7912fa234c206858b090501fe0c988df0106021403f91bb0eaa1d7c81f922b013a05dcaf9819b0332068c4b34199832601fc0bb80a10331066e4b680a1137105de04e8083010a064c03f91bb0eaa40fc91581a10ad61b7446f86af2d7a25b204ec083010a064c03f91bb0eaa40fc9158f4b0eb61f7c3af86dd0ad6021c04091bf2be602743578177127902764b080a1130d01fe0c980ff00fe021c040819b013a028447988fd0d26069c8fd8900834f237c0d1c699293d066e07f819b0325068607f837f032e06640cdc8ef03221ec42f74199810602148dd8755207e48ac4544197816622ba0c9c60d11be1a6407f80b3010602040c988f112f647dc3a3895d124624343d7875d23d6065c4bc41938c1a237c9f4860d11be03fc0c988ef14621d1c49086970106020442c93190eba25940cbc197025249320c9c083010a48ac81f92570095064607f80b301060214477922b11e1063e91f817e81ff03fc46f418ba27a16e40f44187a4320a141938375076a02420bfc019124503feb1b80190092061c1c08081010a22540bf88a8816703fc08980b2830f065488b417d810602048f580488167062c059891901020214195819502fa0dec4b8817f921a1eb43c1829682fb02cc48c86db0102021436a869d0dae265c0c78785052d02ce0c38903010202141c284570c1a265c0c787af02fe25c42d5828503221b6c34f80b3197624e40be96dd0262333a0c8c9891206020c0438081134a46d4407875f23d624e423285890b2a26ec2068482831f061c481808301021d748f5938f1271061e03f8083010a063c0c88019127255d433d81871c8218340f041919232020404280191272433c4ab418f8316255c07f820d05be0204042831505fa0a4448c417f921a062a07fc0ff118a237c00c9259117e05fc28d88b882ff01240438083236a203c3d8880b0fbe496428584e30812203490384cd0d2a1a640408131121a22a44488af5114622cca3f91bf119a23649ad85890ced054e90d890c81ff03fc462817f00321a640c781531eca22420c7c37b032a462402488b90106) (q (ReplayFast.packedGroup 6 0x283c2ca86090d2245942f1809708122b9c59e8045153d0136039801900261a445728b31153a2cec14c82df05ce123450740398072143c7a1403980e61a4401c943f172900e6009803100221a44062838f22ca025c0a882730da63f2c3c3948511ce178c5cc4031805e00c46bf8e470c5a041c37740318472004c35f8067012601cc2d4402f806200bc287804d006100be35b802f1736006401c8b48805f01fc017806b018a004400c86b7279a1aec3508013147a020402a916502a209cc7e588531f561e0c47385e31586283a040c08100d50156361885f10ca1dfc385838f15c20154507407f847201ae017801100321adc9e686bb0d4201ac5458c3b16922e6c9f68c4880d71a8482c86bb0d6e59b4051402f806200bc026c0190d6e4f348e24039a79a50fa018c6b7004100be35b887280370d0409e40059b420ce40024013809a08e402695c30036013434d8013003201fc304859502d6100c21d821f09aa5d7a00dc04d003600c401a802f1af9006e00d804d0132004c01c975f009a026400992ab04365f4c1d7860900d500e61bd83ad29a100be304804c80370134304804d047e08bc00d81fd204e080c340869b002600642d980fb0836052c7f3802f0306575401c401b80fe1a0404c804d0c12004c00d4099809a0206340937880ff0204026401b82d6006c9f7975e809b552c00981eb009a2ea435490592cda31d42f1814518e501c6ba0930080d7040c37a404d809a1a9ca4c8fae809b07ac026801300d6254c04c86390c7e1904bc8807f00e200bc0544071802601340f5806b12a6026431c979100fe190431f86dd00ba115c058970b00e102c698980a99d52599a04cc01912a607ac02680130dba01743538099070a115c30685a302965c2c03893a32626360c05486db08da5f2c5aa803880e31afc00c802b12264d440388b5f26660fe204cc06b12a6026409283c0813301ac026802f03d61a9c00c895300261afc30583bf030a01fc2c38ea90afe578c77a86830cf23f0c1c5802b02965c2c703407f80321b7402e86bf0a16145c015807125be1fe43fb879f10ce0cbc5af86c680e31afc03f406bacda0134009806b03d65e441dd404d875a22d40388013003207acbc8804d228253043429231162230bc14484e7030101360268071075a0dec009801909ee09a412f8099047a06041be8557285d01360f5804c80ff028c964407186f60eb425d40138022004c0f5979f25f50136bcf93008027004c97d80110ff5004e34d807f291a377c268869b002200640269239249e107c2d785b109da4b9436d8fbf028e136c009822d08de1b9c37590a707e20f9c7f7829e809b142c038402d809a195a00bc0192cda005c062860f005a5724a748f84805b005c0ef81dd03b20344307822f018a165c8e78d7d0abe0a9400f8f2d2b0a052caea9464802f49048e78159002e1c1435f85a50c9209a41358fd50d024d6c2208d651dd24efc6e14017a482005c1858239018a09a47ea892f0d061a049ad802d239e0a94105804d0a6e0fea016c1d12abd005e00b90292cda165c920830b0c1e557c1dc80d103ae35f4307801924821a6c1348fd52baa4c6c0a54017a48209a4219860f045e3f5434095ad067e005c0ad97511c4d005e0168fd50d024d6c20492410c1e56b47bc850b0d0a1a0c9a6822f05f2005c12d830d0616006411c80c5239e02c415294870c3614dc0c783550296039c93e8b810739039e093815f01ce561cbe792a71439063e11c95a2831b12a46b140f787020a8a056c429064e03da007c00f0159062e00781da82ff003c1a7417d801e40120bbc00f0df9059600794ea82a7003c410412fa2c21b5416e40ff8d264caa05ec1d703b24d3202ec05d14e259b453a4099a4624cd202ec05d047229d402e8099025e02f40a98a75111e019c07f415380de552c62c412f847203060f58a6c8133026453a405d94ea017404c40b38b2a45949bc931e813302cc05e946b174d017653a805d017a27c40608099111e2e8431c8ded0bc6318204cc59522ca18e49bc815104e60262060c88f018230045d082e71bda178c63080eba3aa0924338916929b903062ca8da707e24de42b182732d8202660608b7d17461a9c04c40c1a90a37b43c085e31e6e300a02eca75017a02cc02e808114ea017411791650c1216540b584230375017653a80c118ca29d407585e300ba318207fcc610bc603ae8a38ba0818307ac5d38315251e2a2c02ec6bb0c724754b6086f100ba0eb442840bd803202cc5a980c1003217942f180bd169a2d3c9fb86bb0ac90306059801916a61a9c00c80b320b22d4a05ec0190bc618e45a740b3aa4e1adca2880b3009629b450e8315028a4a3c53740b38032012435b90b50a16006402b94510d961664059812901764594abf841b085626b4a6194ce817756344ed40b3a48a2972050d003067a444a04ec09d1d82194477b409d8c96193475d4087809256040b240859dfe16ec773408380de01cc2b5900c81031a6c03fc6091fcd015e4c581348043006402480212692289a010c0190cb2012200ec01902c5004e19e801d00ae004c0a580211e8a3e82009c33d084e052a007c0a110be004c041800f013a1aa47a386c30bc6234c03f8081010a22dcb6193f7012e587a042c085010201fc11c891c810b004c059809d0142217c35486c30102) (ReplayFast.packedGroup 6 0x3322044c69d0d3e052c86b81a519664dec66040818d3a1a7c65c8067199901fe34c861300ef002c002827080b701dc34e868f00b6142cb58801b26ca2a4202dc05b08a501de00480771951016e654800900b601de3288caa80b7002402d8077193601fc0028c9d056e32a407c869b0d3a0bac3c587930e3e1fb4040822b011211d423c89a72c26329a044c6d700161b5403b8ca9001203e464d805b00fe001464e82b705d61e2c38f87930fda020415895fd213e126c65685f9194d020634c869f141e1a6c34e90b116022c3c23a809b23fe131a03fc69b051a0a3c19b8c9e80ef32ac03b8ca92d4e329c24d8009000a327415b80f90d361a7432895fd05d611d43c696df205a0fd465285bb2c9101deb53805b0d361b5434f828d05a5019e0d2814a80130024094869d0d32008434f80490016348434d86670d4e5c2c2ed4009801634a465096a90d361a6434e869f19a2019c015800b197a0024389871f0d361a740c490e500ee03b469284751a4e0fdcb6f4067801634a465080051a125aa40058cd10d361a6434e869f00561a64010800b19a200fc00487170ece1c4c7ff87110e961c5402f818900ce337c9c4810b1a4604dc287800b1a56062434e86990042006c69086a70a3e15ac8768cf720ea06741eb857d149633b4696854b0235019e93e8189001633443a58ced2cea043407e81cf2052348c16181c302fe454c0be8d2d1a3a1df4698400980161a6c34e869f2d1e3494a2690c7197a00fc6688d210142500c0a580ab2f850016002867b0daa3cf4b1485fe800b001412f8d3c800b002c002825f1a41001600286510101001612f8005057616d403f82591a6e022469f8835107a173c3e7871b1a6a58fc0048844800b16d403f825704b21a7c00596a90d3602040338089107220f43c6871b05d658fca26828d007e0012044c12b0b6a19e434c869d0daa179c2f4801b00e60364856818923ea15ac94f8cf92f7615043c7887d1521019e00596a90d32019c2f485e701071a7c333406790721e3403382ee8103097c69b407f84be328a038cd131a8d01b634d86990d3a1a7c01080658cce5c2a005c00b011a1b5433d808f0c05002e032800a80cf0f0c30940658d3a1a64010801b0d3e1a6c34786672e165532005c0670d321a6c34e8cf9001606dc0368ca301de0084843801b0e2e01943b3818903e2020c0f983c32f425082036c6990d3e34f434d867b0cf21a74132800100da34d42dd85d91516453402494e514c501b634c869d088a5eec69c400b9a7a002c34d869901260c341ea400b80ce1a6467c800b194603bc01080790e2e409c35380650ece33840c492ff21d9002e005867b0cf20994a9d96fa80cf01b403886790cfa037c0e981cd021e34ec29c806503f6019a038c67b0daa56c434c806d1a7a041434d867901c60b64856809280db1a6406540158d321a7400a40678d361a6462f806f06a5019634d86d70d321a7436a869f02960192005c67b0cf20384005406580560552030d27128764fe202ac6931f7a22043d186ab0b164e6c91085011b7100e600c8691006350fc024401b809a006c02a8031003200e4b3680648073006c018804d00e6015400c80610752019c81080390a2637b45a140678036013403980550be1018600c80130036013402a80312cda01cc0308b43141e2cec5ab846a80c31afc030838e80cb01cc0248a5f175231d45668c730262178c9ba406195a247fc051401b80ca006c030406580aa0194a70930080cb5dac8b2401b845e1654017860911da1a6c00d83f1227618fcad693ef29863d34059401b8d4e013414286bf006218242ca86910b664de420493012c3e006c0228be680ab00bc1a582a70c1218e4993801327ee270410d8565085602b44d6404d80620364033804d0b364de402a404d80aa00c4b3680192b860194026406b811a023c8b5406581b2034c5af803926b90156032806b0032379c1a5860900aa00d46be4055805e00c4032801900d6379c02a83811f3e0d2c34d8595047e01b430480130d7e0914bab94c30d1a048420183db2b4e5c4437686130a3e21cc772406d89ae530c7a6405580e208fc032816d02ea00c4b368691005e01547de885f00fe01b42b0843d2bd501fe06c979100721b12038c06502e2022c01880d92cda1a4400c88cb00e20c2431c8af50d365e440b44071811601940b88175005e01c4bab91650d3642341b7815080e300c406c966d00ca01ac00c8337048e0154192812f2f2200e4980406b870201c470e82ff046e01ac2f9808f030d01ae03882371c3a0bfc045806a80e30e04044809f014a061c035c17102da0242033c6a700e1019697d806180620064203898b168100e635f80392c5e178c63a40558062013606c84aa80731afc28980a3027d00c600980310072013402a804f0d7e184c69e40558026019cbb296a4809b1a9c02693d700aa18242ca869b0032004401793010a1645942bf816b2c7a4de4b11404d806201349eb80558072004c0178019147a1a9c02a8b9515fa311c5a182e7130a1afc01c80eb0145015601c801920b25e6c2f2946b141d013634d8609263500e6018802f2dc20044009862d1afe391c30380390dde121c2ac92790eda0804893866107024dca018c07300620e6201cc60b0c5a05e4032830d00c100c6ae180310072013406b8019018a)))) (q (q (ReplayFast.packedGroup 6 0x29b402e8a6b000a49642858a5d007603fc09a403b8006132c0058af528f6293a016c007147d00ae84a8994800f001c02540278032018a003c05d0056009c4f88007000a033c5378055143900ae01389f1000a29b450e80170f3229c2003ca710f322872002c05d000a00f4010800b0076010c146802d18022e841cd804d0082415c0158c6100322d3400382df129900ae010803b007a010c146800b000a00b40268ba117ae0c6c600839b1c8a09cc015835e809b000c00596110009010e001800500164ddc01d8005001600b4581403b801600140108607266e00ecb99904d169d00ee01d8021007a001430386a3209a0184b998c028077000c010803d000a002c0378607266e4c6c5b78bc7164a4d749a4850b0075010642f879700322f5c8298b4c807f000c57a4005807a008400c8005180a2d445d2805d2dfa4d72002c021000a53d402e40278006013c00540238006013a002c021000a17945d0801928d62d32002c019007a0084348800500462cb2002c027174a009c010800b007e00140269255071e0082002c021004e00fc11c8a750d460104173809524e200145b7404184722bba01fc0191631009e02e8021001608e400c81890736009c4d18b51160a5214a4087bb11060b941e494071b7206fc25681650ece40749ae856f21d9009e1cd80210d5208e400c803f29022b8ca5e80270f72186c078403f804208e400c82e715c6521444194070c9a37b201ec021007e0302002c8ed004229d4348800b22ca08bcae18355007a0e447e58273000a52147ab8aee807f0c04005403d8b2a182489d816707ee459201dc39b0f2a1e5c7a587b9005f36e4ac583c880170064005804328d62872011d43f16f9002e005803c802700bc8a0400b801608e401f400b8046010401f801900764ef47e588531f561f7c00991650c12165420484230836059c139800b1eae4d243288a9923822ce2009c01314ea006401d93bd278d010600c804115c62bbc54a8f5915f5010601f801314ea4954a7a4023807a008c01fc07314d900f601d80208047012c00c803b277a570c01e80030c1e55dc7f38e43004500f6a1f8ba48077496428d851d00ba1b742af80190176052c1ab8a6b0a8e3822015c3a106361eac3d888610f4a222437d920280172aa4577829517190026938864d27f1001e07283c70b721eec3d294dc800700f401d850b0dae1a6434e869f0006052c82a8449000e10f401597bb23ea21ca003c03d0076142c34e800308921a7ca01869910e644fc2bf40038006002400586990d3a1b54330803b06c205ecb4c850b10e615fc754807d007a1a6c22484b501c600ac0498d59000e34ba01ec0030012110ca38800b0daa197c01d86990d3a0d84b41807104ce027469e403b8012002c36a865f0012000c34d867b0cf21a6401d8d551a72099c2ea80928077000c136800900061114a38869b0d32024c69e402b801219ec33c95ec80131a64010800900561a7400d869b0d3e199c543402ba46a002434d869d0d3e019200aca5f27820122004c6990d3a002428f8d390d321a7443940099a7a002c6908d370ad6000c00484451a6a0b1413080008013002c6908d370ca204ac00480030dae1a6436a85871d5234e42bf81010efa453c1f08d33242638cc39792228007000c004c00b16c1001e3278d50800b19341d3400380ee001c005805b2d5200240028015000600fc863871100be1a6c34c869d0d3e00ac328864f1a0e346415b80210092062c00d93cf0b3e2a1a015c69b0d321a7434f8d011aa2193401580210312006c04197bb23263d3c5434003802a01dc003800b00b65aa400480050d321a7434f80031a2a340466c9291022a33944238343068e0084024806d1b3d000e34d86d70d3a1b5434f86510c9e341c3bc8d191ab2052c94880a120aa56fc08a82a1013e339c68f93810006350c8a78d56802b005403b805b0d321a7401d8cd90082147c4398d4c8077002cb54869b0d3a1a7c0a580a10312069414690931989005603b80070012001433d86790dae1a7436a869f0ca200f42ea85d9087a00540208779029641540fd820105a200ea020c69b0d321a7434f8613040600aa01ec009000e193c32880770016016cb5480050dae1a7436a869f1a32356401e8711289a431c663803f00ce1de201ec2b700be00f46ab849f02fe2ac40a98d4319e607249d28ce6807b404436b86d503a644bc25c8d4300761de401f90c70e321e440e982b70d361a6434e869f0c2600ac1e181ff05d21df41468d1f09ee085483f937b19cd00ee005869b0dae1a6434e86d50d3e052c05081a520aa0ac416a82f30c25001e005800504e2001c34f800b00b65aa400480050d361a7401d82b721fe0f0c177878d0e2a431c01f8041210e332c67e94030296028419496de8077002cb548d1521fe33d400586d707860f94b56803b218e1c6438d87910fda0bbc91487710186346c68b84c5229e1bb42b594e880771a6c34e869f007600fc020803d199a344465c814d0296014405096f5134d001e005805b2d520024002869b0d321a7c03b807f07860f5c0a1808b051a001c68782b905de1e3438a944d218e00fc04040078d361a7c15b82ef0f1a1c543b7944d218e001c01f808919aa13dc1a281571991022e00596a905e21e3438a876f289a431c003803f0102022466a834502ba) (ReplayFast.packedGroup 6 0x3be00c80ed809203aea358a1e81d34f8cb57839b01920122073c0a3010103965cb946b0281038e34a8012816b12d403ec43f220a134c2784005800a01f200bc0050169002600b8008817b02f400440e1800a4f6a02cc0590011036e09d800881b3170400440d7800a5e82069c0052afd033e0028382819b001424a40cb800a0c42064c00523f90316aad80088187001457540c1800a093a05dc0052c5902de00296348167001499240b1a8a20022057d559001102b6364800881570014a5f40a9800a4942053d0b50011029686c80088147147400440a19f62002204fc6b90011027635b80088137001451e4099800a0ee204bc005041502560028a3a81270014521408b800a290203dc005149501e60028a4480df001450b40659faa0022031c5190011014e8398008805b5314a158a1a8057002408a851b2c650096a93800880270064024946b143500160048357004a01bc002804b0d2e004c4ee936d143d004e0048025000a002c02592590a16004c51489e7062a4b6a009c009004a025400292590a160064045801320024912009c01300961a5ca3440258026022c03780950016012c34b8a5f14c651a4534401392a6022c532806f000a012c00c808b185a28949e88a7a801724bc004400580123f8c00480250056001447580130406002c01f808b03c6254c92c850b14d21ba452d8a8d0af64dbc40d8053150d00ae0028013040629fa002c009001600ac2a08004805700ac01280090026080c47586ad00961a5c25b8a788057002447586ad004a002c0098203007e07fc1c392590a1600b42a0802a805b0024005801311d60094101803f03fe0e1c92c850b00c600ac77986ab0059018e004800b000b152c01e9503000900ae0f1857724c220641c88f4b27d600ac779802d897e2952015c0650b0600f41b9868b00c50096045895314ca00246d18009001623ac7ea86850026080c01f8953070e00ac03c93fd07b20dcc1b88171005a1d244048fb9004901e6004801300163f543428203007e254c92c844700f6459401287ef100a00b4057800900163f543428013005607e41c383e1066e4ea2016c15f007a41ac7e3854b1905009600492590a16022c9dd935280170024009820303c6012c34b92590a16002c30d802500f200b4a8f8a311f7a220408f8a1e805b0094005861b005a012c34b8123026901e602589530016186c0128697026a28940498e0e804b0024009820303c6254c025869724b2142c5488a7f2a3e264c52d400b8016004c1018387012d002e01284cb00f204d4004895300263f5434088eb1e7a012c04c831702ba080c0ff8697001618148d980650e86026c995861d14f5026e543855b15210266004801304060e1c025869724b2142c51483cd143d01e600488eb0026080c09a804b0d2e29e404d8a22804b002447580130406254c025869724b2000404c802500f2520c05f8a79144604d404dd32b1519009600480131faa1a0c47582030a8200948d980bf0111026600488eb0026080c4a98583010601e677f8ef31e02192cb204013802601e401683872662273203cc38724b5004e1c383e905fa002404c803d0116004c93e8113005a0e1c0c480190786029c2c180831ace39e471280ef00f24104a6a4099870e0f8c1f482cd001224bc82740978012022c025869724b2142c52f83cd14d102563de8008812728941d08a90812323ac004408f93c2278c4f3946913b902362a18a7a8117002428d9258801b16d4324800d236611042228ed71da6063476c408994f2151c54640838a96150c53f407d9fea01f487a918681033de400440298d5a1b942a0854b005101960408cae808b182c0328051008a0324071408181ba3f6203fd45d001d01f68c38ee10b0501de34b898280e70b9c3e0878724ea3cda038c1172c9d01be089800880db0064a35804880cf0044012406580a20192002c5390009019629d800480c714f400240618a7e0012028c469000901160b78004807b05d4002402b819a00aa01dc03b009100e6a298008804305cc002400980120082017d5b500090046268800480130024008801914160024008801ba8d62882004d6c3001208e403040098072012c7a197a727ae006c004804b2ef22e72004c061001228f4304803d009601840048a3d0602006470c8050801348d403085950c121a8c062804b0d2200bcae1916508122e645768b8b012a01140048aa700822db2017c50b009652141cd87bb110600ba030c011073101469a4905301d100ae070802a804b14dc002401183d60044012888f00a219548854029a7620012012c0110212035a008c70700a2217c440806f2e66009400886a71396142c2bf942d0a822a3457586e48023006c008802901b64724258931f25e50146039838100a2035c2f2805f8032283ca358a2480bb4cec002405b85ce0522001c00326c10156001915480a3000c8f8404f80062522026c00322f5010e00195828083000c98d403d80063f9a01dcdeb146100b600185d080570a1c05b400b84322dca003c1630269001602e80050016001c01690df24b2147400292590a16001400b8a6b14e2293c25f841d0e0629bc30d814e800f001401d86d10032001401d851d24b2001c596955914da017436e8b7d062a00f475493d9005602e201ec00718064a3c602403b943a001401692590a36)) (q (ReplayFast.packedGroup 6 0x9600280131915008e012850b0042008a012c50b014d008e2858053002a143463f402180a61af2003c0190092001c00fc0032cda007c00797331519003ea35800e803f028c075401d8032001a008c0110221006e0088a62802f0044534401580223142009d66d0005001e003858b002a004c26590fd0091001e00a80032cda0014024801700221acc18a8a61150e024c46480d7008652c4a0389f7000e132c44088831112092c41f87970f4a1ff43e0858f0b7a4bc407983c90a0e04cc09680f50a9a05da00bc011062a000cb36850b14c22a1c04980d70a1a18ec53b87b72e5100560028a21002a004450d40158b6a005c204840d002a286200bc0370091005600190f3005618441b1400dae66000a004c0030c0e036a002c0090007006400280150022017c00680030032012400b860928d627ac50d82e7275649c44e980410269005e11c8002802b0074024400d80220064add800d0091000e00880192b760124001800d8da648f40374003802e003400a8005003201240018135018206ca001c017002a000c00640178022017c00a80192b7601240b181350702005c7e586d31f56011200bd46b13d5003602f8015000a0064024800d002e007400d801f14320e6ca56802313d9007e008946b143604640578a22803b51ac5144017800a005c5438a7f002229a4a928a5a802f004400c8049000a017c006946b24ae286c50f8f4b00fd0036008809b00f6024c04a840d002e022c25f800c802f004404d8119015e01e200ac019002a01249d58012802b0064024946b13a5001600880a70a160064024801f002e004ca158131000a275c010921f0472004400c80a70072142c0248013003a50ac09889d7002a027402d89ce8043004c053850b081a0f2a002c011014e005c00980190092142ca15813109965abc35a8315000a570c90f80510c16569c44689e0803b0044009806f011603249e84017814e142c00b8129002200640168048802f001400b801d0269007e00880190092001401c8a6514f628949e88129185a015c00bc03900ba00f41c080d90155001600880a70a1600e400c80170092007c532808d14f628949e880051859007e0088019014e012400b850b0072007c04d806f0116150c00280c90239007e0088019014e56ec02480170a1600e40108a5f143e047400a804f007e007c4f940218022006405395bb002e142c0368a1b0a860014a0d89d2800b0064024803f000a04d40949332803f565c09a40138022004a002c011003256ec01c809d007e001406c80bd035e1b642274017814e142c01c8019002e00442128a65011a29ec2928a56802f005c00c803901d9005e0088019014e142c02495bb2d7251ac50c4011814a007c0128017002201d405384f12cfa13cc20c92ed01aa037c06680f700e201d405380a1019a037c342801709e2004401085fb06f100960128067236601d4228402580ea02e200bc683015900460128017002201d4052801f017100460088099018201d473e40118182004200bc075005e00cc27840118052004403180170afe02d40188448802300a404c807500d200bc00b84f1002202cc2c1807d0b5900a602588d501320cac0268075006a29fc0238028806b23540af803b025200d2026c541065629fc35686e5008f22043cb8086807739f401d4045862601ca021c61b2c4a010c30e8a24808751ac00c86dd008d00be017803589e600ce34180a0806300bc2798683016100be20c8017005e10fc89f91c9016500be00f92e680032654000402b84de000200fc26d0001005e04f80170162025a00bc09f0162008c02980750166038400f850b03c600ac01790bf0062005c2cd806b008a00641ff93f080630004029815d013e184402a90f3009a0c146f79149033e098ca9a844102721762017c02b007e0612015c053003e078cb99801900ea0ffc285802b002f006400b800a805703e47eb401f8002016402940178116012434a946b175a4e2c578400d8a1a03c2005c0a300ea297a003c24d057627da000c0810146002c048966d000202240008081000e056c01a801f204e03440ae90292c86028c00580912cda3b7473c80c301ee005a000c081000e056c019800b0122409c06e825b0002037c01a843f003e03448149643014659b40068085005603dc0178543019500ae005966d0102028c003927d29fe590c814902701a2056c00f80350066024406e825b001a037c21f80bf00020214015815d21a201d400c80e9017637c2015c5470a96032c06380608017001c81380df02b6019404f80c501ba191c019825b0d02002c9fe80cf27ce0aa42ff400b800e020400c800b02b6111c8b284f68017001c040927d003200ac051800b071a02da005c23901220204003807500320ffc051800b02b600cc81380df01ba111412d8647017e21640729001270603ba010c37f0151001e018916501ce00c4048808100ea00240058019000e038c024808f0ba604c4009400781ce00c404080750b5e106c06985b100320084021915f0702001a010c00b00320194aea815f00420124041807681a70064bab929101a60582018c0e701fe03f401880fb143d00c600c83ff003200c207fc075010103f600c8049010201d400580fd14d22a1c51484cb0d66229a07ec00b01222a3207dc00f143503e602486f707fe50fa078d20d26a5) (q (ReplayFast.packedGroup 2 0x6001966d003a001400080190092007c0298a8c800b0064024800f0003012c001966d002e495c7a5800528ce186c0004005801a0084002801d002229e4540801b001e009a008c01d003201240118013002a0094008942a804b012401180290049008605180208053004c00a83cb131610345f6803f1869) (ReplayFast.packedGroup 0 0x2000c02980070015000e00e800914f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34357 : (runProg 6 (evenMask 217) (s34357,get4 s34357 0) p34357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h61 h64 h76 h82 h84 h91 h100 h104 h107 h110 h116 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34357 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3726,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z799,(R (R Z4786 u12 12) u76 76),Z799,Z799⟩,⟨(R u65 Z1701 65),Z5626,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7128 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3882,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1053 117),(R (R Z4889 u12 12) u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5850,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),Z7458,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4111,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1221 84),Z5274,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u43 Z2202 43),(R Z6330 u104 104),(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3322,(R Z7767 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z647,Z4468,Z647,Z647⟩,⟨(R u126 Z1536 126),(R Z5437 u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6890,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R (R (R Z4807 u12 12) u76 76) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1749 100),Z5710,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2833,(R (R Z7252 u28 28) u104 104),Z2833,Z2833⟩⟩,⟨⟨Z288,(R (R (R Z3990 u12 12) u76 76) u91 91),Z288,Z288⟩,⟨(R u82 Z1108 82),Z4949,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u7 Z1987 7),Z5986,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3018,(R Z7596 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z428 65),Z4259,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),(R Z5326 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2295,(R Z6494 u28 28),Z2295,Z2295⟩,⟨Z3375,(R Z7798 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z683,Z4624,Z683,Z683⟩,⟨Z1566,(R Z5482 u91 91),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6920,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3821,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z908 82),(R (R Z4831 u12 12) u76 76),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R u100 Z1846 100),Z5771,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u117 Z2866 117),Z7294,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4020 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),Z4990,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2052 u36 36),Z6066,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z3092 u64 64),(R Z7696 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z484,(R Z4320 u91 91),Z484,Z484⟩,⟨Z1337,Z5375,Z1337,Z1337⟩,⟨Z2401,(R Z6581 u104 104),Z2401,Z2401⟩,Z3422⟩,⟨⟨(R u7 Z716 7),Z4700,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1605 u91 91),(R Z5507 u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2634,(R Z6993 u28 28),Z2634,Z2634⟩,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3860,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R Z4862 u12 12) u76 76),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z1899,Z5823,Z1899,Z1899⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7383 u104 104),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4044 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1184,Z5198,Z1184,Z1184⟩,⟨Z2151,(R Z6194 u28 28),Z2151,Z2151⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7742 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z609,Z4379,Z609,Z609⟩,⟨(R (R Z1470 u30 30) u61 61),Z5405,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2449 u107 107),(R Z6808 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3469⟩,⟨⟨Z754,(R (R Z4746 u12 12) u76 76),Z754,Z754⟩,⟨(R Z1654 u128 128),Z5572,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2668,Z7038,Z2668,Z2668⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3737,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z806 u76 76),(R (R Z4792 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1712,Z5631,Z1712,Z1712⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7134 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3886,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1067 117),(R (R Z4895 u12 12) u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1957,Z5855,Z1957,Z1957⟩,⟨(R u121 Z2962 121),(R Z7486 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z387,(R Z4195 u91 91),Z387,Z387⟩,⟨(R u84 Z1225 84),Z5298,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u43 Z2212 43),Z6406,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3333,Z7778,Z3333,Z3333⟩⟩,⟨⟨Z652,Z4547,Z652,Z652⟩,⟨(R u126 Z1544 126),(R Z5442 u91 91),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2507,Z6894,Z2507,Z2507⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3780,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R (R (R Z4812 u12 12) u76 76) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1753 100),Z5737,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2850,(R Z7256 u28 28),Z2850,Z2850⟩⟩,⟨⟨Z292,(R (R Z3995 u12 12) u76 76),Z292,Z292⟩,⟨(R u82 Z1115 82),(R Z4958 u91 91),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u7 Z1995 7),(R Z6010 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),(R Z7630 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z440,Z4283,Z440,Z440⟩,⟨(R Z1282 u91 91),Z5337,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6514 u104 104),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3382,(R Z7840 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z692,Z4648,Z692,Z692⟩,⟨Z1581,(R Z5488 u91 91),Z1581,Z1581⟩,⟨(R (R Z2582 u18 18) u54 54),Z6928,(R (R Z2582 u18 18) u54 54),(R (R Z2582 u18 18) u54 54)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3827,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,(R (R Z4836 u12 12) u76 76),Z917,Z917⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z5777,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨Z2878,(R Z7322 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4025 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),Z5031,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,Z6102,Z2083,Z2083⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7724 u104 104),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4340 u91 91),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1362 u28 28),Z5380,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u43 Z2408 43),Z6650,(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z3428⟩,⟨⟨(R u7 Z723 7),Z4727,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5514,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2655,(R Z6997 u28 28),Z2655,Z2655⟩,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3864,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R Z4867 u12 12) u76 76),(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨(R u117 Z1905 117),Z5829,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2937 57),(R Z7395 u116 116),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4059,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1203 u20 20),(R Z5208 u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2162 u46 46),Z6245,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3255,(R (R Z7752 u28 28) u116 116),Z3255,Z3255⟩⟩,⟨⟨Z625,Z4400,Z625,Z625⟩,⟨Z1484,Z5415,Z1484,Z1484⟩,⟨(R Z2453 u107 107),Z6852,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3475⟩,⟨⟨Z768,(R (R Z4768 u12 12) u76 76),Z768,Z768⟩,⟨(R Z1658 u128 128),Z5578,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R Z2691 u20 20) u36 36),Z7056,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3750,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z810 u76 76),(R (R Z4797 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1734 u36 36),Z5641,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u126 Z2812 126),Z7175,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z247,(R (R Z3975 u12 12) u76 76),Z247,Z247⟩,⟨(R (R Z1097 u18 18) u30 30),(R (R Z4902 u12 12) u76 76),(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5862,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7588 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z401 1),Z4215,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1232,Z5311,Z1232,Z1232⟩,⟨(R u43 Z2248 43),Z6418,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3351,(R Z7787 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z663,Z4563,Z663,Z663⟩,⟨Z1553,(R Z5461 u91 91),Z1553,Z1553⟩,⟨(R u57 Z2522 57),Z6898,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z897 82),(R (R Z4819 u12 12) u76 76),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1763,Z5744,Z1763,Z1763⟩,⟨(R u117 Z2855 117),(R Z7263 u116 116),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z296,(R (R Z4000 u12 12) u76 76),Z296,Z296⟩,⟨Z1126,Z4966,Z1126,Z1126⟩,⟨(R u71 Z2018 71),Z6030,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7656,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z459,Z4291,Z459,Z459⟩,⟨(R (R (R Z1314 u18 18) u28 28) u30 30),Z5346,(R (R (R Z1314 u18 18) u28 28) u30 30),(R (R (R Z1314 u18 18) u28 28) u30 30)⟩,⟨Z2334,Z6530,Z2334,Z2334⟩,⟨Z3388,(R Z7847 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R Z702 u110 110),Z4667,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1589,(R Z5494 u91 91),Z1589,Z1589⟩,⟨(R u82 Z2605 82),(R Z6944 u116 116),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3832,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),(R (R Z4852 u12 12) u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5782,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨Z2897,(R Z7343 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4030 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),Z5042,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),Z6126,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7731,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4348 u91 91),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u84 Z1431 84),Z5394,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2429,(R (R Z6682 u104 104) u116 116),Z2429,Z2429⟩,Z3446⟩,⟨⟨(R u71 Z739 71),(R (R Z4735 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1634,Z5519,Z1634,Z1634⟩,⟨Z2659,Z7006,Z2659,Z2659⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3874,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z4880 u12 12) u76 76),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u117 Z1914 117),Z5837,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2945 57),(R Z7444 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4071,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1208 u20 20),(R Z5215 u91 91),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2183 u110 110),(R Z6273 u104 104),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7759 u28 28) u104 104),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z631,Z4415,Z631,Z631⟩,⟨(R Z1495 u125 125),(R Z5424 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2463,(R Z6875 u104 104),Z2463,Z2463⟩,Z3505⟩,⟨⟨(R Z779 u12 12),(R (R Z4776 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1669 1),Z5585,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u117 Z2751 117),(R Z7072 u28 28),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 (R u65 Z840 65) 82),(R (R (R Z4802 u12 12) u76 76) u91 91),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u100 Z1740 100),Z5646,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u126 Z2818 126),(R Z7192 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z270,(R (R Z3985 u12 12) u76 76),Z270,Z270⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),Z4944,(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨Z1977,Z5872,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7592 u28 28) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4247,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1244 57),(R Z5319 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2280,(R Z6442 u116 116),Z2280,Z2280⟩,⟨Z3357,(R Z7792 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4584,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1559,(R Z5470 u91 91),Z1559,Z1559⟩,⟨(R u121 Z2542 121),Z6909,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3795,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 (R u82 Z903 82) 84),(R (R Z4825 u12 12) u76 76),(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨(R u100 Z1792 100),Z5752,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u117 Z2862 117),(R Z7278 u104 104),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4011 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),Z4983,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),Z6050,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3046 121),(R Z7688 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z472,Z4307,Z472,Z472⟩,⟨(R u82 Z1322 82),Z5365,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6554 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3415⟩,⟨⟨(R u7 Z707 7),Z4683,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1601 u91 91),(R Z5500 u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2620,(R Z6977 u104 104),Z2620,Z2620⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3840,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z950 84),(R (R Z4857 u12 12) u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1876,Z5817,Z1876,Z1876⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7353 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4039 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),Z5049,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),(R Z6150 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3208 126),(R (R Z7736 u28 28) u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4366 u91 91),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1443 u76 76) u91 91),Z5398,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2437,(R Z6710 u116 116),Z2437,Z2437⟩,Z3454⟩,⟨⟨(R u71 Z746 71),(R (R Z4741 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1640,Z5561,Z1640,Z1640⟩,⟨(R Z2663 u116 116),(R Z7028 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3663⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3878,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R Z1046 u53 53),(R (R Z4884 u12 12) u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1928,Z5842,Z1928,Z1928⟩,⟨(R u121 Z2949 121),(R Z7450 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4091,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1215 84),Z5246,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2188 u110 110),(R Z6310 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3317,(R Z7763 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z638,Z4431,Z638,Z638⟩,⟨(R Z1499 u125 125),(R Z5429 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6885,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3521⟩,⟨⟨Z787,(R (R Z4782 u12 12) u76 76),Z787,Z787⟩,⟨(R u65 Z1694 65),Z5612,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2761 117),(R Z7108 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3727,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z800,(R (R Z4788 u12 12) u76 76),Z800,Z800⟩,⟨(R u65 Z1703 65),Z5627,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7130 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3883,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1056 117),(R (R Z4891 u12 12) u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5851,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),(R Z7459 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4115,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1222,Z5286,Z1222,Z1222⟩,⟨(R u43 Z2204 43),Z6337,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3323,(R (R Z7768 u28 28) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z649,Z4516,Z649,Z649⟩,⟨(R u126 Z1539 126),(R Z5438 u91 91),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z6891 u28 28),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3775,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R (R (R Z4808 u12 12) u76 76) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1750 100),Z5711,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2834,(R Z7253 u28 28),Z2834,Z2834⟩⟩,⟨⟨Z289,(R (R (R Z3991 u12 12) u76 76) u91 91),Z289,Z289⟩,⟨Z1110,(R Z4952 u91 91),Z1110,Z1110⟩,⟨(R u7 Z1990 7),(R Z5990 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3019 57),Z7601,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4263,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),Z5327,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2310,Z6498,Z2310,Z2310⟩,⟨Z3376,(R Z7818 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z686,Z4637,Z686,Z686⟩,⟨Z1569,(R Z5483 u91 91),Z1569,Z1569⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6922 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z909 82),(R (R Z4832 u12 12) u76 76),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u100 Z1848 100),Z5773,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2868,Z7295,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4022 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),Z5015,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2053 u36 36),(R Z6081 u104 104),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7701,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z485,(R Z4328 u91 91),Z485,Z485⟩,⟨Z1355,Z5376,Z1355,Z1355⟩,⟨(R u43 Z2402 43),(R Z6594 u116 116),(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3424⟩,⟨⟨(R u7 Z719 7),Z4704,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1606,(R Z5508 u91 91),Z1606,Z1606⟩,⟨Z2635,(R Z6994 u28 28),Z2635,Z2635⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1001 84),(R (R Z4863 u12 12) u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u117 Z1900 117),Z5825,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7387,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4046 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1191,Z5200,Z1191,Z1191⟩,⟨(R Z2157 u46 46),(R Z6213 u104 104),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7743 u28 28) u104 104),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z620,Z4380,Z620,Z620⟩,⟨(R (R Z1471 u30 30) u61 61),Z5409,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2450 u107 107),(R Z6839 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3470⟩,⟨⟨Z758,(R (R Z4748 u12 12) u76 76),Z758,Z758⟩,⟨(R Z1655 u128 128),Z5574,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2671,(R Z7043 u28 28),Z2671,Z2671⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3738,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z807 u76 76),(R (R Z4793 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1720,Z5637,Z1720,Z1720⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z7135 u28 28) u116 116),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z3895 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,(R (R Z4896 u12 12) u76 76),Z1070,Z1070⟩,⟨Z1960,Z5856,Z1960,Z1960⟩,⟨(R u121 Z2963 121),Z7487,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4199,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1226 84),Z5301,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2242,(R Z6409 u28 28),Z2242,Z2242⟩,⟨Z3335,Z7779,Z3335,Z3335⟩⟩,⟨⟨Z653,Z4548,Z653,Z653⟩,⟨(R u126 Z1545 126),(R Z5454 u91 91),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2509 57),Z6895,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3782,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 (R u82 Z891 82) 84),(R (R Z4813 u12 12) u76 76),(R u84 (R u82 Z891 82) 84),(R u84 (R u82 Z891 82) 84)⟩,⟨(R u100 Z1754 100),Z5738,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u117 Z2852 117),Z7258,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z293,(R (R Z3996 u12 12) u76 76),Z293,Z293⟩,⟨Z1116,(R Z4961 u91 91),Z1116,Z1116⟩,⟨(R u7 Z1996 7),(R Z6022 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3029 57),Z7631,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z447,Z4285,Z447,Z447⟩,⟨Z1288,Z5339,Z1288,Z1288⟩,⟨(R (R Z2320 u46 46) u61 61),Z6518,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3384,(R (R Z7844 u104 104) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z695,Z4651,Z695,Z695⟩,⟨Z1582,(R Z5489 u91 91),Z1582,Z1582⟩,⟨(R (R Z2585 u18 18) u54 54),Z6934,(R (R Z2585 u18 18) u54 54),(R (R Z2585 u18 18) u54 54)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3828,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z932,(R (R Z4837 u12 12) u76 76),Z932,Z932⟩,⟨(R (R u100 Z1866 100) u104 104),Z5778,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2884,Z7328,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4026 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),Z5033,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6110,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7728 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4343 u91 91),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1363 u28 28),Z5390,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u43 Z2413 43),(R Z6653 u104 104),(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3441⟩,⟨⟨(R u7 Z725 7),Z4728,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5515,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2656,(R Z6998 u28 28),Z2656,Z2656⟩,Z3637⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R Z4876 u12 12) u76 76),(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1908,Z5830,Z1908,Z1908⟩,⟨(R u57 Z2939 57),(R Z7413 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4060,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1205 u20 20),(R Z5209 u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2166,Z6246,Z2166,Z2166⟩,⟨Z3256,(R Z7753 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z626,Z4409,Z626,Z626⟩,⟨Z1485,Z5416,Z1485,Z1485⟩,⟨Z2454,Z6853,Z2454,Z2454⟩,Z3498⟩,⟨⟨Z772,(R (R (R Z4769 u12 12) u76 76) u91 91),Z772,Z772⟩,⟨Z1659,Z5579,Z1659,Z1659⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z7058 u28 28),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3753,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,(R (R Z4798 u12 12) u76 76),Z811,Z811⟩,⟨(R Z1735 u36 36),Z5642,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u126 Z2813 126),(R Z7178 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z267,(R (R Z3976 u12 12) u76 76),Z267,Z267⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R Z4903 u12 12) u76 76),(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5866,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7589 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z402 1),Z4227,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1235,Z5312,Z1235,Z1235⟩,⟨Z2254,Z6422,Z2254,Z2254⟩,⟨Z3352,(R Z7788 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4564,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1554,(R Z5462 u91 91),Z1554,Z1554⟩,⟨(R u121 Z2535 121),(R Z6899 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z899 82),(R (R Z4820 u12 12) u76 76),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1765,Z5745,Z1765,Z1765⟩,⟨Z2856,Z7266,Z2856,Z2856⟩⟩,⟨⟨Z297,(R (R Z4007 u12 12) u76 76),Z297,Z297⟩,⟨Z1129,Z4971,Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z6034,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),(R Z7658 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z460,Z4293,Z460,Z460⟩,⟨(R u82 Z1316 82),Z5347,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2336,(R Z6534 u28 28),Z2336,Z2336⟩,⟨Z3390,(R Z7851 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R Z703 u110 110),Z4668,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1594,(R Z5496 u91 91),Z1594,Z1594⟩,⟨(R Z2607 u116 116),(R Z6961 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3611⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3833,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z942 u20 20),(R (R Z4853 u12 12) u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z5786,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7347,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4031 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),Z5044,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),(R Z6130 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7733 u28 28),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u43 Z512 43),(R Z4352 u91 91),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1433,Z5395,Z1433,Z1433⟩,⟨Z2430,(R Z6685 u104 104),Z2430,Z2430⟩,Z3449⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4736 u12 12) u76 76) u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1635,Z5544,Z1635,Z1635⟩,⟨(R Z2660 u116 116),(R Z7007 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3875,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1023,(R (R Z4881 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1919,Z5838,Z1919,Z1919⟩,⟨(R u57 Z2946 57),(R Z7446 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4079,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1210,(R Z5221 u91 91),Z1210,Z1210⟩,⟨(R Z2185 u110 110),(R Z6286 u116 116),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7760 u28 28) u104 104),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z632,Z4419,Z632,Z632⟩,⟨(R Z1496 u125 125),(R Z5425 u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2472,(R Z6879 u116 116),Z2472,Z2472⟩,Z3506⟩,⟨⟨(R Z780 u12 12),(R (R Z4777 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1672 1),Z5586,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2752 117),Z7073,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 (R u65 Z843 65) 82),(R (R (R Z4803 u12 12) u76 76) u91 91),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u100 Z1741 100),Z5650,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2825,(R Z7217 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z271,(R (R Z3986 u12 12) u76 76),Z271,Z271⟩,⟨(R u82 Z1103 82),Z4945,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u7 Z1981 7),Z5954,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7593 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4248,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R Z5320 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2282 100),Z6446,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3359,(R Z7794 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z679,Z4587,Z679,Z679⟩,⟨Z1560,(R Z5471 u91 91),Z1560,Z1560⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6911,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3568⟩⟩,⟨⟨⟨Z35,Z3799,Z35,Z35⟩,⟨(R u84 (R u82 Z904 82) 84),(R (R Z4827 u12 12) u76 76),(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨(R u100 Z1794 100),Z5766,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u117 Z2863 117),(R Z7284 u104 104),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4012 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),Z4986,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2024 u104 104),Z6054,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z3055 121),(R (R Z7692 u28 28) u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z473,Z4311,Z473,Z473⟩,⟨Z1326,Z5367,Z1326,Z1326⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6558 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3417⟩,⟨⟨(R u7 Z710 7),Z4687,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1602 u91 91),(R Z5501 u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2623,Z6981,Z2623,Z2623⟩,Z3616⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3854,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z969 u91 91),(R (R Z4858 u12 12) u76 76),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1893,Z5818,Z1893,Z1893⟩,⟨Z2908,Z7367,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4040 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),Z5050,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2131 u107 107),(R Z6162 u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R Z7737 u28 28),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4368 u91 91),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1447,Z5400,Z1447,Z1447⟩,⟨Z2441,Z6713,Z2441,Z2441⟩,Z3455⟩,⟨⟨(R u71 Z748 71),(R (R Z4743 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1644,Z5566,Z1644,Z1644⟩,⟨(R Z2664 u116 116),(R Z7032 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3665⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3879,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z1047 u53 53),(R (R Z4886 u12 12) u76 76),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1931,Z5844,Z1931,Z1931⟩,⟨(R u121 Z2951 121),(R (R Z7451 u28 28) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4095,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1217,Z5269,Z1217,Z1217⟩,⟨(R u43 Z2194 43),Z6313,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3318,(R (R Z7764 u28 28) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z641,Z4443,Z641,Z641⟩,⟨(R u126 Z1530 126),(R Z5433 u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6886,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3524⟩,⟨⟨Z788,(R (R Z4783 u12 12) u76 76),Z788,Z788⟩,⟨(R u65 Z1695 65),Z5614,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u117 Z2764 117),Z7115,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z804,(R (R Z4789 u12 12) u76 76),Z804,Z804⟩,⟨(R u65 Z1704 65),Z5629,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7131 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3884,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1058 117),(R (R Z4892 u12 12) u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5852,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2957 121),(R Z7466 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4116,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1223,Z5289,Z1223,Z1223⟩,⟨(R u43 Z2207 43),(R Z6341 u116 116),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3326,Z7773,Z3326,Z3326⟩⟩,⟨⟨Z650,Z4528,Z650,Z650⟩,⟨(R u126 Z1541 126),(R Z5440 u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6892,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3776,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z853 65),(R (R (R Z4810 u12 12) u76 76) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1751 100),Z5715,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2848 u53 53),(R Z7254 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z290,(R (R (R Z3992 u12 12) u76 76) u91 91),Z290,Z290⟩,⟨(R u82 Z1113 82),(R Z4953 u91 91),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u7 Z1992 7),Z6002,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),(R Z7603 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4271,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),Z5332,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6502,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3378,(R Z7830 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z689,Z4643,Z689,Z689⟩,⟨Z1574,(R Z5485 u91 91),Z1574,Z1574⟩,⟨Z2560,Z6923,Z2560,Z2560⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z910 82),(R (R Z4833 u12 12) u76 76),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u100 Z1853 100),Z5774,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2869,(R Z7297 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4023 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),Z5016,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2055 u36 36),(R Z6082 u104 104),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7703 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z486,(R Z4332 u91 91),Z486,Z486⟩,⟨Z1358,Z5377,Z1358,Z1358⟩,⟨Z2404,(R Z6633 u104 104),Z2404,Z2404⟩,Z3425⟩,⟨⟨(R u7 Z720 7),Z4723,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1614,Z5511,Z1614,Z1614⟩,⟨Z2651,(R Z6995 u28 28),Z2651,Z2651⟩,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3862,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1002 84),(R (R Z4865 u12 12) u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1902,Z5826,Z1902,Z1902⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z7389 u104 104),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z334,(R (R Z4047 u12 12) u76 76),Z334,Z334⟩,⟨Z1196,Z5202,Z1196,Z1196⟩,⟨(R Z2159 u46 46),(R Z6214 u104 104),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7750 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z621,Z4383,Z621,Z621⟩,⟨(R (R Z1472 u30 30) u61 61),Z5410,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2451,(R Z6841 u28 28),Z2451,Z2451⟩,Z3471⟩,⟨⟨Z761,(R (R Z4749 u12 12) u76 76),Z761,Z761⟩,⟨(R Z1656 u128 128),Z5575,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2677,(R Z7048 u104 104),Z2677,Z2677⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z808,(R (R Z4794 u12 12) u76 76),Z808,Z808⟩,⟨Z1729,Z5638,Z1729,Z1729⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7141,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3914 u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R (R Z4897 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1969,Z5860,Z1969,Z1969⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7568 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4203,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1227 84),Z5305,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u43 Z2243 43),(R Z6410 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3337,(R Z7780 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z654,Z4559,Z654,Z654⟩,⟨(R u126 Z1546 126),(R Z5456 u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2516 57),(R Z6896 u104 104),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3783,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 (R u82 Z892 82) 84),(R (R Z4815 u12 12) u76 76),(R u84 (R u82 Z892 82) 84),(R u84 (R u82 Z892 82) 84)⟩,⟨Z1755,Z5740,Z1755,Z1755⟩,⟨(R u117 Z2853 117),Z7261,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z294,(R (R Z3998 u12 12) u76 76),Z294,Z294⟩,⟨(R u82 Z1119 82),(R Z4963 u91 91),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u7 Z1997 7),Z6026,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R (R Z7647 u28 28) u104 104),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z450,Z4287,Z450,Z450⟩,⟨(R (R (R Z1310 u18 18) u28 28) u30 30),Z5344,(R (R (R Z1310 u18 18) u28 28) u30 30),(R (R (R Z1310 u18 18) u28 28) u30 30)⟩,⟨(R Z2321 u61 61),Z6522,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3385,(R Z7845 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R Z700 u110 110),Z4652,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1583,(R Z5491 u91 91),Z1583,Z1583⟩,⟨(R (R Z2586 u18 18) u54 54),(R Z6936 u28 28),(R (R Z2586 u18 18) u54 54),(R (R Z2586 u18 18) u54 54)⟩,Z3594⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3829,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z935,(R (R Z4849 u12 12) u76 76),Z935,Z935⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5780,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨Z2885,Z7337,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4027 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),Z5036,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),Z6118,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3120 u128 128),Z7729,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4344 u91 91),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1364 u28 28),Z5391,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u43 Z2418 43),(R Z6674 u104 104),(R u43 Z2418 43),(R u43 Z2418 43)⟩,Z3443⟩,⟨⟨(R u71 Z733 71),Z4732,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5516,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2657,Z7001,Z2657,Z2657⟩,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R (R Z4877 u12 12) u76 76),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨(R u117 Z1909 117),Z5831,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2940 57),(R Z7418 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4064 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1206,(R Z5212 u91 91),Z1206,Z1206⟩,⟨Z2171,Z6250,Z2171,Z2171⟩,⟨Z3257,(R (R Z7754 u28 28) u104 104),Z3257,Z3257⟩⟩,⟨⟨Z628,Z4411,Z628,Z628⟩,⟨Z1487,(R Z5421 u91 91),Z1487,Z1487⟩,⟨Z2459,(R Z6861 u116 116),Z2459,Z2459⟩,Z3500⟩,⟨⟨Z773,(R (R Z4773 u12 12) u76 76),Z773,Z773⟩,⟨(R u1 Z1663 1),Z5580,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2748 117),Z7059,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R (R (R Z4799 u12 12) u76 76) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1738 u36 36),Z5644,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u126 Z2815 126),(R Z7183 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z268,(R (R Z3983 u12 12) u76 76),Z268,Z268⟩,⟨(R (R Z1100 u30 30) u54 54),Z4929,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1975 u110 110),Z5867,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7590 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4231,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),(R Z5313 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z6430 u104 104),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3353,(R (R Z7789 u104 104) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4567,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1555,(R Z5467 u91 91),Z1555,Z1555⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6900,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3793,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 (R u82 Z901 82) 84),(R (R Z4823 u12 12) u76 76),(R u84 (R u82 Z901 82) 84),(R u84 (R u82 Z901 82) 84)⟩,⟨(R u43 Z1779 43),Z5746,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2859,(R Z7267 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z298,(R (R Z4008 u12 12) u76 76),Z298,Z298⟩,⟨(R u7 Z1132 7),Z4976,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),Z6038,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z7673 u104 104),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4301,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1317,Z5349,Z1317,Z1317⟩,⟨Z2339,(R Z6542 u28 28),Z2339,Z2339⟩,⟨Z3412,(R Z7852 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R Z704 u110 110),Z4671,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1595,(R Z5497 u91 91),Z1595,Z1595⟩,⟨Z2613,Z6971,Z2613,Z2613⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,(R (R Z4854 u12 12) u76 76),Z943,Z943⟩,⟨Z1871,Z5787,Z1871,Z1871⟩,⟨(R (R Z2900 u54 54) u64 64),Z7349,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4032 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),Z5045,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z6134,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3204 126),(R Z7734 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4359 u91 91),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u84 Z1435 84),Z5396,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2431,(R Z6694 u116 116),Z2431,Z2431⟩,Z3451⟩,⟨⟨(R u71 Z742 71),(R (R Z4738 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1637,Z5550,Z1637,Z1637⟩,⟨(R Z2661 u116 116),(R Z7014 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3876,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1028,(R (R Z4882 u12 12) u76 76),Z1028,Z1028⟩,⟨Z1924,Z5840,Z1924,Z1924⟩,⟨(R u57 Z2947 57),(R (R Z7448 u28 28) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4083,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1212,Z5222,Z1212,Z1212⟩,⟨Z2186,Z6298,Z2186,Z2186⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R (R Z7761 u28 28) u104 104) u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z635,Z4425,Z635,Z635⟩,⟨(R Z1497 u125 125),(R Z5426 u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6881 u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3517⟩,⟨⟨Z782,(R (R Z4778 u12 12) u76 76),Z782,Z782⟩,⟨(R u65 Z1689 65),Z5603,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2755 117),Z7075,(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 (R u65 Z845 65) 82),(R (R (R Z4805 u12 12) u76 76) u91 91),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1743,Z5651,Z1743,Z1743⟩,⟨Z2830,(R Z7225 u116 116),Z2830,Z2830⟩⟩,⟨⟨Z286,(R (R Z3987 u12 12) u76 76),Z286,Z286⟩,⟨Z1105,Z4946,Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z5978,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7594 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4251,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1250 57),(R Z5322 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u100 Z2285 100),Z6450,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3372,Z7795,Z3372,Z3372⟩⟩,⟨⟨Z680,Z4588,Z680,Z680⟩,⟨Z1563,(R Z5472 u91 91),Z1563,Z1563⟩,⟨(R u121 Z2547 121),(R Z6912 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3800,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 (R u82 Z905 82) 84),(R (R Z4828 u12 12) u76 76),(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨(R u100 Z1797 100),Z5768,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u117 Z2864 117),(R Z7288 u116 116),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4018 u12 12) u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1141 7),Z4988,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2038,Z6058,Z2038,Z2038⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z7693 u28 28),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z476,(R Z4315 u91 91),Z476,Z476⟩,⟨(R u82 Z1328 82),Z5368,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6562 u28 28) u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3418⟩,⟨⟨(R u7 Z713 7),Z4688,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1603,(R Z5502 u91 91),Z1603,Z1603⟩,⟨Z2629,(R Z6990 u116 116),Z2629,Z2629⟩,Z3617⟩⟩,⟨⟨⟨Z88,Z3858,Z88,Z88⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R Z4860 u12 12) u76 76),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨(R Z1894 u53 53),Z5820,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z7375 u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4042 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1177,Z5054,Z1177,Z1177⟩,⟨Z2136,Z6166,Z2136,Z2136⟩,⟨Z3211,(R Z7738 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4371,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1461,Z5402,Z1461,Z1461⟩,⟨Z2443,(R Z6738 u28 28),Z2443,Z2443⟩,Z3456⟩,⟨⟨(R u71 Z749 71),(R (R Z4744 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1646,Z5567,Z1646,Z1646⟩,⟨Z2665,(R Z7034 u116 116),Z2665,Z2665⟩,Z3670⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3880,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z1049 u53 53),(R (R Z4887 u12 12) u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1937,Z5845,Z1937,Z1937⟩,⟨(R u121 Z2952 121),(R Z7456 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4099,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1219 84),Z5271,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u43 Z2196 43),Z6318,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3319,(R Z7765 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z644,Z4447,Z644,Z644⟩,⟨(R u126 Z1533 126),(R Z5435 u91 91),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2487,Z6888,Z2487,Z2487⟩,Z3527⟩,⟨⟨Z794,(R (R (R Z4784 u12 12) u76 76) u91 91),Z794,Z794⟩,⟨(R u65 Z1698 65),Z5615,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7118 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z805 u76 76),(R (R Z4791 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1706,Z5630,Z1706,Z1706⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7133 u28 28),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3885,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1064 117),(R (R Z4893 u12 12) u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1956,Z5854,Z1956,Z1956⟩,⟨(R u121 Z2961 121),(R Z7484 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z386 u104 104),Z4191,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1224,Z5290,Z1224,Z1224⟩,⟨(R u43 Z2210 43),(R Z6342 u116 116),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3331,(R Z7774 u116 116),Z3331,Z3331⟩⟩,⟨⟨Z651,Z4531,Z651,Z651⟩,⟨(R u126 Z1542 126),(R Z5441 u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6893,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3778,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R (R (R Z4811 u12 12) u76 76) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1752 100),Z5736,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2849 u53 53),(R (R Z7255 u28 28) u116 116),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z291,(R (R Z3994 u12 12) u76 76),Z291,Z291⟩,⟨(R u82 Z1114 82),(R Z4956 u91 91),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u7 Z1993 7),Z6006,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z7628 u116 116),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z436,Z4275,Z436,Z436⟩,⟨(R u121 Z1280 121),Z5335,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6510,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3380,Z7831,Z3380,Z3380⟩⟩,⟨⟨Z690,Z4644,Z690,Z690⟩,⟨Z1578,(R Z5486 u91 91),Z1578,Z1578⟩,⟨(R Z2581 u54 54),Z6926,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z915 82),(R (R Z4835 u12 12) u76 76),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨(R u100 Z1859 100),Z5776,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2876,Z7298,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4024 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),Z5018,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2056 u36 36),(R Z6094 u116 116),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7723 u104 104),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4339 u91 91),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1361,Z5379,Z1361,Z1361⟩,⟨(R u43 Z2407 43),(R Z6646 u116 116),(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3427⟩,⟨⟨(R u7 Z722 7),Z4724,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5513,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2652,(R (R Z6996 u28 28) u104 104),Z2652,Z2652⟩,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3863,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1004 84),(R (R Z4866 u12 12) u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u117 Z1903 117),Z5827,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2936 57),(R Z7393 u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4048 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1197,Z5203,Z1197,Z1197⟩,⟨(R Z2161 u46 46),(R Z6226 u116 116),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3254,(R Z7751 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z623,Z4399,Z623,Z623⟩,⟨Z1475,Z5411,Z1475,Z1475⟩,⟨(R Z2452 u107 107),(R Z6845 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3472⟩,⟨⟨Z762,(R (R Z4750 u12 12) u76 76),Z762,Z762⟩,⟨(R Z1657 u128 128),Z5576,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2689 u20 20) u36 36),Z7055,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3741,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z809 u76 76),(R (R Z4796 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1732,Z5640,Z1732,Z1732⟩,⟨(R u126 Z2809 126),Z7173,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3974 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R (R Z4901 u12 12) u76 76),Z1079,Z1079⟩,⟨(R (R Z1971 u104 104) u110 110),Z5861,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z2965,(R Z7578 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z398 1),Z4211,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1228,Z5310,Z1228,Z1228⟩,⟨(R u43 Z2245 43),Z6414,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3341,Z7783,Z3341,Z3341⟩⟩,⟨⟨Z657,Z4560,Z657,Z657⟩,⟨Z1547,(R Z5459 u91 91),Z1547,Z1547⟩,⟨(R u57 Z2521 57),Z6897,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 (R u82 Z894 82) 84),(R (R Z4816 u12 12) u76 76),(R u84 (R u82 Z894 82) 84),(R u84 (R u82 Z894 82) 84)⟩,⟨Z1756,Z5741,Z1756,Z1756⟩,⟨(R u117 Z2854 117),Z7262,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z295,(R (R Z3999 u12 12) u76 76),Z295,Z295⟩,⟨(R u82 Z1121 82),(R Z4965 u91 91),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u71 Z2016 71),Z6029,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3031 57),(R Z7648 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z458,Z4288,Z458,Z458⟩,⟨(R (R Z1311 u28 28) u30 30),Z5345,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2332,(R Z6526 u116 116),Z2332,Z2332⟩,⟨Z3386,(R (R Z7846 u104 104) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z701 u110 110),Z4653,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1588,(R Z5493 u91 91),Z1588,Z1588⟩,⟨(R u82 Z2596 82),Z6937,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z938 u20 20),(R (R Z4851 u12 12) u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5781,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2888,Z7339,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4028 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),Z5037,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6122,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R Z3121 u116 116),(R Z7730 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z491,(R Z4347 u91 91),Z491,Z491⟩,⟨(R Z1366 u28 28),Z5392,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2425,(R Z6677 u104 104),Z2425,Z2425⟩,Z3445⟩,⟨⟨(R u71 Z736 71),(R (R Z4734 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1633,Z5518,Z1633,Z1633⟩,⟨Z2658,Z7005,Z2658,Z2658⟩,Z3642⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,⟨(R u84 Z1013 84),(R (R Z4878 u12 12) u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u117 Z1911 117),Z5836,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2941 57),(R Z7442 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4067,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1207 u20 20),(R Z5214 u91 91),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2177,Z6270,Z2177,Z2177⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7757 u28 28) u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z629,Z4412,Z629,Z629⟩,⟨Z1490,(R Z5423 u91 91),Z1490,Z1490⟩,⟨Z2461,(R Z6864 u104 104),Z2461,Z2461⟩,Z3501⟩,⟨⟨Z774,(R (R Z4774 u12 12) u76 76),Z774,Z774⟩,⟨(R u1 Z1666 1),Z5584,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2749 117),Z7070,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z827 1),(R (R (R Z4800 u12 12) u76 76) u91 91),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1739 100),Z5645,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u126 Z2816 126),Z7189,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z269,(R (R Z3984 u12 12) u76 76),Z269,Z269⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),(R Z4937 u91 91),(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5868,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7591 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4243,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R Z5314 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2279 100),Z6438,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3355,Z7791,Z3355,Z3355⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4583,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1557,(R Z5468 u91 91),Z1557,Z1557⟩,⟨(R u121 Z2541 121),Z6901,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3794,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 (R u82 Z902 82) 84),(R (R Z4824 u12 12) u76 76),(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨(R Z1788 u36 36),Z5750,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2860,(R Z7273 u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4010 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),Z4978,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z6041,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3045 121),(R Z7683 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4303,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u82 Z1319 82),Z5351,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z6550 u28 28) u104 104),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3413⟩,⟨⟨Z705,Z4672,Z705,Z705⟩,⟨(R Z1600 u91 91),(R Z5498 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2619,Z6976,Z2619,Z2619⟩,Z3614⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3837,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u84 Z947 84),(R (R Z4856 u12 12) u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1873,Z5788,Z1873,Z1873⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7351 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4038 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),Z5048,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),(R Z6149 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3206 126),(R Z7735 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4363 u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u84 Z1438 84),Z5397,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2435,(R Z6702 u116 116),Z2435,Z2435⟩,Z3452⟩,⟨⟨(R u71 Z745 71),(R (R Z4740 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1638,Z5560,Z1638,Z1638⟩,⟨(R Z2662 u116 116),(R Z7017 u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3661⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3877,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1044,(R (R Z4883 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1925,Z5841,Z1925,Z1925⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7449 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),Z4084,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1213 84),Z5234,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2187 u110 110),Z6306,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3263 u125 125),(R (R Z7762 u28 28) u104 104),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z637,Z4427,Z637,Z637⟩,⟨(R Z1498 u125 125),(R Z5428 u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6884,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3519⟩,⟨⟨(R Z783 u12 12),(R (R Z4781 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1692 65),Z5606,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2757 117),(R Z7097 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 (R u65 Z847 65) 82),(R (R (R Z4806 u12 12) u76 76) u91 91),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1746,Z5652,Z1746,Z1746⟩,⟨Z2832,(R Z7248 u28 28),Z2832,Z2832⟩⟩,⟨⟨Z287,(R (R Z3988 u12 12) u76 76),Z287,Z287⟩,⟨(R u82 Z1107 82),Z4947,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u7 Z1986 7),Z5982,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7595 u28 28) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4255 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),(R Z5324 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6486 u116 116),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3373,(R Z7796 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z681,Z4623,Z681,Z681⟩,⟨Z1564,(R Z5481 u91 91),Z1564,Z1564⟩,⟨(R u121 Z2548 121),Z6919,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3818,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 (R u82 Z906 82) 84),(R (R Z4830 u12 12) u76 76),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R Z1817 u107 107),Z5769,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2865 117),Z7291,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4019 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),Z4989,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2044,Z6065,Z2044,Z2044⟩,⟨Z3071,(R (R Z7695 u28 28) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z483,(R Z4319 u91 91),Z483,Z483⟩,⟨(R u82 Z1331 82),Z5370,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R Z2347 u125 125),(R Z6566 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3420⟩,⟨⟨(R u7 Z714 7),Z4691,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1604 u91 91),(R Z5506 u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2632,(R Z6992 u28 28),Z2632,Z2632⟩,Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3859,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 (R u82 Z998 82) 84),(R (R Z4861 u12 12) u76 76),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R Z1897 u53 53),Z5821,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7378 u104 104),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4043 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,Z5055,Z1182,Z1182⟩,⟨Z2145,Z6190,Z2145,Z2145⟩,⟨Z3231,(R (R Z7739 u28 28) u116 116),Z3231,Z3231⟩⟩,⟨⟨Z599,Z4372,Z599,Z599⟩,⟨(R (R Z1469 u30 30) u61 61),Z5403,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2448 u107 107),Z6757,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3458⟩,⟨⟨(R u71 Z751 71),(R (R Z4745 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1649,Z5571,Z1649,Z1649⟩,⟨Z2667,Z7037,Z2667,Z2667⟩,Z3675⟩⟩,⟨⟨⟨Z194,Z3881,Z194,Z194⟩,⟨Z1051,(R (R Z4888 u12 12) u76 76),Z1051,Z1051⟩,⟨(R (R Z1945 u46 46) u54 54),Z5846,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2953 121),Z7457,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4100,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1220 84),Z5272,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u43 Z2198 43),(R Z6329 u104 104),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3321,(R (R Z7766 u28 28) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z646,Z4459,Z646,Z646⟩,⟨(R u126 Z1535 126),(R Z5436 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6889,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3528⟩,⟨⟨Z798,(R (R Z4785 u12 12) u76 76),Z798,Z798⟩,⟨(R u65 Z1700 65),Z5616,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7125,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34357 ok34357)
