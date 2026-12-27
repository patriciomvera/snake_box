import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s29751 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008926169741606923) (lf 57349) (lf 57349)) (node (lf 11611185285) (lf 9150503894947532996662) (lf 11611185285) (lf 11611185285)) (node (lf 13758931139) (lf 1103486371706159116) (lf 13758931139) (lf 13758931139)) (node (lf 1080995317645164718) (lf 8781505956480817807402) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 112710479093893) (lf 112160655638556) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062946280693907620) (lf 1035930175990972474) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989323) (lf 138001058627616) (lf 6375989323) (lf 6375989323)) (lf 2056411)) (node (node (lf 10537312389) (lf 8412634126500250615852) (lf 10537312389) (lf 10537312389)) (node (lf 12282388627) (lf 1026932872340865100) (lf 12282388627) (lf 12282388627)) (node (lf 16711885013) (lf 1130507971886301232) (lf 16711885013) (lf 16711885013)) (lf 3211559)) (node (node (lf 6375612447) (lf 8412634130898297126964) (lf 6375612447) (lf 6375612447)) (node (lf 12550824107) (lf 8855473103149164445786) (lf 12550824107) (lf 12550824107)) (node (lf 57181383442468) (lf 134706147213416) (lf 57181383442468) (lf 57181383442468)) (lf 1026919680147488820))) (node (node (node (lf 1597573) (lf 131948912394251) (lf 1597573) (lf 1597573)) (node (lf 12282290339) (lf 8265123229802647207990) (lf 12282290339) (lf 12282290339)) (node (lf 1630279) (lf 1103473178103300116) (lf 1630279) (lf 1630279)) (lf 811091)) (node (node (lf 647215) (lf 981870487788011548) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 8855392024062220468288) (lf 11879702695) (lf 11879702695)) (node (lf 15101190349) (lf 1103486373316771876) (lf 15101190349) (lf 15101190349)) (lf 7919747134)) (node (node (lf 12282159251) (lf 136350985551916) (lf 12282159251) (lf 12282159251)) (node (lf 34638307581975) (lf 981901274113589332) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305051) (lf 134703463465030) (lf 15101305051) (lf 15101305051)) (lf 3350935)) (node (node (lf 35736342732817) (lf 12080463924) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115691372703) (lf 1117018059967381604) (lf 106115691372703) (lf 106115691372703)) (node (lf 131407143526599) (lf 5534689831825006821388) (lf 131407143526599) (lf 131407143526599)) (lf 12483354682))) (node (node (node (lf 4630683653) (lf 7527082315773431414812) (lf 4630683653) (lf 4630683653)) (node (lf 12349472932) (lf 1080963973644107830) (lf 12349472932) (lf 12349472932)) (node (lf 50032947060803) (lf 1130534358286712852) (lf 50032947060803) (lf 50032947060803)) (lf 1859795)) (node (node (lf 3288473613) (lf 7822230229749414133804) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795126800) (lf 8486511185782886891584) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107603027) (lf 1103478676869480486) (lf 6107603027) (lf 6107603027)) (lf 3293443)) (node (node (lf 118759605141654) (lf 1080958476085968940) (lf 118759605141654) (lf 118759605141654)) (node (lf 9076626847213796245654) (lf 9150666041026793046100) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123160269373598) (lf 1103503967247908926) (lf 123160269373598) (lf 123160269373598)) (lf 3309935)) (node (node (lf 123708011454621) (lf 8855464075059188760628) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691389089) (lf 138000118136840) (lf 106115691389089) (lf 106115691389089)) (node (lf 66528037642341) (lf 828755799320117260) (lf 66528037642341) (lf 66528037642341)) (lf 1080969471201902603))) (node (node (node (lf 1188959098322862084) (lf 8486322014807327686684) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 102266125508770) (lf 954865382698156090) (lf 102266125508770) (lf 102266125508770)) (node (lf 5167988804) (lf 1130512368188047382) (lf 5167988804) (lf 5167988804)) (lf 16712130743)) (node (node (lf 14161207443) (lf 819749697295401004) (lf 14161207443) (lf 14161207443)) (node (lf 16174686353) (lf 8486457149184428113996) (lf 16174686353) (lf 16174686353)) (node (lf 46734747664404) (lf 1130500274902138922) (lf 46734747664404) (lf 46734747664404)) (lf 3293455)) (node (node (lf 18143888187405) (lf 8486340042399976734772) (lf 18143888187405) (lf 18143888187405)) (node (lf 1515701) (lf 15435907174) (lf 1515701) (lf 1515701)) (node (lf 1859683) (lf 1130525565549002822) (lf 1859683) (lf 1859683)) (lf 85769020735499)) (node (node (lf 15235113123) (lf 7527136373262611120182) (lf 15235113123) (lf 15235113123)) (node (lf 14161584323) (lf 134706147213320) (lf 14161584323) (lf 14161584323)) (node (lf 15906480301) (lf 999900282413105174) (lf 15906480301) (lf 15906480301)) (lf 1117009264881107028)))) (node (node (node (node (lf 548869) (lf 1026943867054456843) (lf 548869) (lf 548869)) (node (lf 15369281669) (lf 8412670160794827784246) (lf 15369281669) (lf 15369281669)) (node (lf 125907840311491) (lf 1130512367516958732) (lf 125907840311491) (lf 125907840311491)) (node (lf 1974385) (lf 999907981276201030) (lf 1974385) (lf 1974385))) (node (node (lf 918820095555379332) (lf 8412670146501176623132) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1433647) (lf 9150666026733141884986) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 1103490771094913056) (lf 7449862223) (lf 7449862223)) (lf 2056413)) (node (node (lf 14295408773) (lf 116559775957036) (lf 14295408773) (lf 14295408773)) (node (lf 1482805) (lf 9150621000632472748108) (lf 1482805) (lf 1482805)) (node (lf 2040025) (lf 1103492971191943216) (lf 2040025) (lf 2040025)) (lf 3326247)) (node (node (lf 1319071) (lf 9150503893848021368884) (lf 1319071) (lf 1319071)) (node (lf 4362592315) (lf 8486529217773582450784) (lf 4362592315) (lf 4362592315)) (node (lf 1099008066820260036) (lf 765688905285599240) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1080962874132037643))) (node (node (node (lf 1335443) (lf 6641602571436743295004) (lf 1335443) (lf 1335443)) (node (lf 15503646887) (lf 8412724203990356328502) (lf 15503646887) (lf 15503646887)) (node (lf 1468229558850871302) (lf 1103478675661520916) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 2023669)) (node (node (lf 1433745) (lf 9150593952646429409308) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 125357211287616) (lf 12819226795) (lf 12819226795)) (node (lf 16175079631) (lf 1130512369127571492) (lf 16175079631) (lf 16175079631)) (lf 17249018081)) (node (node (lf 12416376981) (lf 8855419034664868462636) (lf 12416376981) (lf 12416376981)) (node (lf 101717107957927) (lf 1008922871877861460) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305045) (lf 134704671424600) (lf 15101305045) (lf 15101305045)) (lf 3227975)) (node (node (lf 10625756950164884652048) (lf 8412697181293080428596) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 864796144299327662) (lf 9150666050922397696102) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 135805726941351) (lf 6272559594774731063308) (lf 135805726941351) (lf 135805726941351)) (lf 102261695397899))) (node (node (node (lf 13221601413) (lf 8412526031313100505116) (lf 13221601413) (lf 13221601413)) (node (lf 58826892337187) (lf 105565599039546) (lf 58826892337187) (lf 58826892337187)) (node (lf 99740291233317385788735498) (lf 1103473178237517846) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2040053)) (node (node (lf 10805715085) (lf 8486313016404165951532) (lf 10805715085) (lf 10805715085)) (node (lf 132503030849709) (lf 1026926275271098432) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698586323) (lf 1130507971215212582) (lf 14698586323) (lf 14698586323)) (lf 3227913)) (node (node (lf 12550643859) (lf 7822239241346715402292) (lf 12550643859) (lf 12550643859)) (node (lf 12416639157) (lf 14630600794) (lf 12416639157) (lf 12416639157)) (node (lf 1843297) (lf 1103512763341062206) (lf 1843297) (lf 1843297)) (lf 3219847)) (node (node (lf 1335331) (lf 9150620987438333214772) (lf 1335331) (lf 1335331)) (node (lf 141300197630113) (lf 16845832200) (lf 141300197630113) (lf 141300197630113)) (node (lf 61030076801099) (lf 8781415867995595816972) (lf 61030076801099) (lf 61030076801099)) (lf 112157300195339))) (node (node (node (lf 145136608681990) (lf 7084387479601361141788) (lf 145136608681990) (lf 145136608681990)) (node (lf 26941055131661) (lf 125356808634426) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980293) (lf 134700241584150) (lf 13758980293) (lf 13758980293)) (lf 66528440295513)) (node (node (lf 29139004465171) (lf 837764095804915756) (lf 29139004465171) (lf 29139004465171)) (node (lf 3691421747) (lf 119860458373196) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406036) (lf 1130507971483648042) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3227927)) (node (node (lf 17594132365324) (lf 7527136372163099492404) (lf 17594132365324) (lf 17594132365324)) (node (lf 16711688377) (lf 16643981418) (lf 16711688377) (lf 16711688377)) (node (lf 7181492323) (lf 1103500669518282826) (lf 7181492323) (lf 7181492323)) (lf 1008900880973791239)) (node (node (lf 55528894275619) (lf 8265006136212335362102) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235342531) (lf 1103464381473275916) (lf 15235342531) (lf 15235342531)) (node (lf 7584211051) (lf 8781505953182282924068) (lf 7584211051) (lf 7584211051)) (lf 15033491552)))) (node (node (node (node (lf 548875) (lf 1080987063388209163) (lf 548875) (lf 548875)) (node (lf 125906229436549) (lf 9150539923744552026166) (lf 125906229436549) (lf 125906229436549)) (node (lf 13758931077) (lf 134699570495500) (lf 13758931077) (lf 13758931077)) (node (lf 7584202800) (lf 8781532989073698357310) (lf 7584202800) (lf 7584202800))) (node (node (lf 385041) (lf 9150539909450900865052) (lf 385041) (lf 385041)) (node (lf 7449485359) (lf 8412634137495366893632) (lf 7449485359) (lf 7449485359)) (node (lf 1958095) (lf 1103503965234642976) (lf 1958095) (lf 1958095)) (lf 2007277)) (node (node (lf 117110136348821) (lf 954857686116761644) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557064724) (lf 123159530176596) (lf 3557064724) (lf 3557064724)) (node (lf 6308978770) (lf 1130525564072607792) (lf 6308978770) (lf 6308978770)) (lf 3309867)) (node (node (lf 1302679) (lf 8486457135990288580660) (lf 1302679) (lf 1302679)) (node (lf 4362592287) (lf 1035951066711900256) (lf 4362592287) (lf 4362592287)) (node (lf 1099008066820014244) (lf 792723697592205320) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 954863182198259719))) (node (node (node (lf 1089541) (lf 94568469331996) (lf 1089541) (lf 1089541)) (node (lf 12416508069) (lf 9150593966940080570422) (lf 12416508069) (lf 12416508069)) (node (lf 15503843527) (lf 1130507970007253012) (lf 15503843527) (lf 15503843527)) (lf 2007219)) (node (node (lf 1695879) (lf 9150611967044938924060) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 136352327729216) (lf 16040583343) (lf 16040583343)) (node (lf 16175079629) (lf 1103503965503078436) (lf 16175079629) (lf 16175079629)) (lf 17248821441)) (node (node (lf 14564139159) (lf 8855446056262632734764) (lf 14564139159) (lf 14564139159)) (node (lf 135802102669479) (lf 1026937270387376212) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803997) (lf 16845832296) (lf 14832803997) (lf 14832803997)) (lf 3195211)) (node (node (lf 123705863954589) (lf 9150566944242804670516) (lf 123705863954589) (lf 123705863954589)) (node (lf 860289795624386718) (lf 134700106678280) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1108016365720846502) (lf 7231790286609372577804) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 12886007872))) (node (node (node (lf 1105927) (lf 9150395794262824747036) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 8486367067296275890234) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416439491) (lf 1103478675795738646) (lf 120410416439491) (lf 120410416439491)) (lf 2023543)) (node (node (lf 1319057) (lf 6863008545114027376684) (lf 1319057) (lf 1319057)) (node (lf 12953460909) (lf 8855473088855513284672) (lf 12953460909) (lf 12953460909)) (node (lf 14698569875) (lf 1130514568285077542) (lf 14698569875) (lf 14698569875)) (lf 3178765)) (node (node (lf 14698373279) (lf 8486322028001467220020) (lf 14698373279) (lf 14698373279)) (node (lf 12953526455) (lf 126458870415456) (lf 12953526455) (lf 12953526455)) (node (lf 6510329888) (lf 1103503967650562116) (lf 6510329888) (lf 6510329888)) (lf 819740897712504843)) (node (node (lf 3422871587) (lf 7822257256844736544822) (lf 3422871587) (lf 3422871587)) (node (lf 1153027620231053472) (lf 134703462531080) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 60480320978986) (lf 7231979437793722482700) (lf 60480320978986) (lf 60480320978986)) (lf 1117004865827602443))) (node (node (node (lf 1155085) (lf 8855274910680699322396) (lf 1155085) (lf 1155085)) (node (lf 26391299309580) (lf 8412697184591615311930) (lf 26391299309580) (lf 26391299309580)) (node (lf 130305886871693) (lf 1130493677161185312) (lf 130305886871693) (lf 130305886871693)) (lf 8121024600)) (node (node (lf 46732801122309) (lf 105564659515436) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959873587) (lf 131955086458956) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 1130525563669954602) (lf 1777753) (lf 1777753)) (lf 3211553)) (node (node (lf 10537312397) (lf 8412580087702768582708) (lf 10537312397) (lf 10537312397)) (node (lf 34638576115755) (lf 1008926170412744794) (lf 34638576115755) (lf 34638576115755)) (node (lf 15504007363) (lf 1103512764146368586) (lf 15504007363) (lf 15504007363)) (lf 94565113888779)) (node (node (lf 10773348923200854310916) (lf 9150449851752004452406) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613893) (lf 1130493675819008012) (lf 1613893) (lf 1613893)) (node (lf 7449960495) (lf 7969849215037097885734) (lf 7449960495) (lf 7449960495)) (lf 15435874315)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080989263955099748) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 126456051843126) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377247941) (lf 1130485979774369812) (lf 125908377247941) (lf 125908377247941)) (node (lf 1153054011731837104) (lf 8781541996272953114686) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 647179) (lf 10469851164) (lf 647179) (lf 647179)) (node (lf 4228243495) (lf 8265096213702441074752) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 1130534359092019232) (lf 14966972615) (lf 14966972615)) (lf 7986864223)) (node (node (lf 10256632915856606773254) (lf 123156845821996) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9002839869819446395028) (lf 131955623329876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832853195) (lf 1130534360165761072) (lf 14832853195) (lf 14832853195)) (lf 3260721)) (node (node (lf 14966579351) (lf 119858847760436) (lf 14966579351) (lf 14966579351)) (node (lf 106115691405495) (lf 1117015860944126048) (lf 106115691405495) (lf 106115691405495)) (node (lf 61029942616103) (lf 855777391849848840) (lf 61029942616103) (lf 61029942616103)) (lf 1008906378532012043))) (node (node (node (lf 4630585349) (lf 774704904928591900) (lf 4630585349) (lf 4630585349)) (node (lf 101166882275492) (lf 9150611981338590085174) (lf 101166882275492) (lf 101166882275492)) (node (lf 1777861) (lf 1130514567077117972) (lf 1777861) (lf 1777861)) (lf 2023603)) (node (node (lf 927837191354318982) (lf 9150666010240467468316) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 62126769446957) (lf 981890278997311552) (lf 62126769446957) (lf 62126769446957)) (node (lf 1843345) (lf 1103512761596231716) (lf 1843345) (lf 1843345)) (lf 3195139)) (node (node (lf 14564139169) (lf 8855464070661142249516) (lf 14564139169) (lf 14564139169)) (node (lf 135801968320663) (lf 8855473099850629562452) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338139) (lf 1103490773108179006) (lf 6510338139) (lf 6510338139)) (lf 3228009)) (node (node (lf 12953329821) (lf 8855446060660679245876) (lf 12953329821) (lf 12953329821)) (node (lf 4362584096) (lf 134700912082952) (lf 4362584096) (lf 4362584096)) (node (lf 9076870067985174806694) (lf 8191020978444014092300) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1008911878707740736))) (node (node (node (lf 581639) (lf 7822239228152575868956) (lf 581639) (lf 581639)) (node (lf 102816082649251) (lf 9150503897146556252218) (lf 102816082649251) (lf 102816082649251)) (node (lf 119860459299010) (lf 1103486372377247766) (lf 119860459299010) (lf 119860459299010)) (lf 974951)) (node (node (lf 5570207763) (lf 8043600165833586163756) (lf 5570207763) (lf 5570207763)) (node (lf 132504104607917) (lf 9150666030031676768320) (lf 132504104607917) (lf 132504104607917)) (node (lf 46734814781461) (lf 134701315325990) (lf 46734814781461) (lf 46734814781461)) (lf 3162383)) (node (node (lf 119859250970780) (lf 7527109350565335220276) (lf 119859250970780) (lf 119859250970780)) (node (lf 16711622839) (lf 126459138850916) (lf 16711622839) (lf 16711622839)) (node (lf 15101304993) (lf 1103492972668338246) (lf 15101304993) (lf 15101304993)) (lf 10469212171)) (node (node (lf 15235063971) (lf 8412553067204515938358) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 134704670638088) (lf 5033730115) (lf 5033730115)) (node (lf 16175177933) (lf 8191264172823892541452) (lf 16175177933) (lf 16175177933)) (lf 1026937272333533268))) (node (node (node (lf 81000833945388945089052676) (lf 8265006121918684200988) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 1008908578226700346) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 1130496975696117792) (lf 130305886822541) (lf 130305886822541)) (lf 1153058410315284664)) (node (node (lf 14295408787) (lf 864785693569187884) (lf 14295408787) (lf 14295408787)) (node (lf 12148170915) (lf 8412724216084984234060) (lf 12148170915) (lf 12148170915)) (node (lf 136904298930389) (lf 1130534359763107882) (lf 136904298930389) (lf 136904298930389)) (lf 3178789)) (node (node (lf 990879889489035404) (lf 9150449850652492824628) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 3959832618) (lf 1026940568922259546) (lf 3959832618) (lf 3959832618)) (node (lf 57731139264549) (lf 1103512765085892696) (lf 57731139264549) (lf 57731139264549)) (lf 864790093561856052)) (node (node (lf 99517413499043) (lf 8412634131997808754742) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042021381) (lf 1103478675124649996) (lf 55531042021381) (lf 55531042021381)) (node (lf 132507192058063) (lf 855785095679164458) (lf 132507192058063) (lf 132507192058063)) (lf 16643981319))))) (node (node (node (node (node (lf 90117) (lf 1080983764853276683) (lf 90117) (lf 90117)) (node (lf 15369347237) (lf 116560447045686) (lf 15369347237) (lf 15369347237)) (node (lf 14295802051) (lf 1130507969470382092) (lf 14295802051) (lf 14295802051)) (node (lf 131957436039342) (lf 8191210149419573297200) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 112711552835717) (lf 8412634117704157593628) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693907596) (lf 9150620990736868098106) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731147) (lf 1103486373048336416) (lf 7449731147) (lf 7449731147)) (lf 2056379)) (node (node (lf 12147990677) (lf 8486421102795223040044) (lf 12147990677) (lf 12147990677)) (node (lf 12550824099) (lf 8855464088253328293964) (lf 12550824099) (lf 12550824099)) (node (lf 16711950553) (lf 1103489672657010736) (lf 16711950553) (lf 16711950553)) (lf 3227943)) (node (node (lf 4228112407) (lf 8486421107193269551156) (lf 4228112407) (lf 4228112407)) (node (lf 1126004372998078634) (lf 1080983764853407834) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 55531914428452) (lf 666609712007053320) (lf 55531914428452) (lf 55531914428452)) (lf 1026919677798285323))) (node (node (node (lf 1204359) (lf 136348502524010) (lf 1204359) (lf 1204359)) (node (lf 15503515811) (lf 981884781439172662) (lf 15503515811) (lf 15503515811)) (node (lf 1468216364241534982) (lf 1130494775867523092) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 811059)) (node (node (lf 81605370723245044590002182) (lf 8412724189696705167388) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 9150539929242110165056) (lf 12819243183) (lf 12819243183)) (node (lf 16174932173) (lf 1130507971080994852) (lf 16174932173) (lf 16174932173)) (lf 7919616062)) (node (node (lf 12282224791) (lf 8265123224305089069100) (lf 12282224791) (lf 12282224791)) (node (lf 531458844581576742) (lf 8855419056655101018196) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 14832853205) (lf 138001998348358) (lf 14832853205) (lf 14832853205)) (lf 3195205)) (node (node (lf 53330676293661) (lf 131953475846196) (lf 53330676293661) (lf 53330676293661)) (node (lf 105015911309487) (lf 9150666049822886068324) (lf 105015911309487) (lf 105015911309487)) (node (lf 131407143526567) (lf 5903624713299868942348) (lf 131407143526567) (lf 131407143526567)) (lf 12482723851))) (node (node (node (lf 4630814725) (lf 7822230220953321111580) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 1116992771199942710) (lf 1400875) (lf 1400875)) (node (lf 58829040083011) (lf 1103469879702585366) (lf 58829040083011) (lf 58829040083011)) (lf 1859763)) (node (node (lf 2214731785) (lf 98967589650476) (lf 2214731785) (lf 2214731785)) (node (lf 11216124835161333678096) (lf 1008911876761583680) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5704933443) (lf 1130500274633703462) (lf 5704933443) (lf 5704933443)) (lf 3318163)) (node (node (lf 118759605141652) (lf 1116987273641803820) (lf 118759605141652) (lf 118759605141652)) (node (lf 9076653869361651826838) (lf 123159932829786) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008928926708908190) (lf 1130525565012131902) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342703)) (node (node (lf 12953329809) (lf 9150611980239078457396) (lf 12953329809) (lf 12953329809)) (node (lf 106115691323553) (lf 134701985955848) (lf 106115691323553) (lf 106115691323553)) (node (lf 1621357445551800420) (lf 7010528436916257636364) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 1116998269764829248))) (node (node (node (lf 1188959098322862084) (lf 819740901202378780) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 102266259726498) (lf 8855392020763685584954) (lf 102266259726498) (lf 102266259726498)) (node (lf 5167988748) (lf 1130514567211335702) (lf 5167988748) (lf 5167988748)) (lf 16577781943)) (node (node (lf 1466515) (lf 8855256905078282829868) (lf 1466515) (lf 1466515)) (node (lf 132504104607889) (lf 954875278302806092) (lf 132504104607889) (lf 132504104607889)) (node (lf 48384216432660) (lf 134702523826218) (lf 48384216432660) (lf 48384216432660)) (lf 3195157)) (node (node (lf 2147721236) (lf 837768493851426868) (lf 2147721236) (lf 2147721236)) (node (lf 16711622837) (lf 131956831289446) (lf 16711622837) (lf 16711622837)) (node (lf 6913040483) (lf 134703462809670) (lf 6913040483) (lf 6913040483)) (lf 1080949679992307723)) (node (node (lf 8338730055520019054755) (lf 7822284278442500816950) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235326147) (lf 138004682096648) (lf 15235326147) (lf 15235326147)) (node (lf 1080994217999302828) (lf 8191147092427720228900) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1117009263874179083)))) (node (node (node (node (lf 286727) (lf 123154362876000) (lf 286727) (lf 286727)) (node (lf 99517413499013) (lf 8486457137089800208438) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182403) (lf 1103492968776024076) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856913457) (lf 999910180299456586) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 918828891648401540) (lf 8486457122796149047324) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288719403) (lf 7822338327135587500096) (lf 3288719403) (lf 3288719403)) (node (lf 1695947) (lf 1130512368859136032) (lf 1695947) (lf 1695947)) (lf 2105589)) (node (node (lf 14295670933) (lf 8265096202707324796972) (lf 14295670933) (lf 14295670933)) (node (lf 3557179428) (lf 1117004865827848268) (lf 3557179428) (lf 3557179428)) (node (lf 1794139) (lf 1130514568956166192) (lf 1794139) (lf 1794139)) (lf 3162411)) (node (node (lf 10805829783) (lf 116560312827956) (lf 10805829783) (lf 10805829783)) (node (lf 35738356211759) (lf 1026943867457142880) (lf 35738356211759) (lf 35738356211759)) (node (lf 1099008066820260004) (lf 792710503452475400) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1116991672695062580))) (node (node (node (lf 1597587) (lf 7084324429206577840156) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 8486511180285328752694) (lf 127005875298467) (lf 127005875298467)) (node (lf 12027736546106338197510) (lf 134702523645972) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2056437)) (node (node (lf 1695889) (lf 8486529180390187106332) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 126456722931776) (lf 16040452267) (lf 16040452267)) (node (lf 1843405) (lf 1103492970386636836) (lf 1843405) (lf 1843405)) (lf 17249018049)) (node (node (lf 14563860629) (lf 9150566939844758159404) (lf 14563860629) (lf 14563860629)) (node (lf 105015777091751) (lf 8855446078252865290324) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305037) (lf 134705074077790) (lf 15101305037) (lf 15101305037)) (lf 3260743)) (node (node (lf 87046201075363972919820304) (lf 8486484157588052852788) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 864796144299327646) (lf 1117024657037197418) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 131407143297191) (lf 6493920523659648335884) (lf 131407143297191) (lf 131407143297191)) (lf 1116994970222804999))) (node (node (node (lf 11074183301) (lf 8486313007608072929308) (lf 11074183301) (lf 11074183301)) (node (lf 58827831877675) (lf 8043645209526441345082) (lf 58827831877675) (lf 58827831877675)) (node (lf 113813212455107) (lf 1130494776001740822) (lf 113813212455107) (lf 113813212455107)) (lf 2007269)) (node (node (lf 11879456909) (lf 810742498040643628) (lf 11879456909) (lf 11879456909)) (node (lf 12953460911) (lf 8855464081656258527296) (lf 12953460911) (lf 12953460911)) (node (lf 14295916739) (lf 1103489671985922086) (lf 14295916739) (lf 14295916739)) (lf 3260681)) (node (node (lf 14698127507) (lf 100067638165556) (lf 14698127507) (lf 14698127507)) (node (lf 12416639157) (lf 131956025983066) (lf 12416639157) (lf 12416639157)) (node (lf 53332690018337) (lf 1130534361105285182) (lf 53332690018337) (lf 53332690018337)) (lf 774704900767711243)) (node (node (lf 2617548835) (lf 1080962874132480052) (lf 2617548835) (lf 2617548835)) (node (lf 869299194036617376) (lf 134702925594632) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61030076604459) (lf 7453277316283856453644) (lf 61030076604459) (lf 61030076604459)) (lf 1080976068271767563))) (node (node (node (lf 106507) (lf 8264979100320919928860) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 126456320278586) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832738507) (lf 137998776467478) (lf 14832738507) (lf 14832738507)) (lf 66528373178456)) (node (node (lf 46732801122323) (lf 9150422824656682041388) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959857203) (lf 123158993305676) (lf 3959857203) (lf 3959857203)) (node (lf 9002984002601856041108) (lf 1130512369530224682) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3277079)) (node (node (lf 10805813397) (lf 7822284277342989189172) (lf 10805813397) (lf 10805813397)) (node (lf 16711688377) (lf 136355548954736) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 1103503968053215306) (lf 15504023779) (lf 15504023779)) (lf 1008900883591462956)) (node (node (lf 29140078338053) (lf 8412580088802280210486) (lf 29140078338053) (lf 29140078338053)) (node (lf 14161633475) (lf 1130485979237498892) (lf 14161633475) (lf 14161633475)) (node (lf 7584211047) (lf 855785095410728998) (lf 7584211047) (lf 7584211047)) (lf 15033171979)))) (node (node (node (node (lf 286739) (lf 1117015861950873696) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 119858981978166) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369674949) (lf 137998105378828) (lf 15369674949) (lf 15369674949)) (node (lf 16175194349) (lf 7453376422963449479230) (lf 16175194349) (lf 16175194349))) (node (node (lf 647185) (lf 123155772080156) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 918839884214009920) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 1130525562998865952) (lf 13893198023) (lf 13893198023)) (lf 2007261)) (node (node (lf 117110136283269) (lf 8855392013067104190508) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973625493) (lf 125358553464916) (lf 101716973625493) (lf 101716973625493)) (node (lf 6308978762) (lf 134701986414640) (lf 6308978762) (lf 6308978762)) (lf 3178801)) (node (node (lf 1564831) (lf 954862084163272756) (lf 1564831) (lf 1564831)) (node (lf 4228341815) (lf 8855473106447699329120) (lf 4228341815) (lf 4228341815)) (node (lf 1892455) (lf 855774093314916360) (lf 1892455) (lf 1892455)) (lf 954863182198259723))) (node (node (node (lf 872488965) (lf 8264916049926136627228) (lf 872488965) (lf 872488965)) (node (lf 12416589991) (lf 8486529194683838267446) (lf 12416589991) (lf 12416589991)) (node (lf 1035941177349128326) (lf 1103489670777962516) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2056439)) (node (node (lf 1433759) (lf 8855473069064303984668) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 8265123235300205346880) (lf 1450033) (lf 1450033)) (node (lf 15101173905) (lf 1130525563267301412) (lf 15101173905) (lf 15101173905)) (lf 1157561459784024256)) (node (node (lf 12416458901) (lf 9150593961442522431532) (lf 12416458901) (lf 12416458901)) (node (lf 100617327796375) (lf 8855464092651374805076) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832738461) (lf 134706147819630) (lf 14832738461) (lf 14832738461)) (lf 3277145)) (node (node (lf 12953329823) (lf 8412724202890844700724) (lf 12953329823) (lf 12953329823)) (node (lf 1581121) (lf 137998641561608) (lf 1581121) (lf 1581121)) (node (lf 1071983720075411622) (lf 7305577262904345001996) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 12885426187))) (node (node (node (lf 73735) (lf 6863008536317934354460) (lf 73735) (lf 73735)) (node (lf 90068884532267569981440010) (lf 864793390150582330) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981897982156300482) (lf 1130500273559961622) (lf 981897982156300482) (lf 981897982156300482)) (lf 991351)) (node (node (lf 1450129) (lf 7527091331768779194412) (lf 1450129) (lf 1450129)) (node (lf 11879686289) (lf 9150620994035402981440) (lf 11879686289) (lf 11879686289)) (node (lf 981901281160872082) (lf 1103500667102363686) (lf 981901281160872082) (lf 981901281160872082)) (lf 3195149)) (node (node (lf 14698373267) (lf 819754095341912116) (lf 14698373267) (lf 14698373267)) (node (lf 136902151184567) (lf 15033253984) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510280736) (lf 1130525565414785092) (lf 6510280736) (lf 6510280736)) (lf 864776894657298443)) (node (node (lf 11208532131) (lf 102266795671606) (lf 11208532131) (lf 11208532131)) (node (lf 1153027619828400288) (lf 138001997414408) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 60480320782378) (lf 7305766414088694906892) (lf 60480320782378) (lf 60480320782378)) (lf 14228185172))) (node (node (node (lf 42333143932933) (lf 9150422815860589019164) (lf 42333143932933) (lf 42333143932933)) (node (lf 24741830492172) (lf 981886980462428218) (lf 24741830492172) (lf 24741830492172)) (node (lf 14832738501) (lf 1103473178908606496) (lf 14832738501) (lf 14832738501)) (lf 141303956299993)) (node (node (lf 10182836931262867980292) (lf 8043645201829859950636) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959840787) (lf 136353133035596) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769429) (lf 134701583761450) (lf 66526963769429) (lf 66526963769429)) (lf 3244321)) (node (node (lf 14832345237) (lf 8486367063997741006900) (lf 14832345237) (lf 14832345237)) (node (lf 34088820293674) (lf 8855446081551400173658) (lf 34088820293674) (lf 34088820293674)) (node (lf 15504007331) (lf 1130534361910591562) (lf 15504007331) (lf 15504007331)) (lf 1116987273641295879)) (node (node (lf 11611185315) (lf 7822338321638029361206) (lf 11611185315) (lf 11611185315)) (node (lf 55530505150531) (lf 1103473177566429196) (lf 55530505150531) (lf 55530505150531)) (node (lf 7449927759) (lf 8191210143922015158310) (lf 7449927759) (lf 7449927759)) (lf 1106026)))) (node (node (node (node (lf 1106053) (lf 1080989262411497483) (lf 1106053) (lf 1106053)) (node (lf 10847144907794593103878) (lf 12214681654) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907840311429) (lf 1103469879568367636) (lf 125907840311429) (lf 125907840311429)) (node (lf 974947) (lf 972881980096708670) (lf 974947) (lf 974947))) (node (node (lf 647175) (lf 131951865233436) (lf 647175) (lf 647175)) (node (lf 7449468967) (lf 8412670166292385923136) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 1130496975964553252) (lf 16040714439) (lf 16040714439)) (lf 7986733119)) (node (node (lf 1252017190627065862) (lf 125355869110316) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1098977826827436180) (lf 136353669906516) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14967070923) (lf 134702926594110) (lf 14967070923) (lf 14967070923)) (lf 3309873)) (node (node (lf 14966841503) (lf 123157382692916) (lf 14966841503) (lf 14966841503)) (node (lf 106115691405487) (lf 9150666047623862812768) (lf 106115691405487) (lf 106115691405487)) (node (lf 65427989127239) (lf 104465953177608) (lf 65427989127239) (lf 65427989127239)) (lf 1035927976698888199))) (node (node (node (lf 1409392645) (lf 8855211860285916020764) (lf 1409392645) (lf 1409392645)) (node (lf 11812520100) (lf 1035927976967716918) (lf 11812520100) (lf 11812520100)) (node (lf 14497136836) (lf 1103503964429336596) (lf 14497136836) (lf 14497136836)) (lf 2056419)) (node (node (lf 1187857) (lf 6715425585324827770924) (lf 1187857) (lf 1187857)) (node (lf 62125695672337) (lf 8855419045659984740416) (lf 62125695672337) (lf 62125695672337)) (node (lf 1974417) (lf 1130534359360454692) (lf 1974417) (lf 1974417)) (lf 3219847)) (node (node (lf 101165808402580) (lf 9150611975841031946284) (lf 101165808402580) (lf 101165808402580)) (node (lf 7010591510958326464662) (lf 9150621005030519259220) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338127) (lf 1130512370872401982) (lf 6510338127) (lf 6510338127)) (lf 3309929)) (node (node (lf 15100813469) (lf 9150593965840568942644) (lf 15100813469) (lf 15100813469)) (node (lf 35738289045536) (lf 137999446966280) (lf 35738289045536) (lf 35738289045536)) (node (lf 62129454243941) (lf 666609717644263436) (lf 62129454243941) (lf 62129454243941)) (lf 1008911876090232843))) (node (node (node (lf 1237127) (lf 100066027552796) (lf 1237127) (lf 1237127)) (node (lf 837765199746654370) (lf 116560715481146) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 119860593516738) (lf 1130507970141470742) (lf 119860593516738) (lf 119860593516738)) (lf 974903)) (node (node (lf 10134659219) (lf 8264961094718503436332) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833297) (lf 116561923440716) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972254741) (lf 137999850209318) (lf 48933972254741) (lf 48933972254741)) (lf 3211535)) (node (node (lf 119859250954386) (lf 7822257255745224917044) (lf 119859250954386) (lf 119859250954386)) (node (lf 12953526453) (lf 15301689444) (lf 12953526453) (lf 12953526453)) (node (lf 141302345441441) (lf 1130514570432561222) (lf 141302345441441) (lf 141302345441441)) (lf 981870486713761803)) (node (node (lf 11476983971) (lf 8486340043499488362550) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 134705073340424) (lf 5033746499) (lf 5033746499)) (node (lf 16175177901) (lf 8781559983183671934988) (lf 16175177901) (lf 16175177901)) (lf 1035944471588290644))) (node (node (node (lf 81000834017446539126980612) (lf 8412580074508629049372) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 9150593969139103825978) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 1103478676466827296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9445854497302812229816)) (node (node (lf 99516339626131) (lf 9150449846254446313516) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170899) (lf 1008918473831350348) (lf 12148170899) (lf 12148170899)) (node (lf 15101272277) (lf 134702523875376) (lf 15101272277) (lf 15101272277)) (lf 3195173)) (node (node (lf 1302559) (lf 7822338320538517733428) (lf 1302559) (lf 1302559)) (node (lf 105015911276715) (lf 8855464095949909688410) (lf 105015911276715) (lf 105015911276715)) (node (lf 55531981545509) (lf 134705073422430) (lf 55531981545509) (lf 55531981545509)) (lf 12080701492)) (node (node (lf 125905692565667) (lf 8486421108292781178934) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953868503918561476612) (lf 1130500272888872972) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 132507192058031) (lf 1071957877793341482) (lf 132507192058031) (lf 132507192058031)) (lf 16644104312))))) (node (node (node (node (node (lf 155653) (lf 1117012563415990362) (lf 155653) (lf 155653)) (node (lf 12148056197) (lf 8043735279319965663286) (lf 12148056197) (lf 12148056197)) (node (lf 15369543875) (lf 1103489670241091596) (lf 15369543875) (lf 15369543875)) (node (lf 1080995317645164718) (lf 891817192172601406) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 112711552966797) (lf 8486421093999130017820) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062944631225090188) (lf 1080966172667363386) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989319) (lf 1130507970812559392) (lf 6375989319) (lf 6375989319)) (lf 2105595)) (node (node (lf 14295474325) (lf 8855355984270085161004) (lf 14295474325) (lf 14295474325)) (node (lf 12550824083) (lf 9150611993433217990732) (lf 12550824083) (lf 12550824083)) (node (lf 1843417) (lf 1103490772168654896) (lf 1843417) (lf 1843417)) (lf 3260711)) (node (node (lf 6375596055) (lf 918833287144243252) (lf 6375596055) (lf 6375596055)) (node (lf 1564735) (lf 1117012562409242714) (lf 1564735) (lf 1564735)) (node (lf 57181383196708) (lf 738667307118723080) (lf 57181383196708) (lf 57181383196708)) (lf 98965107064884))) (node (node (node (lf 1335431) (lf 136347495776267) (lf 1335431) (lf 1335431)) (node (lf 12282355879) (lf 8855419040162426601526) (lf 12282355879) (lf 12282355879)) (node (lf 12027736546106338197510) (lf 1103475377126588436) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 679987)) (node (node (lf 1187975) (lf 1008892085552283676) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 119859653066816) (lf 16040468655) (lf 16040468655)) (node (lf 1843407) (lf 1103489671851704356) (lf 1843407) (lf 1843407)) (lf 7382745150)) (node (node (lf 819742003734659206) (lf 8486484153190006341676) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 531458844581576726) (lf 8412724220483030745172) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 14832853197) (lf 134703731900490) (lf 14832853197) (lf 14832853197)) (lf 3162439)) (node (node (lf 53330676293649) (lf 136351522422836) (lf 53330676293649) (lf 53330676293649)) (node (lf 105015911309471) (lf 1080990361923174502) (lf 105015911309471) (lf 105015911309471)) (node (lf 127008828350631) (lf 6051198665889813790732) (lf 127008828350631) (lf 127008828350631)) (lf 102261695397895))) (node (node (node (lf 10000375941) (lf 98966515908636) (lf 10000375941) (lf 10000375941)) (node (lf 32438747504683) (lf 9150666024534118629430) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829979623499) (lf 1130491477466808342) (lf 58829979623499) (lf 58829979623499)) (lf 1728691)) (node (node (lf 3288473609) (lf 8264952087519248678956) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 9150593972437638709312) (lf 11879702701) (lf 11879702701)) (node (lf 5704933395) (lf 138001058676774) (lf 5704933395) (lf 5704933395)) (lf 3178761)) (node (node (lf 12550660253) (lf 9150666019036560490540) (lf 12550660253) (lf 12550660253)) (node (lf 9076653868811560468630) (lf 125358956118106) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160269275294) (lf 134702925938750) (lf 123160269275294) (lf 123160269275294)) (lf 3252619)) (node (node (lf 15101075617) (lf 1035926877456089140) (lf 15101075617) (lf 15101075617)) (node (lf 141300197744817) (lf 138000520839176) (lf 141300197744817) (lf 141300197744817)) (node (lf 1621361843598311524) (lf 7453250294686092181516) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 954875280248963148))) (node (node (node (lf 1188959098322862084) (lf 8855256896282189807644) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1417261) (lf 9150539925943575281722) (lf 1417261) (lf 1417261)) (node (lf 42336164282380) (lf 1103503964563554326) (lf 42336164282380) (lf 42336164282380)) (lf 136356019617974)) (node (node (lf 1728659) (lf 9150404810258172526636) (lf 1728659) (lf 1728659)) (node (lf 8855301943827497320592) (lf 8855392030659290234956) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 119311307530437) (lf 138001058709546) (lf 119311307530437) (lf 119311307530437)) (lf 3162391)) (node (node (lf 2147721228) (lf 8855274923874838855732) (lf 2147721228) (lf 2147721228)) (node (lf 16711622837) (lf 136354877866086) (lf 16711622837) (lf 16711622837)) (node (lf 7181475939) (lf 1103512763877933126) (lf 7181475939) (lf 7181475939)) (lf 1116978478555529244)) (node (node (lf 1351717) (lf 105565330604086) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 1103463281961631756) (lf 13624729795) (lf 13624729795)) (node (lf 1957999) (lf 7231979450987862016036) (lf 1957999) (lf 1957999)) (lf 14630838362)))) (node (node (node (node (lf 155659) (lf 123152416636939) (lf 155659) (lf 155659)) (node (lf 125906229502117) (lf 954863183674900534) (lf 125906229502117) (lf 125906229502117)) (node (lf 14295867589) (lf 1130514566540247052) (lf 14295867589) (lf 14295867589)) (node (lf 7584202856) (lf 999917876880851032) (lf 7584202856) (lf 7584202856))) (node (node (lf 918828892453732493) (lf 954848890023739420) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3288719399) (lf 112163071557696) (lf 3288719399) (lf 3288719399)) (node (lf 1695943) (lf 1103492970118201376) (lf 1695943) (lf 1695943)) (lf 2105581)) (node (node (lf 99516339626117) (lf 8412670155297269645356) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557179412) (lf 9150666036628746534988) (lf 3557179412) (lf 3557179412)) (node (lf 52232909905995) (lf 1103500667773452336) (lf 52232909905995) (lf 52232909905995)) (lf 3195179)) (node (node (lf 12819112095) (lf 8265096207105371308084) (lf 12819112095) (lf 12819112095)) (node (lf 4362592311) (lf 8855464099248444571744) (lf 4362592311) (lf 4362592311)) (node (lf 1099004218327990436) (lf 101164465094664) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1116991671687872523))) (node (node (node (lf 1597603) (lf 7527046286976412385308) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 1008906379203444790) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893165251) (lf 138001058529300) (lf 13893165251) (lf 13893165251)) (lf 2007267)) (node (node (lf 1302663) (lf 1026906484061798428) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 12885770304) (lf 12819226791) (lf 12819226791)) (node (lf 1974477) (lf 1130514568150859812) (lf 1974477) (lf 1974477)) (lf 17248952545)) (node (node (lf 12416458903) (lf 8412724198492798189612) (lf 12416458903) (lf 12416458903)) (node (lf 105015777091735) (lf 9150593983432754987092) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101304989) (lf 138003608961118) (lf 15101304989) (lf 15101304989)) (lf 3293511)) (node (node (lf 10625756967207516225552) (lf 981883681927544884) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 864796144299262110) (lf 134699569741832) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 135805189808295) (lf 828743704692031500) (lf 135805189808295) (lf 135805189808295)) (lf 1116994971229945914))) (node (node (node (lf 13221666949) (lf 810733701947621404) (lf 13221666949) (lf 13221666949)) (node (lf 58827831894059) (lf 8265006138411358617658) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410416455883) (lf 1103475377260806166) (lf 120410416455883) (lf 120410416455883)) (lf 2007253)) (node (node (lf 1187981) (lf 8855247897879028072492) (lf 1187981) (lf 1187981)) (node (lf 16174686383) (lf 9150611986836148224064) (lf 16174686383) (lf 16174686383)) (node (lf 14295916691) (lf 1103490771497566246) (lf 14295916691) (lf 14295916691)) (lf 3293449)) (node (node (lf 14698373277) (lf 8264961099116549947444) (lf 14698373277) (lf 14698373277)) (node (lf 136901614297269) (lf 136354072559706) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510329944) (lf 1103490773510832196) (lf 6510329944) (lf 6510329944)) (lf 810733698323546123)) (node (node (lf 2885984291) (lf 1116991671688314932) (lf 2885984291) (lf 2885984291)) (node (lf 1153027620231119024) (lf 138001460477960) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 58830516477995) (lf 855785093665898508) (lf 58830516477995) (lf 58830516477995)) (lf 1117004865827602439))) (node (node (node (lf 352267) (lf 8412553052910864777244) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 131953878499386) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980237) (lf 1130534358420930582) (lf 13758980237) (lf 13758980237)) (lf 8121139304)) (node (node (lf 29139004465157) (lf 7527136367765052981292) (lf 29139004465157) (lf 29139004465157)) (node (lf 3557187619) (lf 125358016593996) (lf 3557187619) (lf 3557187619)) (node (lf 9003002017000365523092) (lf 1130514568553513002) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293463)) (node (node (lf 10805813389) (lf 105565196386356) (lf 10805813389) (lf 10805813389)) (node (lf 2039993) (lf 8412724223781565628506) (lf 2039993) (lf 2039993)) (node (lf 15369789635) (lf 1130525565817438282) (lf 15369789635) (lf 15369789635)) (lf 1008900880973791243)) (node (node (lf 55528894341157) (lf 8486367065097252634678) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235375299) (lf 1130491476795719692) (lf 15235375299) (lf 15235375299)) (node (lf 7449960551) (lf 999900283486847014) (lf 7449960551) (lf 7449960551)) (lf 15301927012)))) (node (node (node (node (lf 548883) (lf 125353386131556) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 123157516910646) (lf 1368103) (lf 1368103)) (node (lf 14295801989) (lf 1103512759985618956) (lf 14295801989) (lf 14295801989)) (node (lf 17248952559) (lf 7969885257028256448574) (lf 17248952559) (lf 17248952559))) (node (node (lf 253963) (lf 125354795368476) (lf 253963) (lf 253963)) (node (lf 4228243499) (lf 9150503900445091135552) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 134700912672800) (lf 14966972619) (lf 14966972619)) (lf 1941725)) (node (node (lf 7822230220957683957892) (lf 9150539918246993887276) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098979476296319140) (lf 126458065109076) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6107578442) (lf 138000521297968) (lf 6107578442) (lf 6107578442)) (lf 3211569)) (node (node (lf 1826975) (lf 8855392017465150701620) (lf 1826975) (lf 1826975)) (node (lf 4228309039) (lf 9150621011627589025888) (lf 4228309039) (lf 4228309039)) (node (lf 57731273482279) (lf 999889283538255880) (lf 57731273482279) (lf 57731273482279)) (lf 12214919222))) (node (node (node (lf 1409359877) (lf 8412490002516081475612) (lf 1409359877) (lf 1409359877)) (node (lf 12416589989) (lf 1026920777712959542) (lf 12416589989) (lf 12416589989)) (node (lf 1630405) (lf 1103490770289606676) (lf 1630405) (lf 1630405)) (lf 2023651)) (node (node (lf 1695903) (lf 9150620974244193681436) (lf 1695903) (lf 1695903)) (node (lf 35737416622125) (lf 8412697187890150195264) (lf 35737416622125) (lf 35737416622125)) (node (lf 16174915729) (lf 134701181108260) (lf 16174915729) (lf 16174915729)) (lf 3162371)) (node (node (lf 14563942549) (lf 8486529189186280128556) (lf 14563942549) (lf 14563942549)) (node (lf 105015642742935) (lf 9150611997831264501844) (lf 105015642742935) (lf 105015642742935)) (node (lf 8265136760400524181660) (lf 138004682702958) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3318163)) (node (node (lf 15100813471) (lf 8486511179185817124916) (lf 15100813471) (lf 15100813471)) (node (lf 35738356162593) (lf 134700240912392) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108012517094375590) (lf 7453151215494289850380) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 981890277923356679))) (node (node (node (lf 188423) (lf 7084369465202851627036) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 9150449853951027707962) (lf 102816082665643) (lf 102816082665643)) (node (lf 113263389532354) (lf 134702523662358) (lf 113263389532354) (lf 113263389532354)) (lf 8121147495)) (node (node (lf 1204243) (lf 7822239236948668891180) (lf 1204243) (lf 1204243)) (node (lf 16174686381) (lf 1080969471202246720) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 1103503965637296166) (lf 1744981) (lf 1744981)) (lf 3244301)) (node (node (lf 102265185861778) (lf 8855256909476329340980) (lf 102265185861778) (lf 102265185861778)) (node (lf 1515703) (lf 131956428636256) (lf 1515703) (lf 1515703)) (node (lf 15101321433) (lf 134703328591940) (lf 15101321433) (lf 15101321433)) (lf 918820090991050763)) (node (node (lf 11476967587) (lf 8043618185729653817398) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 134703730999304) (lf 1597507) (lf 1597507)) (node (lf 58830449360938) (lf 7453340366678639755276) (lf 58830449360938) (lf 58830449360938)) (lf 14227767307))) (node (node (node (lf 42334217805837) (lf 7822284264148849655836) (lf 42334217805837) (lf 42334217805837)) (node (lf 26391299260428) (lf 8412724206189379584058) (lf 26391299260428) (lf 26391299260428)) (node (lf 15906480325) (lf 1130494776672829472) (lf 15906480325) (lf 15906480325)) (lf 141303956054201)) (node (node (lf 10537312403) (lf 8265006130714777223212) (lf 10537312403) (lf 10537312403)) (node (lf 12282405043) (lf 8486484170782192386124) (lf 12282405043) (lf 12282405043)) (node (lf 189122443157588) (lf 138000118644778) (lf 189122443157588) (lf 189122443157588)) (lf 3277089)) (node (node (lf 14832345229) (lf 864790091615698996) (lf 14832345229) (lf 14832345229)) (node (lf 4161232946) (lf 9150593986731289870426) (lf 4161232946) (lf 4161232946)) (node (lf 1035953273856082082) (lf 1103503968992739416) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 1116987274648551468)) (node (node (lf 12148056227) (lf 112162400469046) (lf 12148056227) (lf 12148056227)) (node (lf 55531042086981) (lf 1130494775330652172) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927727) (lf 855775195645329446) (lf 7449927727) (lf 7449927727)) (lf 868363)))) (node (node (node (node (lf 1204357) (lf 1117018059967332363) (lf 1204357) (lf 1204357)) (node (lf 10847144912193109417990) (lf 131953610063926) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125908377182341) (lf 1130491477332590612) (lf 125908377182341) (lf 125908377182341)) (node (lf 974931) (lf 1071961172301643838) (lf 974931) (lf 974931))) (node (node (lf 385055) (lf 136349911810076) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 8486457142587358347328) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 1103478676735262756) (lf 16040845519) (lf 16040845519)) (lf 7449862207)) (node (node (lf 1252030385236402182) (lf 126455380754476) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 1098979476296204436) (lf 8412697198885266473044) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14698569931) (lf 138001461477438) (lf 14698569931) (lf 14698569931)) (lf 3244351)) (node (node (lf 1318945) (lf 125356405981236) (lf 1318945) (lf 1318945)) (node (lf 106115691405471) (lf 1035953265735155812) (lf 106115691405471) (lf 106115691405471)) (node (lf 57731273252903) (lf 999903577189629960) (lf 57731273252903) (lf 57731273252903)) (lf 1116992772206690358))) (node (node (node (lf 2483134469) (lf 9150359765465805717532) (lf 2483134469) (lf 2483134469)) (node (lf 12349391012) (lf 8855473083357955145782) (lf 12349391012) (lf 12349391012)) (node (lf 1663051) (lf 134700107366420) (lf 1663051) (lf 1663051)) (lf 2056403)) (node (node (lf 1140957193) (lf 7084360466799689891884) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446929) (lf 9150566950839874437184) (lf 62126769446929) (lf 62126769446929)) (node (lf 1080987069697327248) (lf 1103475378334548006) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 3252619)) (node (node (lf 118757994446996) (lf 1035922479409578028) (lf 118757994446996) (lf 118757994446996)) (node (lf 9076653869361651925158) (lf 1080980466318524500) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338079) (lf 1130514569895690302) (lf 6510338079) (lf 6510338079)) (lf 3342697)) (node (node (lf 106113677893777) (lf 8486529193584326639668) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362469408) (lf 134701180551176) (lf 4362469408) (lf 4362469408)) (node (lf 66527500755045) (lf 8781316788803793485836) (lf 66527500755045) (lf 66527500755045)) (lf 1026926274868150283))) (node (node (node (lf 1368199) (lf 8264961085922410414108) (lf 1368199) (lf 1368199)) (node (lf 95669055742114) (lf 8265096210403906191418) (lf 95669055742114) (lf 95669055742114)) (node (lf 1679437) (lf 1103489670912180246) (lf 1679437) (lf 1679437)) (lf 7986798647)) (node (node (lf 1220755) (lf 8412535047308448284716) (lf 1220755) (lf 1220755)) (node (lf 12953460881) (lf 8265096220299510841420) (lf 12953460881) (lf 12953460881)) (node (lf 48384216547396) (lf 1103512761730449446) (lf 48384216547396) (lf 48384216547396)) (lf 3244303)) (node (node (lf 119859250970770) (lf 8264979113515059462196) (lf 119859250970770) (lf 119859250970770)) (node (lf 12953526453) (lf 131956697071716) (lf 12953526453) (lf 12953526453)) (node (lf 17248821409) (lf 1103500669249847366) (lf 17248821409) (lf 17248821409)) (lf 1008892084880637963)) (node (node (lf 12013854883) (lf 837769593363054646) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 138003608223752) (lf 13356277955) (lf 13356277955)) (node (lf 15906676941) (lf 7969714097152671875092) (lf 15906676941) (lf 15906676941)) (lf 116557293109332))) (node (node (node (lf 95118293082253) (lf 864776897476165660) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 1026922976736215098) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1130500274231050272) (lf 1695823) (lf 1695823)) (lf 1121531563521802424)) (node (node (lf 117108525670547) (lf 112161729380396) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550856883) (lf 9150593979034708475980) (lf 12550856883) (lf 12550856883)) (node (lf 16711885013) (lf 138001058758704) (lf 16711885013) (lf 16711885013)) (lf 3227941)) (node (node (lf 2214846487) (lf 112162266251316) (lf 2214846487) (lf 2214846487)) (node (lf 12819325107) (lf 9150612001129799385178) (lf 12819325107) (lf 12819325107)) (node (lf 57731139018789) (lf 1103512765488545886) (lf 57731139018789) (lf 57731139018789)) (lf 12080021515)) (node (node (lf 125906229436579) (lf 918834386655871030) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940561512599404548) (lf 134702523580428) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131957436235982) (lf 7231979454286396899370) (lf 131957436235982) (lf 131957436235982)) (lf 16643981323))))) (node (node (node (node (node (lf 286725) (lf 1026943869403299936) (lf 286725) (lf 286725)) (node (lf 15369412773) (lf 8265096208204882935862) (lf 15369412773) (lf 15369412773)) (node (lf 117111747289283) (lf 1103490769752735756) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407076245678) (lf 999903583229689918) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 774704907479523460) (lf 9150503880653881835548) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1062946280693858444) (lf 1116994970223198266) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731143) (lf 1103489671583268896) (lf 7449731143) (lf 7449731143)) (lf 2056429)) (node (node (lf 12147925125) (lf 9150503889449974857772) (lf 12147925125) (lf 12147925125)) (node (lf 6863008549520194945170) (lf 8855473095452583051340) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16711950553) (lf 1130512369932877872) (lf 16711950553) (lf 16711950553)) (lf 3309863)) (node (node (lf 6375858207) (lf 8855355988668131672116) (lf 6375858207) (lf 6375858207)) (node (lf 35738356244535) (lf 9150666044325327929434) (lf 35738356244535) (lf 35738356244535)) (node (lf 130307497435301) (lf 747674506507681800) (lf 130307497435301) (lf 130307497435301)) (lf 98963160465419))) (node (node (node (lf 1597575) (lf 1117024657037197323) (lf 1597575) (lf 1597575)) (node (lf 15503581351) (lf 9150566945342316298294) (lf 15503581351) (lf 15503581351)) (node (lf 1468229558381068294) (lf 1130496974890811412) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 64877763379250)) (node (node (lf 1302673) (lf 8855446047466539712540) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 123158187999296) (lf 11745452199) (lf 11745452199)) (node (lf 1974479) (lf 1103490771363348516) (lf 1974479) (lf 1974479)) (lf 17249018097)) (node (node (lf 10805764245) (lf 981879283881033772) (lf 10805764245) (lf 10805764245)) (node (lf 531454995955236886) (lf 8486511196778003169364) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 14832853149) (lf 138002266783818) (lf 14832853149) (lf 14832853149)) (lf 3211591)) (node (node (lf 10625612834976808796176) (lf 8265123228703135580212) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7084410014100092207262) (lf 1117019159479009382) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 135805726941383) (lf 6124985642184786214924) (lf 135805726941383) (lf 135805726941383)) (lf 102263641948218))) (node (node (node (lf 11074117765) (lf 8264952078723155656732) (lf 11074117765) (lf 11074117765)) (node (lf 58827026571307) (lf 7822284280641524072506) (lf 58827026571307) (lf 58827026571307)) (node (lf 58829979639883) (lf 1130493676490096662) (lf 58829979639883) (lf 58829979639883)) (lf 9224480056518695862450)) (node (node (lf 3288604689) (lf 8412526040109193527340) (lf 3288604689) (lf 3288604689)) (node (lf 106114751783085) (lf 8486529200181396406336) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107586627) (lf 1103486373450989606) (lf 6107586627) (lf 6107586627)) (lf 3211529)) (node (node (lf 14698143901) (lf 7527091336166825705524) (lf 14698143901) (lf 14698143901)) (node (lf 106115288719541) (lf 126458467762266) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610177917086) (lf 138001460822078) (lf 122610177917086) (lf 122610177917086)) (lf 3187075)) (node (node (lf 8265006124671624773776) (lf 8855473082258443518004) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115288670369) (lf 16443179016) (lf 106115288670369) (lf 106115288670369)) (node (lf 1621361844068098150) (lf 8191120057635816423436) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 1026932871938015243))) (node (node (node (lf 145136138895364) (lf 9150404801462079504412) (lf 145136138895364) (lf 145136138895364)) (node (lf 26941055131685) (lf 123157785346106) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167939596) (lf 1130525562327777302) (lf 5167939596) (lf 5167939596)) (lf 2039929)) (node (node (lf 1220629) (lf 7084387488397454164012) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 9150539935839179931724) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 1103486373719425066) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3211543)) (node (node (lf 1946320908) (lf 9150422829054728552500) (lf 1946320908) (lf 1946320908)) (node (lf 1581241) (lf 16107044970) (lf 1581241) (lf 1581241)) (node (lf 6778806339) (lf 1130534361642156102) (lf 6778806339) (lf 6778806339)) (lf 1116978477548142603)) (node (node (lf 29140078338083) (lf 8043645207327418089526) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161600707) (lf 1130484879725854732) (lf 14161600707) (lf 14161600707)) (node (lf 62129856929895) (lf 8191210142822503530532) (lf 62129856929895) (lf 62129856929895)) (lf 14630469643)))) (node (node (node (node (lf 286731) (lf 1080987064931844192) (lf 286731) (lf 286731)) (node (lf 125905692565637) (lf 8855392018564662329398) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369609413) (lf 1130525561656688652) (lf 15369609413) (lf 15369609413)) (node (lf 62129789796400) (lf 122058139566174) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 253969) (lf 8855392004271011168284) (lf 253969) (lf 253969)) (node (lf 4228259887) (lf 8265060184905422045248) (lf 4228259887) (lf 4228259887)) (node (lf 1827023) (lf 1130514567882424352) (lf 1827023) (lf 1827023)) (lf 2105565)) (node (node (lf 117108525670533) (lf 8486457131592242069548) (lf 117108525670533) (lf 117108525670533)) (node (lf 29140413874196) (lf 119860995244116) (lf 29140413874196) (lf 29140413874196)) (node (lf 51683154083914) (lf 1103503966308384816) (lf 51683154083914) (lf 51683154083914)) (lf 3244331)) (node (node (lf 14966595743) (lf 8412670159695316156468) (lf 14966595743) (lf 14966595743)) (node (lf 4362592303) (lf 9150612004428334268512) (lf 4362592303) (lf 4362592303)) (node (lf 9003074083391570215076) (lf 765702099425329160) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 864791188308672523))) (node (node (node (lf 873787397950718084) (lf 7822194192156302082076) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879637157) (lf 8855446061760190873654) (lf 11879637157) (lf 11879637157)) (node (lf 15503777987) (lf 1103486372243030036) (lf 15503777987) (lf 15503777987)) (lf 2007251)) (node (node (lf 1433735) (lf 8855464061865049227292) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 131954281152576) (lf 16040452263) (lf 16040452263)) (node (lf 1679505) (lf 1103500666968145956) (lf 1679505) (lf 1679505)) (lf 17248952513)) (node (node (lf 14563942551) (lf 1008900881645305900) (lf 14563942551) (lf 14563942551)) (node (lf 101717107859607) (lf 8486529211176512684116) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804045) (lf 16443179112) (lf 14832804045) (lf 14832804045)) (lf 3342663)) (node (node (lf 10805829789) (lf 8855419039062914973748) (lf 10805829789) (lf 10805829789)) (node (lf 864796144030826654) (lf 137998104625160) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1108016365720846534) (lf 7010429357724455305228) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1116994970222805003))) (node (node (node (lf 13221798021) (lf 8855247889082935050268) (lf 13221798021) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 8412580091001303466042) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410282221763) (lf 1130496975025029142) (lf 120410282221763) (lf 120410282221763)) (lf 2007221)) (node (node (lf 11879587985) (lf 9150395803058917769260) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607919) (lf 1035933474525855808) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698569923) (lf 1130512369261789222) (lf 14698569923) (lf 14698569923)) (lf 3326217)) (node (node (lf 12550660243) (lf 8412535051706494795828) (lf 12550660243) (lf 12550660243)) (node (lf 12953526455) (lf 125359358771296) (lf 12953526455) (lf 12953526455)) (node (lf 53332622901280) (lf 1103500669115629636) (lf 53332622901280) (lf 53332622901280)) (lf 819740903148535836)) (node (node (lf 2886000675) (lf 9150666023434607001652) (lf 2886000675) (lf 2886000675)) (node (lf 1153027620231119008) (lf 134703328296968) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 60480320979018) (lf 1071957875780075532) (lf 60480320979018) (lf 60480320979018)) (lf 1117004866834595916))) (node (node (node (lf 614411) (lf 837755299711893532) (lf 614411) (lf 614411)) (node (lf 26391299309604) (lf 136351925076026) (lf 26391299309604) (lf 26391299309604)) (node (lf 112713566560397) (lf 1103472079396962336) (lf 112713566560397) (lf 112713566560397)) (lf 8121139288)) (node (node (lf 46732801187861) (lf 7822284272944942678060) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187603) (lf 13691076684) (lf 3557187603) (lf 3557187603)) (node (lf 9003002018649834291348) (lf 1103500667370799146) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3178785)) (node (node (lf 14832378013) (lf 8265006135112823734324) (lf 14832378013) (lf 14832378013)) (node (lf 1531963) (lf 8486511200076538052698) (lf 1531963) (lf 1531963)) (node (lf 15369789603) (lf 134703731245130) (lf 15369789603) (lf 15369789603)) (lf 1035922479140667399)) (node (node (lf 10773132750418740527108) (lf 864791191127326774) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8338874188302428700867) (lf 1103472078054785036) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7449960527) (lf 7305766428382346068006) (lf 7449960527) (lf 7449960527)) (lf 15436144742)))) (node (node (node (node (lf 548899) (lf 125351439925259) (lf 548899) (lf 548899)) (node (lf 56628540203047) (lf 125356540198966) (lf 56628540203047) (lf 56628540203047)) (node (lf 15369543813) (lf 1130534357749841932) (lf 15369543813) (lf 15369543813)) (node (lf 16175194289) (lf 891817186803892286) (lf 16175194289) (lf 16175194289))) (node (node (lf 385035) (lf 126454307012636) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 116561118134336) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 137999447556128) (lf 16040714443) (lf 16040714443)) (lf 1153058959936815324)) (node (node (lf 1237015) (lf 119858310889516) (lf 1237015) (lf 1237015)) (node (lf 1098979476296319124) (lf 14227947604) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510733439179) (lf 1103512762401538096) (lf 121510733439179) (lf 121510733439179)) (lf 3244337)) (node (node (lf 12819095703) (lf 9150539922645040398388) (lf 12819095703) (lf 12819095703)) (node (lf 96111964126363120197550110) (lf 1080987063388291168) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029942616135) (lf 792726996127137800) (lf 61029942616135) (lf 61029942616135)) (lf 1008906378532012039))) (node (node (node (lf 2483101701) (lf 8486276978811053899804) (lf 2483101701) (lf 2483101701)) (node (lf 101166882275492) (lf 8855464076158700388406) (lf 101166882275492) (lf 101166882275492)) (node (lf 1777863) (lf 1103492969312894996) (lf 1777863) (lf 1777863)) (lf 2023635)) (node (node (lf 1695919) (lf 1116978477548781596) (lf 1695919) (lf 1695919)) (node (lf 35737416605713) (lf 8486484164185122619456) (lf 35737416605713) (lf 35737416605713)) (node (lf 1974497) (lf 137999715991588) (lf 1974497) (lf 1974497)) (lf 3187075)) (node (node (lf 14564139157) (lf 1026915280154820652) (lf 14564139157) (lf 14564139157)) (node (lf 135802505322663) (lf 1035944469642133588) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826911) (lf 1103489673596534846) (lf 1826911) (lf 1826911)) (lf 3211625)) (node (node (lf 10805813393) (lf 1008905279691817012) (lf 10805813393) (lf 10805813393)) (node (lf 4362584112) (lf 137998775795720) (lf 4362584112) (lf 4362584112)) (node (lf 1108016365720617126) (lf 7969660049559096819724) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 981890277923356683))) (node (node (node (lf 319495) (lf 7527091322972686172188) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 8265060181606887161914) (lf 102815948431523) (lf 102815948431523)) (node (lf 119860593524939) (lf 138001058545686) (lf 119860593524939) (lf 119860593524939)) (lf 8121147447)) (node (node (lf 1543675923) (lf 100067101294636) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766673) (lf 1116998268758081600) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972369429) (lf 1130525563401519142) (lf 48933972369429) (lf 48933972369429)) (lf 3260685)) (node (node (lf 119857371906194) (lf 9150404814656219037748) (lf 119857371906194) (lf 119857371906194)) (node (lf 16711622839) (lf 136354475212896) (lf 16711622839) (lf 16711622839)) (node (lf 15101321377) (lf 1103512763743715396) (lf 15101321377) (lf 15101321377)) (lf 10470088732)) (node (node (lf 12013838499) (lf 8264979114614571089974) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 138002265882632) (lf 4765294659) (lf 4765294659)) (node (lf 16175177957) (lf 8781505939988143390732) (lf 16175177957) (lf 16175177957)) (lf 1008922871206674439))) (node (node (node (lf 80999653353768227677749252) (lf 105563585773596) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 8486511182484352008250) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758931085) (lf 1103475377931894816) (lf 13758931085) (lf 13758931085)) (lf 1153058410315284696)) (node (node (lf 12147925139) (lf 8412580083304722071596) (lf 12147925139) (lf 12147925139)) (node (lf 12550840499) (lf 981896876067078220) (lf 12550840499) (lf 12550840499)) (node (lf 15101272277) (lf 1103512761998884906) (lf 15101272277) (lf 15101272277)) (lf 3293473)) (node (node (lf 88521223348365) (lf 8855301945472603127860) (lf 88521223348365) (lf 88521223348365)) (node (lf 4161232938) (lf 8486529214475047567450) (lf 4161232938) (lf 4161232938)) (node (lf 1876069) (lf 134704670769240) (lf 1876069) (lf 1876069)) (lf 1116987273641295883)) (node (node (lf 15369281699) (lf 8265060179407863906358) (lf 15369281699) (lf 15369281699)) (node (lf 55530505150469) (lf 1130496974353940492) (lf 55530505150469) (lf 55530505150469)) (node (lf 110620845065368920025317422) (lf 8781505954281794551846) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 16107233392)))) (node (node (node (node (lf 1335429) (lf 131950455947370) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 136351656640566) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 1103472078591655956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 974899) (lf 8781650096957661364312) (lf 974899) (lf 974899))) (node (node (lf 647199) (lf 8412697168098940895260) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 954868681233039424) (lf 11879702699) (lf 11879702699)) (node (lf 1695949) (lf 1130500274499485732) (lf 1695949) (lf 1695949)) (lf 7919747166)) (node (node (lf 10256632915856606773254) (lf 11543593004) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1499191) (lf 8486484175180238897236) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 134703329247300) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3309887)) (node (node (lf 35736342749213) (lf 126455917625396) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691372719) (lf 9150621013826612281444) (lf 106115691372719) (lf 106115691372719)) (node (lf 61029808136231) (lf 1071961172301299720) (lf 61029808136231) (lf 61029808136231)) (lf 864793387331960843))) (node (node (node (lf 4630618117) (lf 6715425576528734748700) (lf 4630618117) (lf 4630618117)) (node (lf 12349472934) (lf 9150620988537844842550) (lf 12349472934) (lf 12349472934)) (node (lf 50033081294923) (lf 137998642249748) (lf 50033081294923) (lf 50033081294923)) (lf 2056371)) (node (node (lf 2214731789) (lf 7527082324569524437036) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 8412724209487914467392) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728595) (lf 1130496976098770982) (lf 1728595) (lf 1728595)) (lf 3285391)) (node (node (lf 118759605059732) (lf 9150620983040286703660) (lf 118759605059732) (lf 118759605059732)) (node (lf 9076653869361651925142) (lf 1117009263874359380) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160269373646) (lf 1103500668712976446) (lf 123160269373646) (lf 123160269373646)) (lf 3285391)) (node (node (lf 123705863938193) (lf 1026919678201331764) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691389105) (lf 134701314785288) (lf 106115691389105) (lf 106115691389105)) (node (lf 66528037642343) (lf 7453205258689818394636) (lf 66528037642343) (lf 66528037642343)) (lf 105560230330379))) (node (node (node (lf 1630343) (lf 8412535038512355262492) (lf 1630343) (lf 1630343)) (node (lf 102266259734699) (lf 8412670162993851039802) (lf 102266259734699) (lf 102266259734699)) (node (lf 42336231399437) (lf 1103490770423824406) (lf 42336231399437) (lf 42336231399437)) (lf 16712130791)) (node (node (lf 1237139) (lf 8486322023603420708908) (lf 1237139) (lf 1237139)) (node (lf 16174817457) (lf 8412670172889455689804) (lf 16174817457) (lf 16174817457)) (node (lf 48384216547348) (lf 1130534359494672422) (lf 48384216547348) (lf 48384216547348)) (lf 3260687)) (node (node (lf 1286173) (lf 8412553066105004310580) (lf 1286173) (lf 1286173)) (node (lf 136902151184565) (lf 136354743648356) (lf 136902151184565) (lf 136902151184565)) (node (lf 9445746397716005191840) (lf 1103503967784779846) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 1026906483658555403)) (node (node (lf 12013887651) (lf 9150422830154240180278) (lf 12013887651) (lf 12013887651)) (node (lf 13624713411) (lf 16442523656) (lf 13624713411) (lf 13624713411)) (node (lf 15906676909) (lf 855785094336987158) (lf 15906676909) (lf 15906676909)) (lf 1080980466318344203))) (node (node (node (lf 95118293049477) (lf 9150449837458353291292) (lf 95118293049477) (lf 95118293049477)) (node (lf 792728653582860428) (lf 9150611983537613340730) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 134702523744288) (lf 5302214727) (lf 5302214727)) (lf 1153058410180837560)) (node (node (lf 117110136283283) (lf 8265060173910305767468) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388643) (lf 8486529206778466173004) (lf 12282388643) (lf 12282388643)) (node (lf 1777877) (lf 1103486374122078256) (lf 1777877) (lf 1777877)) (lf 3162407)) (node (node (lf 4228128799) (lf 8265060178308352278580) (lf 4228128799) (lf 4228128799)) (node (lf 12819325099) (lf 1035947768177016922) (lf 12819325099) (lf 12819325099)) (node (lf 57181383442500) (lf 1130534363252768862) (lf 57181383442500) (lf 57181383442500)) (lf 1008905281637974068)) (node (node (lf 12148121765) (lf 8855355989767643299894) (lf 12148121765) (lf 12148121765)) (node (lf 11953940565911115702276) (lf 138001058463756) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 131957436235950) (lf 7305766430581369323562) (lf 131957436235950) (lf 131957436235950)) (lf 1008926172358901850))))))
set_option maxRecDepth 524288 in
private def p29751 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2747278d349d3f164c2154e4f8d060efc19583a8813b0eac65d8cdf0396015c08f82650d0e1a0c756808f013a05ec74f8c991d8e346414082a907620eb418f83b31c9d3ab61d58cbb19be072c02b8ed51da2047c3418ed31a320a8c13c8cf900da0a4c76b8ead07620eb418f83bf04321c0c3a28e8b0dba02e423e80a29d5b047c76a827919f20a4c03680570d06066c6bf8e8f01461b7435e87031d420c7c7564ed79da634647638c9901862f8a756cead07513b4e1d5811f0d0e1a0c15982811d030aa476943ab9daa047c132868304f609f467c8d1900da0a2c1d5817b0336065c0c68d7f18da32647478055018e028c36e86bd0e063a0466f8e991d773a841d9831f07513a061d5817b1daa047c13d8cf900da09f468c828b033635fc747819718da01540c68c99018e028c36c86b70e26099415f868307663a041d443ab8756057c75c4eaf9d5e1bfa1d5ced50756326475bc16d1d713106030803518810eae5f18ed5023e3b5c1568cdf04fa346434183ab07520ecc75d43ab9daa047c13e8d1904f633e40e7828b063e3adc1d54e4f857e393c10c4ed98e8e1bfa76bc19d1daa047c13e86850d060ec41d6834f07a53b560c9811f1d9e0a8c3418ead07593b4e13180291d793b3e343868305060a1c1548ece9da3047c3438683014e02a41d682d7019a0a0c1438ecf83aa098a766c18d0d061a042a3853f016e07041d64ecb8e8e1c92764c7490db53b1e0c6868305463b161e183ac823f047c69a4ec38dde06a275cc6830d020562745c63f0c66016c02e83411d15047e7518cf90d063ae475f8c99023e34641df83a9063e0cb41958c6d19be01540e78293046a086465d8be30dfe00dc06186b70d8a018275fc683031a0f041d6411f9d4633e408f8267197609a460b80471d721a0c3408c9917c63afc0af8087014e056275fc1931d7d3b0605186dd0d7a1ba408d4ebf8d060ec41d6832b07663aec66f4ebd83263a1a75cc11f1d4633e434180a9055a0a8c66f8d1904ce09a465d8c17008e021c0af8eb907520ecc1e08c9917c63aee0638e9f00ae069c37986bd0d9201a275cc0a91d4633e408f82a31a32099c65d8269182e011c04382ad19be073c144831f065a31b45f18eb702da326275bc05704321bfc35b86c5018a3a7c75b800500c13ade02b811904323ad6375873f0e093ace08c80611d631b94757c7470d893ab61df8d349d37123c05c411f823e3a0e0c98e9c8d7f11b422b411f83261a0c340811f1afe1afc1d680b70a8d1afe08f8d7f18da01540c98e9b0d020ecc74180b705120a8c1548d1919f201b435f8e3d19313a0e0c986831d5d047e636805503263a6c34186811d1e3a0c037815d1d46035467c811f07663ab4757c3b1069e34d2756c6810d06056474d80b705120a8c68c86bf1d323264060816d182d047e02a868307520eb418f8289055a047c66f8eab8dda073c10c8ea98d861c1a741ce831236247c753c5650b9d3a9638380a30d861b8274ec6830d023a72751c6830552097a74dce9f193205ec04a808f0d061a040ac816b02be05b46208c17007601dc36986bb0e2a3a7c64c817b013a023c3418e9b075a0ecc1e182bf1a313a7e0bd86830d0205f474f4ea1839e086274dc17b0d0202dc7508e938a8e35fa1d5c3ab18d93a0e34186811d060ea474980b3016e0a2415682a30552337c68c8cf900ae01b474d8ea11afe150c341868102b205740e080df193205f46364ea18d061a040c28e9f98da3a7606f815c9d370ecc34086bf193238f46bf8e8f1d3203145f14e99857e3a5e05187131d2b1d1c36c46bf8d061a0406382bf0e261c6435b86bf0db21bd40518e8f1afe150c2a481ab02be0562749ce830d063a460c983b09d1f1a0424284811ace394c6b94e8b8d0602b405783b09d073a0c34286330c560d5c33c4e83870a3a0c31d862b0d0e1624340892b1286103c2028e8a9d1b19643504e8b920e11642228d729d13081c7284e878d061a040ae44998932151a742c6530cd93a0e32986a09d030cac69a43ab865a34d21d4c3ab01660ea273fc6830562181c05a83ac9cfb1a1c342839f05be39ee30c84910c0d39e6326840d0a5e139a73bc6530d4539be3278e6e9ceb12ec05c4e7385660eda738c0d1038d39be17a83169cdb192435386788cef192435386769cd719241ac867c9cd3075c0174e678206192417b8365062d39960d183b89cc7196c3514e618c9a0bdc08583169cbf19241b4867a9cbb192433b42e385c60b3c05c4e5b8c7618b471b425b8552096a72cc2a704b9395e32585890d2a139a72ac65b071a0c8a729c49307ca116a728c64f06b60c52583ce51160e16ec2e08b08960f2c342de8b069ca32c1458185bf15fd19fe354867e8003001c000828d04360b04727c6ff0e8e1c4a726c72b1c971cfc3754e4985ee0c520ecc0b1005d075e0eb81d90c8d391e24e80b89c8b1aac33f4e438cbe19f2720c0a5015a071a71fc6490cfd157605981c68ab315742ac86969c77193c10385908a830f7c71d453f8a8202d429f4e3d831e155c24785429c7711a424584529c7308440fe802e9c6f14cc34b4e35888a143a295c52b0d2d38ce22285149c6316ac7114e2f894a12e405c4e2d96aa13cc58c4e2b8cae19ba714c4cb099a00ba713c66f0c3e0c2a712c2f1070e0dca711c1db054e08b2710c2b904dd) (ReplayFast.packedGroup 6 0xeae0c9868507562fec1588eb718ae0f4a78dc2f107260dd278bc2eb06e939f62608626992f325c73e82b3047d3c3e31d86330b6a181a775c491017139fe145828d197d39f6159800b05621a143418e7f07a606341d882291cfa17fa73fc683075208a473f4bd380aa3bac1458e9717a601a45ee4eeb80aa01a45e04bd3890a12045e98eeb1ab53316242848119893be606e8ebc98af1a0c62b4ef785d60c2a741c7470e152fc67418bf117ed3bae35d803300c13b8e3408ced1ca633aa76ec68108ae1aec22e803300f13b3e3a287029d7704646274ea3818a03045d74e8384da09a464d4e818de633d63a286c8999f015c78c4cc599a2394c66746bd80aa3b72005ce8301361a0464b8ef91e2a02dc35e8c970016349a62bc3ad069e0ec2609c2a91813064c1d64bff816a116a5d2c0b507611af622d802b1d791aee3408e5308ae11b460446b7818e03145dd400b8756026c04e8cc5001633d42e586b7018e1aec1e08bfe8d771adc6628cf5039e02742e5805700de0eac14886870d0a1a0c1d4831f1d421c0435d870d04a20adc15d861915a91ade04e8cf50b96315c0058cc5090601bc1d5829101361af40bd817d0d6e09a45ff83c10d0e1a1431d86330c3216c474082b9174a166475b8c129d032b3c2f58ee28d6f073c02b868304a21c2c38686b70d761c4c3808ebb057d325e34183671e2d2ffe34386850c7618cc30c85b117fe325a35ec05705221a0c05186d90dba1adc35e87130e0634547878ea099eb315c662809d090601bc1d582911d023a8c7678eeb18f22f0402b817d01461b7435e87030db21adc3628061000e33d42cc821a9dd7002c34183c11e2d3b3e75180c517813a0662b8cc500ae0274241806f07560a441328ecf1d0233d45e0860b018a3a5c0bd817d1d6e31e2740c6831d01315e662809d1d060eac04d868318ae3a046274c578b96315a66dc70d18d73bac1604c578d0e1a1431d86330c3216c46358bff8c1616645d2400b9d06315c04d8e831df23c5405b818d0d0618cc31f83410752002c0c286811dee34b2005c09b1d063be478a82a90d0618cc31f834107520ecc0c6809d09060eac672800b1d6e2ffa5f8c26717e1331604d8cdb19893c6601a80609def3bdc75c4cdb813a026c1d583851e3231d41e086870d0a18ec31986190b62336c30583b91dc53c6604e809b07563a0c6258055090601bc1488683018e05f405186d90d6e1c4c66d860b05860ecc78bc35507513c56341863f0c66063475f834107613c4e668859f1ab53c463a486d29d2f3a5c1604f0f863e0ea41d985eb05853c3602380869e1701b402b81cf1a2a094438087490e193b7e76f87029e13015c68a4f078db21d1c3684f058d0617a454046bf89161afa781c483090e356a361c6ff0e0e1adc36186c50e5a3b5a780c6dd01453bfe05186d90dba1adc35e86c50e523b5e76b80649dfb1d143944efb8392098a68ac1cf04351afe34086be875734541d58193178a030c38a4edb9db61c1277cc6850d0618fc319834107a60ea2766c3db085534560c983ab0136330c04e8ef91d9a345277cc68300da338474382a91de700a41314d159a620a6c02b868301461b7435e87031de60c7c1d882a919c2073c68a4ef380ae1a0c10c8ea10392338476ac2a904c53b3677987159d6e31f21d5c09d1a62026c661829b00ae1a0c3408ecf17f63a8c0358ce107560ea47668ed50e2a028c1d880b71de631f474e8c53030a3ae46888ef78382150a779c17d1d3a314a76ac1cf0536015c36e86bd0e06345610d85991a293b361d5868307522fec05f8c7d078233f21d5c09b19863b3c7518ce1039e2fec04e8d310536015c18f82190e061af436e83ab0e2b01ac0bd818d014602fc63e43ab99863b3c7518ce1039e0a6c02b831f04321c0c35e86dd17f601ac69883ab014602fc38a8c7c9a631a0424184871a16394c683471597f601ac3408e3d1a22122405180bd17890eae74e817b18a605f40c28eb918fa3b34688409b813a1a0c1568ed51de6026c0bd83ad07620d3c67e868507a60ecc0bd808f052e01b402e8bff04d20afc38987150d6e1aec38586d301a202e475c816b0916057c03b8007007609442e58c38813702747798ed51d9e3a8c156805d0d06026c0c68ebf075a0ec419a8cfd17fe0ecc005847d01a202e204dc2ad0d0a1a0c04d83d307520eb419a819b19fa0a5c0368bff04d203046968c570912015405186d90d6e1c4c160860b1a61026e14b806d1d9e3a8c156868304620cac1d483b10766066c0cb809b0756002c5f68beb17e23ab45d743ab98fa327c5e28ead18a5002e03682690182002a04dc6810136120c244848707563bd67298d609de73b547678ea3055a1a0c672832b1d213bc637481189ddf018400281189ddb01dc15f86d31dd71d2438a4ee9891602e2773cee101453b7676e80a29dcb1d143744ee395aa17b45684ee18dd23b7e3a286dc9dbb1b7c76dce4b02311c6e361871a9daf0024212400b85221a0415f8e990e26002c02a80590d6e313c630870b1ca609442e58c629dab0ab4342868303260eb41d8832b1d6e0f4a769c5ed11913b463a386e49d5b015401b80c31d2b01840518e4f9d2a1b121d5c29700da342c6568c8f1ada099c06384891d31047e3418eac813b1a1c341811f075602741568e4f05023ab60ed82629c9f)) (q (ReplayFast.packedGroup 6 0x1b40358c4f04be2faa601c681090212146318e5318c1025e0c481930166014c340868306423c8c64280c300c21b1436387470e921b6437286d31dba025c14682931a0233a4179825f04c60994601802900ee3c960af815a9dbb064c0bd80531dba30c406b811a9dbb064c0c48c85018606546a1817b016a014c34086831e420374601815b00d6057c0518481090a3b7469e4f1d9a020c846294ec98d060a8c748472f8032028c76486b88e231cd438842798e421cba12fc68304f2097a783cf0701450eae06180bd18ea0eac5fa4f0d81ae1b8c6254f0b880a38e274ece81034d39ee02980bd00ee018c727ccf50da9351e3418d1d832633f615183ac96ef2ddc2228afe849f01b41274cb78d121a04341801d0096011c0ad8c9f82ba06240bc4c6b87120eda62bc6830f4d2b56371863f0c6604ec77c833e959f014c061817d034e046477286f2950313c42af427d819609f478647a783b60a9c13147a58e22006439a86c08e1b1b8c05a81950c06319c385c69d18d91b8672780628d93185c301463d8dc2028a129c6e318b5047e175830c81e71a0434180f304a61e94371863d1a02316c02a86c9190a031c0be870d016602d40ca8d430f4e33a4131811f005a332422d828d1a7a01bc2408e970c12180c3858d4a8f4f031c036828b0f4e352c30186070c12164c74b8f0b090a33242d58d3a8f4f12243d3470d8dc618f462d86c9190a05f402a8d010d121a04341815d02b200a4011802b01ba05e45678ce90e1a2a046a587a708fa120c22d8d3c8f4f0a2c03680c70f4d2a0624880cd01711c366808ce9051601b40638681016e116c69e8a81055e332478581cf0b2609442fe870d0c1231aa540cd0119d20a2c03680c71502352a567c6e318b605f406380550d021a0c1798263010a02dc14482ab08ae352c69e806f1503120c3d3ce970e17182c6a346c98c7a1b8c62d80551a021a04341818902ba056475b8029005603740af8c03186201ac060803b00ee1b4c36887490e8e1b6c38586c904c602dc14482ab08b6352c69e8483014638f40c28d428d93300c0358d0119d20a2c12881cf039a332465182311a3918f637186850c7a2a0431f86330d0e0d1419f8225023e08c41a7828111d118f631f86330d0e0ecc47486c9068a0cfc112811f0c791b261d986830f4e1b22540cbf10d062a02474c68311d20e2447c4a818f4e294a49ec35506791e961298c968c7b08c4140425381e618fc319868304a63c7c3718cb70326315c1d6834105a20b7c11489410bfe3c7449e425384a618fc31986e30f4a08cc1a2863d0f4e0b441c988e08f4f0e4c1c489ee8c7b1e941598d47076e18ec31582350d0e162c3d382330c6623e456482d5058a2b542dd863d159d1e9e168836905be250449b85c112851e9637182530c7e18cc19f87a505a21e9c47047a58c7e18cc19f82530f4a27bc3d3c3931a391e9612983891a39094e31f86330d0623a416a82d1058a294c12986e30f4a0cfc79247a58d062a14315863f0c7618cc3438233046a0d142c589dd14fa0e346a385bb150218f62d885b50936180a129c683181103ce31f86330d0603cc129863d1e3e1b8c65b819318ae0eb41a082df04522a1454085ff1e3918f612980f30c791b261c689dc8c7b18fc31986830dc618f419f89dd0d9233f452946c98d061e9c3408a730d0a0f3c16582dd0312056405c81c114f214e42478d2c8c7b1b8c159862b0c7e18ec31986870d0608cc11a83450b16277453e83c714a60da41ad82df150e258c31e8a84878f0e341db425381e618ac31f863b0c661a1c3418c970dc63c9c1298d01078e294c1c689dd068a0d241188963193e162c0f68a7c878f09941798ce10dc6314c6808f270d0a1a0c1a783d113ba06241e383210462330a129cf270d06094c1b38a5284a73c9c371863f0c661a14343868305722a14129838d13ba0d1411482251cf5094e15b82b504ca0bcc34187a90f4a33a474e8cc9039e094c5e6870f1e461d1436480609e4f1b8c31f86330d0a1a0c1e6833f14a63c964ee8cfd871a347264bcf1f0326325c62b8cfc9d3b08c41198ca304ce3402179c68305e532de3418f1f1d212fc61b383cc85e7098412f802901663a1a079c2f301e51bfe06e815c85e70e4c179463d83da170465b43c784860f1c75b8bf117f609ac64f42f38dc60e1431f863307120bcc31e8231068a1bfa31ec6e30d0218fc31986850d060cfc4f783cf031206e40ac42f38dc61a2431586810c7e18cc34286830c7a0bcc19f8a2313de0f3c0ce818902ba056406e81c1145a14e4288854f098213c42748a0c85e71b8c17986ff86ce27ba1d5c1891d6d0bce315863f0c7618cc3438345069e0d5c1148ad70b162b3c3298ac9048b16f433640f386ea0ddc17982f105d6091407983ab179903ce1d586ff190a062475b8c03017a03ca37fc0c301e51b8e0c88e9c81e73c8c029826500c21b1436387470e921bfc3718ea1199203cc601826b04d2328c1178d0081e71a043418f21186203cc0af815902b6029c00e80869e431a043418f209e471a043418033006a300c6188f2181ba05c40ad43ab9e3e1a24340868303263be40ac8c9718ae0eb41d5807102f23b1c67e4f1f85620a8c00543ab83263a7477c862b0c7e18cc34183ab05be0b2c1df83b1062e0d0411489cb0bfe271478ec5eb0139) (ReplayFast.packedGroup 6 0x109e340868313ce0e4c525424780a6091a1d5ccf50e2d097e061806980a601a2123c03700c10266061828d1ddd025e0bd80b501661a043418193032a062404b86e50132091c1d58cc919ae31d435d870b197e0bcc1318265005200b40ad845b02be33440378427076a330c792825f0e7e2fd436b8076884f1aec1d581a7159e1bd4786873f18461b5c790807717e9091e05a80b30d02315c21386bf048e120424484851d1e181c30185ab1ab612b422b46bf80da01ac0378bf70d7e33b2123cc5701321b940c4819302f6014c1238ce918f2030c5e980a30dba1c943a280051de12f4e62b80b501660a741478cf90d923382392c18918ae31e406186e0848f1c9404c86e5032605ec0298247000a3c8c08c82951dcd091e39280990dca05ec02986810d06091c0ad80d51d651c960c480c30d6e02f43928c7c848f06241238f310326091c3c7817b0f3f014c74a478f852a0a2c6804247832605ec05a80b300a6091c39286e101460a5414b86c91a951b8602986e08e4b03cc0c480b50166030c5f686bf0f1e323a123c15f01e605ec02980bd0e4a091c74a4725817a0264372817b00a601dc36a87450dd20472213cc5701321b940c48195032605ec0298d43192633c4061806d052a109c05186d90dba1d1c3a286ef0dd21e7c1da8d2d04663442213cc57032a33c403680b501661a043418bd31ada394c22d8d6100560f7c243815b1aa635fc0af80390d7e180c60786171cf609a468840998dca025c0c48195032605ec05a80b3015a014c340831f0132335c6a18c9318ae030c6788d2d00da0a541188cb3006e3ab403086c50e8e1c945e98d6d1ca6116c6b0802d07aa08b42c9842697a702d4059847f090635846bf86f18b56181a1c5c5cb1ad9026604b8189032605ec05a80b300a61a0434180990756332463a84250d761c2c65f82f304c60994014802d02b6116c0af8cd100de0e2c3a486d300ee2fd412f8cc3076a0a3c74c438b8db61bc4051838b034d1c2e04b86bb084a064c66483ab02f6014c03682951d291aee019803517ea3c8461144258d02331204cc0b501661a043418c57084a02642408489090a3a3c77186070c0616ac6ad845b0d76185c01580331a0e056c134815f1cf510960c4819300a6109439287470d8a1c2c01b8bd3183a32125e9c70b006e109439287470d8a315c0c4805317a631e460ec0c300c1300e14e8cf897a7109439487450dba06240bd805300da0a5462d80a301861adc1198c7c8f1f172c795470b884a1ca43a286dd0312064c0bd80530e1608c460e8ca318e201b414a8c028e17109439487450dba315c0c4819302f63394385806d18b6328a385c1930dca315c67284250e561cfc37587290e8a1b7439287470d8a1b4418f80f3031206540bd80b5016602b40e9822d045e1c2c693806f0b961e3c30185ab0c12316c6428edd1a02030c1238bd298b7014c14a8c811807030c051470d876a0b0a385c6870c5632dc0c480b50d121a0431d868308ae116c35f846900560a0c2c4815b0426040c0bc4425863e02d405980ad00a61a043858c030e1a074c118822d1a4e164c729845b1a460f54212470d816a014c3408cad1ca6116c3868ca8983b315c67282311935300e0298193063e1c2c60e8c57016a1a046018ced1dc61c3422d4c1d816a02cc05686811a7a394c22d8d3b005a0f5474f822c980701b438586e5031205ec05a80530d020a547568c8f1ca6116c645870d87aa108a385cc570dca03cc0c4819302f601bc38585cb19d231e414e8ce504623ab464d470b863e014c385870d0b263b343c785ab195208c4691478f997608c469a470d816a02cc056822d0c0e074c65d470b80de315c3728189032605ec05a80b30e1a181c0378c5700a6164c76685ab1a76322c3858cea8e1b352c64c8cf90e170a5475646e58dc606546338c030326316c04b8c4b18ae313c14a8189188a030c0bd805300da028c36e87450e521b643a386c50e1602d405980530c0e16ac2c98ed718c1025e0c4819503261b8c0bd80b300a6025c3728c4518b6319c061829918061c3479380a30dba1d1438180b30d063a8410c8efb189d1c3637181930dca316c14c8189188a030c04b863f0c6608541a280530d0a0f4462983b50f1e1c32372c189183a1b94798c0c30d6e31f2372c09702f61b94796c2991ddf014c76d87350e0e086400980071d65307604b819502f602cc02986830dca0a6460e8f2d1db61cd43838ea104323bec6784edb80a61b343768eee983b1b9414c8097031205ec0598053018602f45f68f2104be307463c80d71db63a82796c6e50532025c0bd80b50166014c796873f0dbe1c1410c821d001e164c05186071e5f12247474f2d812e3c9276fcedf04393cae3648c988dcb025c0c9818902f6014c7918c850186018436287470dca0472794c6810d060e244ea4f258dd605ec029811c8f3f05ec02986810d0604640d380d51e49025e04b818903261b8c02986850d06311462d80c305323ca41e88f1d076a1c341c9879e8e1b1b8c0c48c450326316c1da819518ce300c0bd80b301461b643a38713058618243864f298dc63ca45f58033032a319c601819318b60a640c48c45018605ec02980b31e4e3a52794c6e3032a319c601819318b60a640c48c45018605ec02980b31e4e028c36c87470d8a3c8478c8c189e4f))) (q (q (ReplayFast.packedGroup 6 0x1b8c76b8425053a315c3408683012e057406e838b0e2a300c0298421187233b401a806d0dc2028c23e8f2f0a8e35b2210c425053a315c3408683012e057406e838b0e2a300c029806f0842028c23e848109063a4a210c0f318ae014c36c87470d8a10842e58f19184d108636c87470d8a014c620429d8842025c34086e3053a060c745849918c10a761c58425053a1c543718c8f084a0a741c586e30c7e18cc1a280f30d12090c35d8d190902120c2238d308d770bcc03786810d06025c0ae80d50e2a1b8c02980a30db21b743a387450d8a1ba475d86eb0da21aec03046d180de014c05186dd0e8a1c0c36c87470e261b4413280f305823a642f386d70e4a0874222800703960c8403d8c4704f62faa375c05318a6326466146898d021a0c04b815d01aa1b8c3758c78884310941c580f30d12315c37187151dae300c2104707876a069a210c6810d06025c0ae80d50dc6108460780f300a61c1c03780a30dba1d143748c711d7e31b2383c05319da318c0368ec08d131a24745848f17f51a261c58425053a1a04341809702ba035401486e30e2a1a242a38425053a0e2c37187150d021a0c04b815d01aa1084607805317da028c36e87450dd2312c212838b053a1b8c5f686810d06025c0ae80d50e2a1084607870714960bcc1328bd297db18cc210863b0b7201bc6b98f130fe12f4e21086330c7616e40298d2d1d323a5c2cf8f05070e349a525cd0b1e3a314c03786bc8e0f1c542108c0f00a62fb460e8c1700da2f4a344c683016e098c74f4425812e1a043418491084a01741578eb902ba02e406e8688884b12445fd8491012e1a042a3838b0922025c75c87150d021a0c0ae802301ba33e41558cb300a61c1c65f86bb19ae01b42128e948e0f0e2c2488a4b0dc6025c75c87150d021a0c0ae802301ba33e4155802b1966313c66884331832073c03680530b2631d468a84810e0e319c39a83211db533e604b8ce18d1202e2668ccb718c11a263448cd0989f32dc6274cdf8a1a189a525c491012e1a2434086831d72057401180dd14960abc05c8cd181a203340bc4a4b89221b8c5fd838b0e2a32cc52582ab17da323e6688c19996e318a5fdc0970d02151c7454715812e030c062871517f52fb61ed847f00de32cc3408683012e057406a86e300a6028c36c86db0dba1d1c3a487450d8a1ae4374870317da3064625c11b189530663408683012e057406e80d50dc6014c0e78019006a30641908ea097db1a04341809702ba03746138ccf197d292e2108f0e8f1f1e3c5f68ce0871703cc04b86810d061b241c5809d02ba00ac52585cb18fb328c69e4a4b87163a3c14f8ce88717025c63e838b0542323a1c5c38b0d920a7463e80970d02323c2a38a4a98f3014c6368cf919be060c1908eab1d75292e14f8e8b182e292c375c6810d06025c0ae80d50dc603cc029806f0906172c65f8c4f06420464375873f0dbe028c06180bd18f23adc5fb4c179d161a04341809702ba0354371805319f235fc75d806d1e5e1bac39f86df182e028a1c5cc7d012e1a042a38c7d012e1a041c5845b00563a1a1c5c6c908420a7463e80f3012e303c647829f183a01b41c58d2d8d021a0c04b815d01aa1b8c7458c6d19be0c8435e8c17818602f460b4c8f8d121a043418eac98fb03cc04b80b7191e315c7598c7d1a593ace05b80b10d921b8c3408683012e05740148eb30c7618cc21085ae9ab701b435e4ceb989e2b3c63c4c8f891e323a63ecceb0b9631f42468d5a991f02dc04b8c7d1d161b2414e80b701e6025c34086830dc6057401480d504c63a7c06180bd183a305c2e58c8f1d6e3032525c69d14953a7e23e80f300a63a7c03680a30dba1d143748ebb0b96334464c8c629d77014c6368c9919bd3a7e23e80b700a63a7c65f8c4f00de0c840518ee11d753b5e0c18c6d18c63afe2e58c4e99330c8408c4c1799323adc60b4eb38c7e18cc1168233067d3ab675c815d0046037405c80cb019e05e2752cecb0d891b2624886c89d1f025c34086831d1e33a274fc0970d021a0c6768e8f9de60572745c183030e1b8c6334cc58562124475f8cc49cff151c6a14427876a109a525c681149534c6340863f0c661a1404e8cf91afe315c71e83d119320ed449e84269a3334c468c4d678922180a6b0c0051aa7014c0304d4b8d8a01a269ace7f0526330a696c491091a359a675c48d19d5316e1ed8c5a9a4f3b7c0514d2385263a82688c0d31a0d1b2615286c88e4f1c9c398c7490e61341e14f80b899e3014c032c0a30db21d1c3628065000e1c9216dc2db01711ca63408c8480c7028c36c86dd0e8e1d14362872900c6108a642ce3d19093396340845a998b3a2c05c4cbb80ba0a8405c46f1855e1bc263ac05318e92f4e7898bd2996f0c847774cb3851e0a646614cad893a151a654c3210d7931f6340848b01a631f422d4ca38916116a04ec09d1a95326e019807a991733d43874c23818a11fc6114bfb818a02f45fd4c81818a12142ce8c2298fb009c05c4c758b261c92031c00900c50e2e34e838a983b307467c4c7180a6046a62dc5cb0891300e14a8c029847014c77f4c1d8d3a33c2607cf031ace11fc6b94bf58db2028a5f6c78f051e33a25e9c1cf0e490a765e9829b053a33225e9ccdf0532352a525cef51ad91c96752821a8e170c8479646e5871a274a36bc38d1e51) (ReplayFast.packedGroup 6 0x81c18a4ceb870a0ee2674c5c10cd53386175837899bf13f433b4cdb83aa097266bc06f00d6118a668c06f00da32fa667c35b06393326328866e998b01ac661c1a302c932fe2b285d49967130428a4cad85520dfc7484c9b80ae1cb477e8ea91e02003c10d4c99809202225fac0d117e9324e1ed8c6c991f063c0688e9a9917015439f8e4d02310e5e14783b5072d321601c8c81818a354a63ec28f076a31e631e8371072d31d6060845f007e01ea638c52d02f131b62158c679d4a354a631c2a50c2e3186248860098b7064406f815498af178423d4c53815602a43014c4f8dc619fc0e34c4b876a05fc0304c4786aa0492622c18306420462620c0dd031205ac0aa4c3982aa0564072851e9497099c0e68a4a8b4f123c2a245a18b42169c3234c318a621a5a613c2a305c9308e1f483e70c8d0f2623a83c8983b16740338c199d5e086a60bceb502310f261e48696981f0bd418a4c0380b6065c05c4bfb9aa6393c03c46d780b61b5a5e6c0bd17992fd62ab81c697db0e7405c4beb8546066c2104bd383362f4a5f1c3d708452f7606d81248d0f065c02d8686976f12745db4bd7851a166430585f697a70ac47234bcd8066354a5e4c2eb06e52f1605480a707592f06178837497771ccc7614bb7856218120ebc1d704252ece246838a975f0ac456ac49b0171292e1458cdb04a123a615883ac91cf0dbc1d983a690a733d4034478f819a11dc04547499916354a1f0c3e307c2191a3a3c2e906151c3e3538e3e8dfb07bc37e870e8687030401e826d0e8d0cee19d863906851d1e0358eec853b01ac14e472580ae1c923a2c06f18451d0e1468c808d870164361470d851e1c323a0c06f18b51cfe2408ecc8e7b01ac73d46eb82fa1baa24cc05f09311cee0be8c70813305f404c473980d6326a033c05300cd086602b821880f701ac03d425180da094203bc06b00ed108e02c842288570164215442980b210a210fc057043d087602b821c8237015408d411d80aa047208cc055023101e60358078889301bc22447358e8a1ce237ec7450df91cce3a38bf48d6b1d1c35a47218e421d0a394c7210e791c8e39a87408e3f1cd439d47158e7e1cca37ac73f0de91ae63a486b88df71d2439146c18e921bea00cc6c100311ae635c80188d6b1ad400c40618186014c030470380ae348a33fc6490cfd1bc63248e428dc71924722458b8c96162a18cc64f06310c6e327831a8dbf0174718422d80ba08b2274c64d09d1147e340851e824b016c09245898c9616222c8c64b0b211636325858c8b1f192c2c744ef8c9a13ba275c64d09d5139e32684e689db193427643178c9e0c5a18ec64f06390c5632783148cf3192433c467d8c9219f233dc6490cf50e0e3418382814710f405146db8cbe19da369c64f1c911ade02e8e228017002c5eb468785623baa2e6c65d0c4d111e2ee869680c33a7403044338bc20a02213c28f018e0ed415f438b80be10ca1b8c7350e3d0bce34783cc814700ec31f86330dc60e2a01dc371001600ec5eb409d80d60304136803d00ed00ee03780f30dc6002c31f86330d0a2f345e28bb700760a3c02a818307a21adc5dd809d076a0bcc62b8265068a3a642238426807701bc0c48eb902d6057c75b86e300161a045e28bb71d462ebc5d9828f00aa060c01d85cd00ee1b4c3a486db0146120471e8bdc8b9b002c132826905e62f0204ec06f0dc6002c5e286b7176e2eec02a8183076a02745d980d70b9a06545ee84811d81173600586e3176e015403786811d72057c0d386f50e7e1b7c051847d0902151c5ee409d80162f045e286810d0e1a0c79080dd175e0a0c743826911d223cc0ca88e70b9a02745ee46eb81ae0462374c02b083d1b860ca84208dbb002c5e4437180160dc45e646c981ba00ba1b8c0f300161a0c5eb86c917c6172c5e0829f04c600a4743819506e11b6617586268daf062c05c46d1805a107a35dc65b0c4d1a6e15586068437015c10d46898dbe028a24cc0d3084b123405c442181a63a6a1b8c69d17b90a76783807a84a7214c1c68868813b1a6c1b88cde81370b2c05c4097859a02e2005c683012e027404d8253013a002c04e80970dc61a0434182b1075a0ec478a83b3063e32b43408683012e057406a8eb902be1b8c14e8421159e06146494421988a0604633429d813a0a7404b868301370ab41d8832b075a1a1475c842101360f4c0de8cc488431a0c04b809d07623b1c56a429d813a18fc319829d0dc61c541c5cd471d920efc1a0429d813a025c340863f0c661a0c14e8289075a0ec41d9831f0dc63ae40ae8f150682057c01480d5077e098c69a8cea853b094c04e800b053a11f43408683012e05740118eb9013a3be41588ce0853b027478f86810d06025c0ae80d500523ae40af86e3013a014c1d683b11e2a098c1d9831f19d601b405186d90dba1d1c3a286ef0dd2069c08c8c4484a7027404b863f0c661a0c15183ad07620efc3718340813b025c3408683053a05740158c7d053a094c340838b0e2a3c8c079806f0842332462b8ce90f1e172c04e84250f3e06140be8c851a85109623e847f0de234ea210c29d04a610840c2817d0e52350a210c38b053a34043408683012e057406e8c310e2a333c36287470db20a340378053014611f42408e7e853b0a7434080970d0605740158ca2853b03cc212829d18ae)) (q (ReplayFast.packedGroup 6 0x84a82ac45708aa13241ef84eca0a7007c010905184ba02dc22a504f8b3e1b0a28ac6210a294136010904b89161152824c06d19c1411e01080451d321162755c0a9015609740168454902f15a42ea4783820a13b23b8c7710f051f2e016822c8ee3335c3b847c981ce0c423b8c06f00da1dc42eb85dd0f8f1f2472287ca8ee31dc43e385d91036205c3c3c06f00da39123b8ceab0ee217843c3504585fa0cf23c4c36d1c7d1dc666887708f0f33443e44783a08a1e242eb878719a21e0a822c06f00da39143c350438cbe0db433c4f2f8cbe3e02031c0630006004479750418c8616d281fc0c50d8540f67588d5297bb2f740a1408d819a023281dc267084d31b624b82ab0c011b0e63686c29f7b073c7de50398096045281bc2c5042540d62e085bf173940ce1fa8f32a0630fd4783502f8a5213a2816cb3b07ea2c22815ceb5023940a6416883507ea20ba813c92d07ea242a812c64707c2408e2b9802e9cb3076c72c4f0f83be098a196c193065a3c3a7f3c4951fcd0d961b286789feb14b43568ff48bff074c11645fd8bfa02dc2ff50218caa19b280fc7d309e61fa280ec2e90c4d3f062cf8fc08e031c0410d501b82fa031c760463d849e1c4431e5019863e3c3280bc6c51da21cea80ac38d0f29404e1b687faa023061408d500f830a0462806c2b90779402e0c1870a8aab155409e500980da073c35c50078a5e106475f84eca00b02b40118e8680f709b403d50038bae3e7a800c13902f138961258e249fff17ac1c68e8c9ffb068c2a94d61818a0a343998ec10d8a35827fdc55902813fe60e787249fef07b41884f0985263c227fac5db0d2d3fce30f830c9fe315542a24fef8ad6162a7f6c1a50e491f0e3278e368ecb1d940d187c28b6f1abc7d945b38b6e18d42d94feb802210aa7f4c6530d3d3f9e28d85429f8b072c7e24fe38162009c7f14fe5898213727f1c5d908a93c8e7918d5298db005c0038c6c9fc3175c2c443fd87fa1bec3634f7f8cc20d4c7bf4fdf8bbe1a5a7ecc661069a3f327ebc3ab0581383e1b68fd71fb2383a7eec6591fb717ac34f4e0f80be01747048ded0cfa197c3f7859d1c1d3f6605880ad0a89305e60b821e9faf13c42a687e89fab02bc056805d00b60cec33083411efe0bf41d64fd3871a398a7e8c2b304753f3e29386969f9b017402d82f506813f2e2ef85909f93017c02e8fc78ad616d21cbc17f072d3f1614687248d871b0c10d4fc38c8219140f14fc18536086a7dfc3ed0c8d3ef6149821e9f77076c12e4fb981c2049237fc6ff18e13ede1a883ce9f6b01d40b44fb38d061a5a7d8c5c11d093ebe35886969f5b2ecc21d4fab89fa39e27d4c34b1cdd3e9e0c68f269f4b3e7431085ce9f47194c3354fa18c4213642c14f9f8ad616227cec5390a1d3e6e2f0808505053e662028417005d3e5e1b0813e8dd300743744f95871a0ee27c9c2b30c1d3e4632f8f7e9f1f039c1874f8d83fe0c7233dc6ab0a0219ea7c5c5bf0cd93e26209843a983330646a94f8783da09ba7c2c65d0ad2189a7c1c0e709bd3e061b38f7f8d5619e27bec1c507a53dee1788f7987263d227bbc1c5079d3dd61fa857e9ee7175c34b4f718bca1a827b7c3930d413db627b84e69ed7195c336444185d20c3221fc43f08821cba7b4c5650b013d9e2798d3c9ecb11142e74f6381ce0c327b0c4450ba93d7e0198c9388fe324a7aec4c10a7238d27adc65706493d6629c85108e7300cc6a98e4f0e713d5e0dc83ce9eab0e1c1dc4f5389e638aa7a8c2b30c213d3e75881189e9b01240454f4b8bda3a327a4c24b06e5077e0ef81e10c8d18f6036828b0c791c9e2a280a70979112623f83db08561c9c2244f4781a612f27a2c48307b6167c2154f4380de12043994f418532061c7804f3f839607ba79ec10706393cee0c9837f02a93ce60c680b89e6f063c05c4f3589821442799c5650b053cc615c83b69e5f319c2114f2d84ce093a795c5ab04593ca672780769e4f0aa405c4f2581c60572791c6b90d8d3b0602a8ec09e43013c0174f1f839a09ac1274f1d8ae23c66331864684a30a2c0e6826704a13c56243859708553c4e0c88f0f81be0492786c19306fe0aa41d3425b86fe096a783c07508cd3c162e88f03870a090c1c14eff87323bee17e83829df314cc04281789deb2fac1e94ef38a0e19fa759c1c50a523aca778c5630c4d3bb62b185809dcf0b441e946e386d21b8a771c3651dc3040c18b4edf83fe0c5276ec10b06ba0c5a76bc6ab0d2d3b3629486969d9303740aa4ec78bd21a82761c4e71d7f19042c44ebb870a0f3a75cc4c909cd3ade06684bc9d67157c1e98beb079d3ab635386969d5701ac0368ea383da09ca750c6230b053a7e066808a9d3b148c26484e89d3313242764e9387120dda748c06b00da342a747c6af05be1862745c4f30cdd39fe20984ee9cf7194c6934e4d8d5a1a5a724c5370d3d391e174838d064939162f485d29c871ac40e083ce9c7b0fc42734e318826395a711c2e7061935fe2b7802e9ae714e42894d6d8ca619ba6a3c6af05be0f4a6a1c2a9075934f626f861d0cdd34ee2b7856d005d34d60ce85529a63132428f4d2d86ce0f2a540c06f00da174a16dc2c905b506fe0ce8a80836306fc0d880b89a4f13c43374d2382220c6a68cc4f11a2b04142744d0b857209c2680c0ef02cd33e60ce816499db) (ReplayFast.packedGroup 6 0x420e32d838d0d41419665f89c296f706bc05c4b1d845216ca538c0b108b529860a4802e913f014413b889f20c9228665f8e4516f5227e121843d20da228465f908320da228421e8243197e42dc58e889f216629c2450c24314c2228485bc43d196542d635390730c320a7c2458fb0914329cc4508b21216703bc08f5073892e0aac7d845158a2a1752832c05104ee4194836c1e104c602dc22d906187da41825f9c29f17e507860f0906ca0cb090c21e906b20ca41ca7d8c263005a116a13bc4ad04ee3ec4121843d216642d472290b116c216fc74250b5887a2d9c858881716c542ce121843d16d639145b450b1881e3e7a857ce8b133541861ef85889f6309dc2568243087a41847d850ad892e180a855c3850d4129f653e8b78a1533e745c250a7997e1754458861b1d1509de2458276a14b103c3c250a3834605a2837c5630b7615fa33ac4c109c119ce168906e8b9b26dc4c98f9d135911ae17485cc84ef0144256846b08b60f7c1f683eb20c6095c12a8e53213a428c13b86750ce61924341864705fa08b411f50a38cea19cc32486830c8e0bf4116823c8ceb19d421d50a1874a0cfa235c6490d0611ac34b509f847e09dc11e509d8cbe16ba84dc1b306d60f3a84cc5e90bda2ce284bc539161d42562f485ed138d424e21e8243210b42144d050918a723f4a7cec4c11f39423e0778168a11b2a7c65f8a9a9d5b19247565073996626b2226c4c11eb10146028814d089a113c0a5814720e52f765ee8140a0e70214839828721160b4c68342d7a1160aa40c982d6a11700940578262a0e7075483942d784c602e40ea82d7050d41ce10090729daf192476b4a5f997e297a844c38914d9421e2f48fe88b1f07542c75085997e267283dc4f314f941e61c48bc8a0eb0e2453c507384c602bc017507181de3d9a836c1d50b153ec65b48b5b1f622d9a830ccbf1c8a2d72674c44114352a16077844090df03bc26f481f997e174c2f489c0901f083c2c7405189560142403c62306191d3e2f58e8c86f3062405c4051848610f423680510e9e0de43c0907519c217544378a5c86f310f4121895d136e175431183788e9f11342278243087a1d3c40f880b095a3914407474f889a090c21e8a85100e41c425a8ce916522294077874f20bf07941884ce9997e39145c64a85848610f48394a53997e175459288a310df188c4364807901632fc403486d81de0c323c0cce114f10146236878100a120562b085d48fb303bc18847818fb21e04226907b20da10f440a482383460e241dc4815848612b484287a718b6090c411886f048632fc43680ef102a338453f84f312c741e426f481584861aac60d881490df21bc077896320be13cc5298ce1150a29f62e08fa294a7338453e496390de1aac60d8a52904741944b1837905ce0bc44a983450cc225dc830481f84ae054c838802f01a6083c14347818f021f662348785840616423c0c25702a611342278243087a1e143ec8780903332fc7228b32902b32fc7228aca8f0b12b412b838108d21474226844f0d02090c21e84af20e2017402f878520c6421c3288815197e391440c4815902a208c40f84f319d1421e02f805d0d16191c2d985748f0b1a2c3c285750c8e19ce339843aa10b41ac5308cbf2107338452f507d8406162a83cc6210ba941be101828690db3384436505f99c22a1a6eec367047d1f663ee8cbf0fb1306e0d181628f0b1a9c83185b280a301443c284ad048610f4837898a8f0b014483e90790f092fce15586188f0b113483d906d0a3a14942278681095a41fc5f4878510e318a434b4785a10a1e1432586968f0b418c3d38243087a1e145f98c1b2102420c6ee8870983741f4121843d20be420c43880ef0346306a82fc1df04c615d4057864701c600ba3c2c97720be1e12842c6490d2d420e6708a4894a733845294ddd81de068c6ee5081886e16ca83fc2d117e141f600f801d04c602cc0aa507b8152029c131802902a941e606e8114980303bc271487190e221ba5f9c4f319c229ba5f4c189038d01462368525089a113c340824304ca054c1c0837f04ae1a5c0288781a0e200bc0698201050d1d3e169828680a3192c3148649087a117400d805b00ba04541a284690f0241ec02f805d00a21d3c5f480ef20f12fa661d8c2f1866308461a8bb1030e00fc14c8485017a0a723a7c05d00b630045f28be917e603bc190874ea0f71f8480f8d6ca0f3017402d873d0e9e2f2c83bcbbf06422ed283acce110d541ce4d98cbf136d41c612a8151017141be5308ce11c8a298a836c2a91e76064c01180b894c33384530506b931e32fc4c9506989be419e312830c90e33384722887090df338443750638556180a830d0610ca6418a82fd05f20cb1754311856506f2257a82fce9312c525de27989a48f0b25e44b8905f0b8225da3c0c781197e1e12831c66f20c3273c72289cca0bf3e8c4bc50218b7a40827a0c0571e81417606181a88e4f123c3934c8b830a322a03dc03d00f5402602b90089f4b17a47d24f3f806e3cfa386c0c70e191d0623f87408e7f016439f473d80661cf27b6c5291ed93f9e0ca8fe68cf70dac33d4eed8b763bb2795c2af1e552fd60c78bf48dd7015437541598d021a0c0ad802b02b202d422d81930075416e17b83829f53040c7d450478112012482350599d56414c0455057808e)))) (q (q (q (ReplayFast.packedGroup 6 0x6fe65f88170ba62cbc2f285b2817f01444df90c10486397c341843d037e02fc0a6851718f22fcc45b4c79829a31e465f85d50ba6205c2b085e5213a22aa63cccbf116102fe0df8051137e4304829815f022a02fa5f9c5191dad16e624b80b8817f1abc72c82431cbe10f42dc80ef20b2396472f8519017d294e3319044817f0ecc1b78fb3186a308461d8be500b21214035837f02c630bc2208181017e0a6463c4937926e2c044b1c07508c521c60f690328b7326142e98cbf0bca16cc83241bf80a226fc8608243087a258c0df85170b72053445b45b9997e0534458451780a226fc86088711ad906fe0288963137e4304121843d0b7206fc56b8cbf159906fe02885b912c626fc829815f022a43041218e5f087a42140df851692c71a9c2458455005a2fcc12e451792862c2c8288ba0837f057c121843d0a2e06fc2908a52837f03bc1218683087a3ab465f8b8f1f6a1ab40df89628a2f10f41218cbf01de068c75586930a2e3ed4868881712c613c436d816900ea24d2868ccbf0d0611044fc85d505fa19842b086469f6b24ec7da8b049d57068c2a4843d048632fc077815f20b23aac3418be91d5a368c49d8075160942162e68985197e174c2ea90650bca158484e505183da396e03a82728b7301444df90c10b7203bc69e8871848610f472d45b9887a397c12190851cb21a0c4c28cbf1366148465f85d30baa26cc83285e50ac21ab443885b8937f00a40159050930b232c4df8985219f0fd4863c07508c94306829906108aa07840ec50bf9196261403a8164a10b41c484250b9808e022283cd0b920f20eba853c2e9214d42f60d18f94a1770b54140507d85660a0232ac6550cdd1f6e2208a3080a301440a687db20f942e605480b7059211541418021011141e616c9078a16b17b44b950a983460e0c1c28cc3077601c41598282a1370fd4849c0ef1f61423631284e0a0fb0b5483cc281050608040668088a0eb0b540f28280a0d326044c18ce98bda3a9a3eec6db09e241a22bac3ed0ae91f6e028825719d241d483c824302a641f43ed87dd21511f6e21e88170fb642a283ac6a720e941e683c8b6900a233a4849825720eb423416a9074a12733a483c90930c9641ec0a6909b21a62292854cf990b1216441f6820f005d429e0f2830aa1371abc325907b2136434c561509b81de306c5a95093939a194c325907b1d1626da846d07d0056412a83ec56b0b16162410783df03b2115283dc6ad0a423eca83ccce9048610f42ea856120f941d630c848b0d3541ce1fa8460a0cb26fc40b89bc9f63419c2704ce9848610f46748b13197e2c5a674d093048601440a6843d1f62419427886db20e632fc44c84f101de19dc3308ce8a0e72d6440b8b5aa0cb090c8328cbf113232fc077906d15dd41965ad8243112a03bc4b14fb1a126090c028814d087a3ec465f906516d2396e25b8e5aa0cb32fc83280ef1a7a2c2c836c3f509c541966b688b69f63424c0a6843d096e3ec281ac0ef11293ec65ad82431f62396c5af4fb184863ec47ce8b5e9f63429c4514f9d81de34f27c1c68305fa3c7272fc3e50926115272dc4f316a632fc5a7405180a211b469a43a585fa0e941c14d3585aa0a0a5ffc06b1a012de627f8b6d8f02297c2658ca294e3132c5b648a18f0222842978a7116f2095c5ff8e290f052ffe1ef8a60970b19847354b798042328a5b6c4a308b529ce05a83ae9143095c3c08a71114238a407946c989ce13a41ef86c894bf14bc23484e691430074010889f97fe055a16bc3df05ad207e264852f08d20b5a40cc50109d11e0626480f285af1404273427781ce306a079c4ff1cf101460288243087a227c13b82d701e62c5c836881881e7207c0798243087a41b445046ff805200ac13180b708b503ce53e808501e61bfc69a8243087a1e047ce8a728f0341b45bc46ff94fa02143c081c10dfd1e0683987a7010a394c121843d14be2e14339903516da1e025c2cf9d172d29f605980b51f61297e5c18b7109e6431c53e40f394be2e1412180f3150e41e456b40f38a6603cc8614b85848642ec8674a7394f22b0c83a8bc894bf021452f86b103823e0c37f8b850326426a52fd0730f4e394c121843d218e29cc52f8e5b21522e6272dc6ab0cbe396c2dc4a5f8982397c52f90a89cbf29e45c58b9105d6158c32c862694bf14cc76b863314be1aac2788e5e94e7338453950358b6640d25bccb8316e241ec5bc481f84862684836881e9f0714cc35881c10abe13c47c1481f887a207a69ac1bb0dfd2db6279867094bf34d47c145cda0ca273216bc05104ee227c121843d05ae17345b6906d216a297c83c908ca16b42f45904b6d848610f4836906a8b9b014444f82770962173485a906d048610f432990c116d942d6836843d048612c42e690b9197e42d47ce8b8ea17341b4121843d216a42fa2e6c5cd087a434485c8b7121a7194c74550d185ae434421e90b51f3a2e62868c243219f29cc83c8ab886e70e241b945cd887a12c42e642d7810a0b6435784a305ae06e41e850cd89e62d3a450c5151141432e1c283229f0713047c18ef8a19312bc05c50c7810a19ca538c02714e143160ce83b8a18719243548696a1833e7465f84b1169d2db6121843d197e3a2c5b650bf997e2df285ecd7309622ca285dc43d21733e745a950b78c4a0c2a859c2d5050d) (ReplayFast.packedGroup 6 0x26cc7538cbf1082090c3318f830c8e11542b980ab005e38de8238ea1050933a62ed80510a4613240a6843d1c6e33a27d0c6631f06191c22a8573015600bc82390b31d43148c264804f009613b271bc2fd029a32fc12190a9108933a642481a31836039c86084e894a7175c83049bf8c921a0c17e86610c8d163e2c7825c930b0c8c10a85b292d30acc7d048358bae20d249bc565203a236a2c7c56f0b1d243e26d88ff9d420c2a469c6831c6d22fe2f686590d3d222e1148a5291070b9c1c1487b891612c422b4835a0c2328a416c3a502ad1f7634e83b68f4b18a431685ae80a3014425680728cdb18e432185ae80e7122c22b405180e601442ec85db087a05343368ae3111a258c488466d8f4a01440a680730cda175c444843d1d4e1f742f6888a8fbb175c44485db105e07b421e8ea70bca1d1c86c88588cdb19b43d2805100e6175c346843d0fba20b44b185d915ce07b42ec868d110a1d1c4f9482d8bb2397c2eb85db087a245465f8ea7121e090c2f2909d0b664364321821511aa0e0c174865b21951f7659a851720862cba336c7a500e601442ec85d70bb620b43ee8e5f087a194c33685bd10f520b62ed8fe30bae17643ee8e5f087a3a9c48785e521b51f7672f843d121a145c43d47a580a2176c2ec814d00e623044bd884300ea176442b897a8edf433c4a1429785d22802039c051087a053403988990bb2175c2ed8937130a03bc7fb891e80e710f4039876f160201442eb85d9029a1e9414b80730d1a10f428b88ab0fba410c45847dd887a3ed23d2c76f110601ca3b7c051029a1dbc2ec88808edf0a5c03980510bb2175c82880ef087a145c4b489be898718941874073898601cc21e90728ba70fd47d8407380a2176c2ec814d052e01cc2eb8fe30d2a1a44346882d01de054c0b185d30a3a110446945d3833a03bc2e988ff0abe141c48344c380a2176c0a6829700e6175c41a80ef09861f7449d44c3896e409a039c7710bb610f445f8ce900e6145c41b407387ea176c1b7843d01de119403983f51d4e32fc2f885ed0ede40cc27081e91e3e130c26287a486a70bf477f83990cc20d4c72c833c99d317642ed8ce9120522fe2eb85db0a2e24d214bc0510bb205342eb843d052e22fc5809052a1b716cc0a88e75844e122c73a50538bb225f245fc981109201d4231898090531424371451d8cc61a0c77f851d20a6077c7c1802e852f053402885db087a0dbc2eb85d91052231c14b88be9da7176c2eb88c70aca3b4c2e750d98bb2397c58e50d789e626d2868c3bd21a209d26bfc5910b16106c6bf50d5870a39ca868c1610621243e4868ce9121d43062788552a11b0b7c1e650858e6a3c02835c1a3077941a63318340a0cb03bc0b1505985d2196c1c68f9521060c9418683b70be217bc06b901aa0a307b43ec50298d4e2212028c4ad00a1409e8388b4e9f4306741de4eab9e061a8257cc5ed1391025e1708096916b0d4482248858cc219da420c5ed136919de1ab86788a0708a449e424583da0c2a0dfc65d048902fe281867680a3053405f8051108606fc28c8888837f10f444685171116397c75385e50b660854747822910ea210442c405180a202fc0df891115c6220e03a8857887a118a0dfc519017e014421e8e5f037e145c42b887b92c62b7c57081ed1d4e0c2c2f282e90b6608a44f948578a2e24344878ea70bca16cc42b8e8f11dd215e10a822911aa21061748e54837f23044b1897a817f05340df88990a3202fa1f6c517116902fe02880bf029a06fc420843d1d56210421e902707da3bfc42b8b011162145c79788aa90af220c57c88570aca07b47d086bb85d21aea1f6ce5f087a2214580887b1162145c324848b1156115432f83eb07da3e0c2d7885f0bca420a442ce5f087a221c441848b1d4e145c22a85e5110a0fb484e5027887a20b481484609d5705347da8eaa9f7f07b43a34fb59f6a2c0444a4fb591063b5e0f68ff71ada136c7994eab829a20b48398834908320a428c843d108221325f9c6391f012106420884916030fd465f846504d640ca0dfc51900a206fc5f9843d160131e61f58fbe960303bc48f8b0100ea11941fa8b5a96033fdc5804bf3887a14644c241bf8a3206fa584c517127d240628b8b088dfb07947f741bf837e014437e890101de10f44b18af9887a145c7fb89bf960a1f7457f490181de10f448090731276145c3ee89349203397c21e8901120e3a9c28b85e5120642741f6904a8dfb1bf421e896312d312dc0779071062207b457c46fd896e1bf247fc90111db3a14188830d0afa423237ec6fd20e223fa37ec0ef20e20c34813908c8ba723fc0d188ec837f06fc28cd0612095145e2b485ed0b9d06fe0df80511cbe10f42e98ea70bca41cc4c490690d4e197c2d98679046618620dfc519037d0a5e14b8cbe837f397c028836f087a145c37e86af1f6606fc3168629052e41a475385e50b5d1bf621e851706de174c4b4829787ea3a9c14b8465206601d403981cd0dfa3c7a4b4c5d3087a397c4b490691d4e17944df85b30c32122c0698151197526fe356897f09e63ff22e9c43d037d145e65f81bf9302258c46340bf80a226fc86080bf037e2c5c121843d197e053444441bf817e01444df90c10486174c28b8e590486397c21e81be8ba710f40288243137e430405f906a8a2f244457190511661)) (q (ReplayFast.packedGroup 6 0x10f413b8b0b116e2de44a142778a46132421e8d6d09e2139c1f8846115dd0766028814d01e607644e68975109a09dc4db42d78bb63eca0ecc0f300a205343ed815305ae20d42ed81d9116e2b5c5cc8c1b01ce153c74e41d98a4613240a9814d08ca35b42788e9d09ce01341ef845501560764823825705060acc44c906b1559119629184c90c9a1a0c5c5880b0ca611944c2866f145a13c481082fd1d3a2e440268840906b0144079814d0a4613243ed843d105a20d458588b715ae330c4a14835887a014407984c90a4605343ed882d1ada13c474e80e71132306c0b38a9300ea23e2416cafb114a2de449742d78826294c22a80b10bae0b5c2eb8ea10b211f6e3c0805085af220c01740f381e601443ed82d700e5207e29c8b4485af14bc245845b07d60b5a3edc0510992148c07987db05ae412a3edc051103e03ca14bc359208903ce079887b01e60a5c03945cd83da1de214bc5cd134a0a5c02880f310ad147633185730c8d0a5e028852f0b9a03cc21e88351096228428e829709da039c41688ab1ae61f6a425ca71109611a429784e709da039c45587db09e214e42a648ab8882289a425c43d1d4e1794729884b07e23ccc0f68b1d1611212e17e884b0a5e1a0c27384f10c9a10f4245845b1e3a3fdc7c18ffd1139227e29c8b56906b1734079883516bd1e0e2988782910715bc2c4482d81ba20b242bc52f0916150422d83eb0f05212e32685d90a5e16da2e6c0f30b9a01ca41bc6250ef117360288f8f1ad9147626584cd113d119627384ed09e2039c52f42978bb211bc69a40f380a2193421e84c90a46053407985b70bb61764232829710a226245bc88ce852f119402884c90a4603cc32685b70bae176c0a6843d052e20f445881ed0aca32fc3bc824305d23bfc433429788ca014429180f30c9a16dc2ec8e5f1fc6176c21e85cd052e3a9c2f290db16110a5e02880f308ca148c0a9864d0b6e176c2ec85cd1fc610f40f689630aca148c264864d087a24043bc851d052d1de618788830b051736291864d0b6e17642eb85db12762c1403a885716091196028852301e619342db85d91cbe3f8c0a6843d0b9a119428b8837109511962e680f300a2148c32685b70bb2397c7f1843d08ca20dc7694465887a014426485230c9a16dc2ed85d70bb2119472f8fe31d4e17942f68b7921b6260a232c5d508ca26022e6c0f300a2193429185b70bb2397c2eb8fe30bb613240a9814d087a240c3bc85cd106f184c86d45cd8a2e20dc2b281ed197e145c12185831dfe0fc42e688608ef3194c29184c90c9a10f428b88ab0a3a1de442f490381e6014432685230b6e176472f85d71fc6176c264815102a610f44c289030a3a24d475385e51cea16ca49ac8dd16f227e2481c64d0b6e261428b85d90bae176c49a8cbf04863bfc481896311bd1de622087790cdd240e4fd8fbf120524d657f8b791269173627683ed81ce1102079c0f30a3201442e680f30832400c0a6843d204a3fcc1f650258832400c7fbc51715a53fce2918419099213b425880e7087a306c8018f829f4315bc0fb858a8b9b03cc02885cd083213242918e7b09cd297e7f9866e8b9b03cc28cc5d70a3106962b781fb0b1503ce02884c901e606922a7c4f11ff906967d08051029a0694264852314be17342a7883d03da3fdc799454f80a2132429181a514be10f42a78a9516f223ea2a7c0510992148c36481a514be10f42a7893316f22bf27fbc3f109fe139a2a7c4c90a46153a7d0ca5f16bd173621e88cf1f4212c442889c312f226ec2e681a302c60594073826b09da3ed61f88f329f4321444bc86c9131226ec661c075198538de1aa888a94bf014452f8e369f1f13c45b64a5f899235b42788a5e9c6f014473d85230992139c674c3df20951b262458455005a009c01084fb0d912de603a846588ca059c441c3f101ce13b22eac98100ea231a0d2c1a5064b2de402841bf85fa0e8c1c141a58bb60144291864d20f613240a9814d087a06fc44181a5159a15942ea8ea7048617b483a8ad31e6638dc1f889f109da0ba47c741a58a46132421e8ce91f42153c43388b10ece3f4c29e82e9071a196c72a8565197e14ec313830d064a0ee414980d9034a3b027d0cb8f146232fc3a3838d0486079483e83b68a9f068c60d80e709d213c42a78b5f1d4e1a741dc4ce98c9a1324341843d05fa33a41218e371f0642a41f64f838a2e2e5271bc2fd0a46132432686830cc63e0c32384550ae602ac71b81d899d332fc40b85d5173e158478c4883837e220c0284af989fe13a213bc6530cde13c413b8e9c930b11043bc8e2a9107176c329852302a60534264866f09e2139c74e83df01ce013422a831103b202ac0f28257208e0a12420c66320491de607384f109d106fe72f85db00a2193483d814d087a06fc2e68979138626ec42882431d4e42a42f2866d15f106fe028814d02a21de40df89711cbe176c21e8ea7197e179485a824320f219b41c141bf8ca619342ed907b1cbe054421e8841136625341c681bf1d4e32fc4da85e50486261483c8882908305444208e5f0bb610f47538cbf0bca17b41219079070618e432185af109642f44a84841909242f44a7477990820bf4028814d0c9a176c291815309921a0c21e87790a2e3e844b9484185fa176c02885230c9a41ec0a9814d09921a0c21e8ce90efe) (ReplayFast.packedGroup 6 0x3f4c7d48a00869b1774835905b032605240fe86d31afe0d3401282ce83fb07f471c8fd9059f00bc7f980af075e416a108c10d04220c6a15dc14d208e0c2416782bb0fba2c5a15dc30921b20aec34184dd126a05bc1b48d4689bb411c18490d9057614647bf82cf0db61374481853d14091b6e85f8f810c72197c5498b468a33411c18490d905760b3c35588830a322b8c2268af68a331aac4418f2f0a3114f684b8d348a3324045f98af489bb2db459142bb829a0b3c86c90470a321b6c26e85930d321ffc33385770f7220042f48a81101623cc4f387b50cb634d4350853d0a761834308839505764212405d0830fb62362400ca251252200c55d82e910021d1a26ec6db0a320b3c26e8925208e202a4dfc5e92105249682382fd12022adc5498b811eba2492480cd730a72113422288bf15c113762ee907b09ba0514207904b0b1241ac32190a9070602bc1d744dd8a320b3c86c85dd05fa41ec8238901151613743f290a889bb19842c489bf07e212fc56184dc95172a4c58f49018a72383c8548511097e26fa36dd0d91202142436d4a21846216d2480c68321b224d42998519059e411c814880b8f72284c55290830bda2d1a400d0831fa639547ca81e70be217bc29e8fec8f7335cc2268539088a2a2c7e989f28a330b3c86c90470a321a643dc47ffa1b2197c3ff4699a1b2197c2b590470c961a0c17e89bf02921a643468679052e134c1958c230b691ffe2b585dd20f62dc228cc7ff208e14642268b8316fe2ae440589268fff411c81487b98f721f762268b488f732c8454f909114191dae15c860e8b93105c2c642cfa1b2411c341814d028a1724355835311062d4c58886ab2196288432d836b059e2dcc2f486a1070a3d5a167c6ab126a0b3c0b78ebb0d410b3e2eb86ab0bca17b430c8b6f059e15ac24c909c8b93053486c90470ed62d4c58885c92052432c4918ab31eba2dca34ccf9f080a134a2e4c5c910022acc82c8a208b9313046598e330a2238f448086990b911dae86c86830bba14cc75690610fba2d543b585e9154e420c3ed88da8ed7198417e85dd029a41ec34185331d5a1f745aa87ff0ed62a4c7ae87b9158242a45b8d07d1f3d1dae330876b215216241f88fe5158713c473545c98b9240723eec6830a661774756814d16e224bc5618b9709820ae428887dd0c21418686c86830a661774756904712162ca454c8f5d16551ffe0a6907b0ffe42a42ee858920c2162a86cc14d0b1d3d7615c85e90c211f1624a84548b1f1f144cc87c5134a1f14823899b1eba411c2c787c521a311345b6897a9ebb434c4c947c58b1e1f147ae8b4ca10b42142e250cf844616d27aed0cf16d213048688f5d15e5434657e889f1c69433e8238b1a8f8b1f145a190d3219d2ade5498ab695eb2a4c57a50cfa08e2c3a3e2c58f0f8a434c5a990cb898238cc57550538bae3fba593c5d70b212b761b381428f8b1f1456e904716da2c5a3e2cadd208e1f1457186530a721a7c45f85e915c22b9480185d7082e10148298fee95bb411c56e904716521114481851716562c9c2eb8fef03ca42de85b8e32a18311345a650bf898238ca85ac5e90c19145622285149e33192c2b58f18a16308242c850a98ade15b4530507d88123f24829858aa0f714cc2ee80210102106c65145198a322cf283cc2e90cae0c8a83acb7509822cb22c7c14d0b1d41ce7c18382a0d707847f9cff314c1163e207858ea0c31024829c1f714c12c2671587948b1f220c82384ad0d6617748258533194622140dc858f0cca2c2402d836702e204ea584c5330bba328c829808116122982829c14909a5412e2b68588a08f104c52f477f8efe2982821c17900e2119a4d6c5391359409e2b485e70ba140962da85af044e180a7fec53913313fde21785b29fe702bc12e4fe3934e25fc71989b68b1f0d442c74f8f81563d327c1c303060a00ba782c1b70279328e651847a9da70a7c12e4e758412163271eca211c6627da69ac5e90cb61a7a5bcc41907be11525b6c4451ae52c263258683060615bc3234aff888a3e92079c53101e51196298846495f7419c2884a938ad217b47828e8c94e318742884a5f8a62041427f84ee94a7198c114856b0b61215e25f862510ad289e2228516926b175c75645038cc6140a272c63709ca397245ac3991169240e2f484450b9e18847194901951e420c4fb48ad888a1182426c4451c8a090c42683828b1f3bfc1cc816d0b1e0a7c1e548ab81ce417a450c413200522162ee90b09107192c2ee88d290f70e1414b48579ec613b2426c3850c350a5e33082fd0706396414b484b8bba10647cf40f38a0203ca30dc5e90b9e186c35048418572434241cc5090de120d632085b0905b07942c6480b8bd61f6e15c86108d9315ac2c645199642146459b45b784da0c422a7c3df08b1146629c8fdc88cb13c407943258bba1622028c051064a01ca13bc5390d4507667df8a2c81e70414277405180a2148c07984c909621b22079c05103b203cc28086e281e70144326852303b21a9c16b8465029a03cc21e851904ee25d442689b7034642fa13bc6a70a4613244168277115a20e40f68747110a218a232c1d900a214045b6427788ca148c2648ac904ee23e40f6830f0c46160c2808e3c88cb306c13bc0e70a023a720ecc05101e61f6c0ec8523099219342db85db029a))) (q (q (ReplayFast.packedGroup 6 0x250c2e6853107f21914405444d848a0fe417b80f3089a27322e6c24507f20bf417b8079125613cc4c98a0d1f7e2442226c2fd089911960dc8778848b11941228531029a19dc2b283f905fa0b9c32288130b9a254c498446587f20bdc33b814d048a26642328d6c848b206433b83f905fa0b9c12288711261206633b83f905ee03cc40c8d6c8cf713c4715467781e6248433b80790a6215941fc82e70c8a173233bc3f905ee19ea1fcc3f916a60fe448c89cb123e24d429886771ad9281e2b89022940b3ed427749cb81e60fe45ab493587f22d4c1fc891f126a01e24d6c573219d24d65888ed7123124ae6b68078924f132c167491f87f208444cd463d9c52101e20384ec87f30fe4495863d0a7224d448f463d8c7a249c49583f90a7224d44a9c8710fc22db447e493583da0c2c31285108cef13c40f683111e66039c33b48e19c562382498ce2b11ad183e2f4860e925708444d0892707f20844495846588ca1f841f888ad12f924ae493821101e62062493cd6d0c7923661a788838d5e423240cc97713150fe60a68917103207b4441814d16920fe479948838c7a194c0a6866f09e62c3a438c4f3121120de1aa823c903308440a689989027245c7df8a12901707b4188830b01ce188c44184ec8c7b18f403c853101e608444d28539124214440f684bf0c4220da33bc3f109dd18f6079814d16990b3e0fa820506920b3a1fcc3f114bd0e960fa8205005d0aee33182290ae210bc2da407980f20a5e07981fd16bd01e607982bb0cee24cc4dd807903da0bf43a38a3080f301e40798677057626ec5cc8565029a41d435d8a9314622e5477f86631cb222d203cc0f30cee24cc15d89bb03da204c5cc863d02be2b140a682971ed240cc3a38a3115263ccc1fc807904860e941c183a30fb91de61b38d468cf703cc4d2467781e618f40a690c080f307b47518e2104de171c06080791e221cda31ec0f316350c8e19183b7042a3f42307c5c10a9b3da430782670fe51436086820506351396145863c889b38ac4a9435f83da3ccc1a9c4db06210a5e5cc8b75126624ac57e4173888a382a079c0f303fa2d3c0798b53029a1594079829706a611340b98b43123228544cd8aeb03da196c17484450c4e2c0425f8b110a621de20b9c44d052e1aac32481fd05ee0d7c18b817302d63ecc1e982df0bc51136079814d052e0d4c73385330d061ffc5a18565142a266c5aa865b05d217a469a86270a1a3a9a14bc14d01e6399c14b844d05fa19845a1891913362bac0f6884d20662d5466f8b10889b03cc48c80f31cce266c0f6874714290a5e0798e670a66113414b83850a661a0c3ff8aa716aa3cc448c444d8d061ffc553844d126226fc46d444d889a17a48418a14889b28bc7df89b886d73efc50340f383fa03cc1a9836b029a236440f867686d703cc33d814d0a9a11341a986ab101614e41b584e49017288c7df8926889b0d4c341880b089a20645b688fd1f7e27d240cc917161e21c4574480b8aca0d4c40589351632287426086ba9017245c5a581ed1e5e3bb45a3454d8a62153233dc0f31cce05347fe8353103219de35586a306d70e141b5454d8cf618dc40544e59cc6286a226c5330ffd0dae1b58f5681e705340fe844d01e62d145768b6d16b503ce226854d01e6139433b853916da3f4c50d902916cd19de27285391fa627d43308af10d4e19da272ca8d16da2ab2079ce670a9a11340a6891715d22d2c3538b4912ea2c3c29880f309ca202a4bad03303da2662495c445160115360a68975125614e449a8fd31fba15342788a1b16c20d64378492b829a25d4495891692eb2a9455689358a7217a4538869e90f70d8c33e480186da19f2226c6830a661ffc0a6880110f624945a5844d0a222c6425f880a91070fc42c1487b926a220c48f85e910f524d6299892b0a72113428884bf0c3a202c34f85e9162d24ae7ae8b48900320045528511089a12fc4058a9690f73f4c352887b11ad249629c8b4a92030e3451a48d98cb6285a465c5e90fe5220e29c89169033196c4a5480b820a2062402c5650c4d200629c8aa48fff176475647f38aca17423f0c40d14bd1f7624f90c88f9f017c56a47b598460e2a3bfc3f51fc91b6e1f88fe083fb05340fe46999e8e163e06980b705c9146610383610da5137605a84bc869b194c716866e83fb07f4333858f05770bdc108c3611dc107f615d81fd042226dc7338b98842307f45b482bb069a1fcc10889a0869b0aec36d89ad10520aec4e588cb12ea1f6c2f589c51fa61a644a941fd83fa0d342c7892b100a13741088b8689bb0bdc2f487db1d122af21a6c2bb0db626620fec2bb03fa137483d834d0a32163a1a6c5dd1106103c35585890ade15b41a6877e89bb07f426e858f15fa204c10882f7109a2e6a26ed04705761b6c4c684c11fc507f60fe84dd0b1e0bdc74444dd905207f615d84dd081e220c83d85dd03fa12b435941fd8b1216440a481450ada42a40fe8ffd1c1d137682387b50b1e137457387e1088a3e941088b4089bb1ed42c78539098213743ee82111c6a1f3a26ec7b50b1e14e47d2844509b91f762608e3516191ed615d904721a21b6e17b87b484230bdc10890a90bae3f8436d858a8f73125422b47b586c633b236dc1491e1514f6103858c8a33204c17b85dd0292084485485890b16102471c44dd952a) (ReplayFast.packedGroup 6 0xb7c3578bf09d2716ac21d4347868e39ba744c347181d398e35783d09c83013c5454e3988da3ada70dc28d207d385612a80789c1f06240688ee89c1306240aa4df1831a3b126f6c1851501378623f83db08452fee22f8bfa9a7b152c0c0905c8dd7030c375803520791f960f2823c816302c473d87fb0a1202c602d80b1027e404c6b690130fd202c402d901f1d3a1f9409e88b5833a15423d0cd3d0ff502c605880ad0a8a1fb402e88b50fca383c3fd87a10f2a39dc6f88de11bd937c63d083671cf91e8602e805b1be239dc1c2834505fa1e841c483510f6137c602f805d1c1237b471c8e850b6a16743f748b58fd2039c3f6877b1be2306c3d888b5061937c608f8e88999311043ca48b580ba0ba41758795116a1e823f6c7ed1c1e1f94664814d0cc21e5478d87a09993398c72087ed199213c402d836d02811fb67318df11c8233243fd84f100b61dec09e87ed01ce11043f786630f2937c666487fb0c6e13c468a901e9993398c66487b1015e02b402f805d0ff6198432f83af0f2a1fbc1c685091c2a37c42ce8e1a9d131d5c0a687a09cfb40543d84e639cfa1dec73184f10fda1fbc331879505d23d8c02d8367027d34562988d149cfb35b47314e758a62041457c47ed80be13c480f843b082640843f64e6b89fe3a726f0c05b06423782731c8290ff51f963f485390fc939362098fe09c7b0d9c0a04e3980ba016c321863506810b662ed86af05b21862705c089050d35863318fcc9a33104c7cf4677810a19da3c2c5df0f0901ee060807a834b177c0d24ce58a463ae2538c68314e110fe037843e99bf1ac47594c7d82fe31f262bc17d150116de2db83bc97e709a46e64bed85aa07fc1204b9784063fba5c1c2270b612e062c48fa11f312dfe0688eea96f713ec8174b7586020bfc3318fc90ad60aec7cc8e7513610b1e1438285058e098a5b9c5391cc52dc605980b50c052dbe1c486a0968704841a04b238ada102c2c44b219e2604ea58fc6530c7916a62d48646961f0d541204b018cc616d249ac93500f12bde2fd826295eb3d245b44aef85ea3c72574c24b1d2524d6341893495c3102c26584ec95ab175c2c54ac387120dd255ec1d504c12aee17b83169573092c1374ab783260572559c24b19c1156e5a6855b16d12a2e1ef802e9503035c08d4a71805a00a4340815d1d7a02d4672803a948f227c5a64a2380a20fba502c103027d27d632d8e4693df092c13949e793ce14e44f449d587f22d324c9c6631362191a48fc91f1325274615085b0939b00d46a949cb95460e2453240e18682038432340fb81f600ba4dbc2f905f600ba4d8c2ff13611e3e024878e93630c0401749a780ae35824c9ca55072627c24bed097162125d64f785ed13d9254e54385ed150507860f0826292631a84498869e926f14c4714802f01fa13a249ac52d1c9924c6841838913ae14e44ea492f82060c72495c64506791b961c486e4924f13cc4e840638cb228fa02cc05900c5248e523839313c5247e1c6838913bd245e29690c28967194c259490b8a624004274484d836e2dea3e4c18d075919de2998c568a1b149c28f44a987121d3a250c39b17d911d600d802700be107c21d436399b6416a05fcd6d017d0b3e2de85c1138d02fe03c80bf029a0d8c0dd80790d5a14b42af81450952151a05fc47516d202fc33b82fd0942053423a82cf06c601e4296884d0a1a28141678475094219dc17e814d109a14343e444a1817e0d8c250484d939e26c442689888cef01e405f8363094206ec03c852d020a13bc0bc8f131e0a3d32250c67700f214b408284ef08ee05e223ac079017e1aa4296868321860d8c2f18475029a0514250463d8cb22d92309c0a9014e0eba286c1ed124111d6296847502d6157a1b1c07909f602fa167c0bf05ee044418b835b017e143417b8111062e0d2434180790a5a1934356869705ee044418d8145062e05241b18231059e132c27683e107ba199430985b28a1b0bdc05f8111062e0d24286455b888a2bca286c63d121601e417b811106360514296855b0a1a05e402381f5011602a41d7825d20b5242e17b8111063601e40a283170292249c817463d80f2193429686830d2e178c286c2f702220c6c0a28317029201e4296850d0c7a009c167463d83ea18f41d2447588ea13ba2a6c0790d6207042a648e186b6351a40cc2a3075d02fe6b680be90270e9418a477f8186354a33bc1bb00f115361cc8fb6817f113405f8b1b029a2d343bf8af2817f053405f8b49162e1dfc57740bf829a01e429686832186178c733854d0cee1dfc47e897d03da1d1c05f89f48cef2b6c484898b0b9b07b485b40bf8cc202fa2a6cb0f122e25d457444b38cb6287a250c4a10a8d1136255807887f3130458d436b8b76179c2a6435f8966128405c41fd8a6213a2079c215022e0c9a03cc07903fa2d3c079807903fa2d6a14bc5690ba109161f8843a81e70534079807903fa2d1429c8b6d210e2bb42568b5c83b3433458940f3852e01e607983f905ee01e44db892f05fa076203cc3f90c8a01e42988d191ada19da03cc245125601e407983f905fa05341af890b11b6248c32b84c1126d0d7e1af836a848b01e42b280f307f20bf417b82e7129a263432b814d1cfa269a079c3f90c8a17342988d1907f2091422680f305fa0b9c18581ed11c103ce226824501e6)) (q (ReplayFast.packedGroup 6 0x305a19ac17d02fe368419a8dae83e3360c0e681e50b5636cc6dd8593017602ac01b8d5319261b1c6da80d30d8236ac13381f11b2e0f7c2348454849f0a2c1338fd911ce093a87ecdad0462369275ac015002e046c75a821a8e5b1cac3968e4b1d52046c009821aa1f70dbc87cc15f02a9425e0bf828f0e650a5603682951e013c8684b8f2121ef04b46d65097826236b2757ceaf0439344614682931b5634446d44ff189223fc2790c1210246425a1f0c3e11e4143d602e8be717ca091c6a98da50062074c01c802f07c236c2879c59d1b7543c613382c0a1df0cac6d64ff980da3fe286cc59918324362876c49300be16647938da91e123b643628e5f08d236c46428d829833000c0078c18a1d73b646a550e98aae151285bc0691b0532de65b8da094a308c46d64a4f8b3e0f5c243842a8357109c1da817f035501f603e8178937b176c16a89bc93b327644f58393149d27661c6838913b1276e528838d0712276a526c5ff0481249e48f892392460e2485b838d124d248e49184f313d20e4c52641a78186069a873c4f301de21e2551caa310fe03bc4bc50e591de23d427988faa1c70f5c78a50e1a05a2e7a86fcd811ac6167c66c50dd809e107a39cc0bd0e7111be024864b0c9a11ba86dc04d022911be1ef846e8da3192c326801f0da1436614d8cf0a1a335740788c349acb43442cc859d1ac9434666e85971999433e09b8bc6a19711b472f50c9832a0142860c015084542fe0c98382836b06d42af50b787120e344eb50a981c605523c4c6a70f11429e1d283189ecb15a47b2509d8af2189a84bc143188e04f2848c229047d27be03a89eea11f0d2c17a8ceca11b10d42d7508b845208f26c8c075211d362e20986c88ce7177c33948018cbe142440045e78ad2179c6c4c24b0ba136166c48d911b0a099c6c54d9184d209ac6c850418c7241026cbcda50afa36c26c7c2290b6a190c19e4d899b12363c1368d969aff17746bf508983fe24ba756c5db1d5941f614282872116341a7dbc02b099e3edc28f4f6b9ed6095c8394f6b82a600ba407c5df083a203a065c285019602224dec1ff05010bbe17780e906190b3e16789bd0b7e2702752ccbb0b613266311830a98b707042af475785960f3238ac1cb0b0b0a3410d40f181e241f22b3cea500cd11be237841e89eb10ec26bc0cd08ee32620f4c4351aa903c632484f509ae192c32787150eae136c27989770ff21ff45af80eb01e216142bf81e90ace1ae4363806717bd1d5e26b86490c9a2c6c69783551ed6280a38ac4d70c923a145ab44f58aae1d5c14481bb0972135c25584f5086a32645ef8d63182235ec24280bd00b206140c38c691a8a316c1d18f1289eb135c27a84db1aa913d62a484d709ea1c543658d5517be01040334757837606d43ab8e2ea10b07143bc507b915203bc5964b358c9619243268b35168216ec59d506b805208b2191c2e90cb60e343a381e50645410e0dc8adca06b079477b4b2f8b7e170464d4b198c96193458c85bf0b822cba58cc64b0c9a2ccc2de8b388c7b229c279888e89af13c4073864b0c5a18a4324864d0c9e2c644d28b1b16be1fec07784db09ae227483d81af0c7a2dac2dd8b65206a21342188b7f0b5d40d6324864f134a18b43148631044e16c415882a5127a08ec8538a1e8c7b192483d87fb0c962d7c32789a50c5218c43458691094e213416690430c322d9415882af0ac618f449e901d143d2e0e1668225047d2c6607384f1170641ec32580e7163213cc327906b0b8243344ce81bb206941ae5aa89a3037603bc44d4b8381ce2c64279907d096e192c3168629169e1fa483585bd035e06dc5a884a720ea2e0c05c507d89e2039c83dc143027a391e1aa8f12963319a4278864b0c9a2c4c2e085bd16322c5432687d3096e129c25d907b0c9a193c4c58779028604f454b8355022e391c501507b8d161a4483d8619031241d283dc2cd05be21345f450438c921fec348862d0c521a2c25384ad15e6410c0d79075109a274430c50438d26410a83ac5fb16fd41ae326864f1126266c0778b108eaf193432787d30eae03bc3bd4f6f8cb63dba830c35b110530c63268c30841b08347f750598406413e2ef858aa09714bc20c84e6938b0bb418649619192258412589c4a07f0ed41478342a07b00b4012801f20e53f667ec8246a047193434085230d2d3aee2988eba808f011c74f5021809a139a80fc5e90ba12e5e2ef8b96a02b17742c850098a6213b2607c349181d40061558b7e9fe70a6410e492b8c6e24aa528ca51072627b27f6c487209d0ff601c83d908be0ff405e8d529fcb0aac1314fe38a5e13ba7f0d089155d1c661588602835706ac37a871880ef00cc03b4ce988d233a27ecc3ab057d3f462ce86c29f930f6c23f842a9f731ac429484fb0286157c09e84e906a206647dc4fb7832a05527c0c71b0e193d5e2ef858899372e2459784f3173d1c9624983e50715004664d842b0022005c39243278bae3a3a02bc05500ae0c9a380d0090e013cbe2ed82809e3b042c18e4f0b869e0cf41a0823f073e0b746014f05818a3f5c6a943e386c20f8a76bc9b7005e03dc18b4ebd9c523af2762c36106293af608584ff09d50f8e2eb82071f4238ec2c5831907c6013407b802e95df193c5774ebb9c52139a75cc24317913ade0d983a107953ace1038e8897e3) (ReplayFast.packedGroup 6 0x45e6dd8da70b32120c6c18039033202a40e78daf043e36a414f8dab21da32146a586c503063b646d0821d063e3c4a072c05f1b4e34446c184351b6200e46dd81171b7a166407281f11b560a7c6d4821f9e123b64362806683e336ec6d385991b060acc8768c850c1608ec36286cd03ca3b6438d8f0904e60b02072c05f0332039208bc3e500be06640728d83086a36c40cc805f01be36ac64286c51db20aac6d48f090b2643fa072c7dd1cbd037e0698bd680b31c2c6d3405588fa06642a281170aa9004601580e51b66004423e848508fe36e46da851b08a612ac7f3401181be36840f880d50046066402a8db9043e00446de845b093a02e406886e11b46406c6d5401181ca36cc02c8da70b3e01546dc821f052a037c6d081f1004600440be8c8f1b45087e02c8da701ca36cc06f8da103e211241ff850b1b7a167c10f8daf055236a4784870904f23d145278db50a8236c21ffc0b700b2369c02a8db901ca36cc06f8da101aa023c8768dab17d60a9414f81191b7a36a4376859f07fd142e02c8da701be36840f880d505620aac6d78da903060c846ad444980b2369c02a8db901be36840f880d50a3636d403785a1089236f41588daf030632a2224c5a100aa36e428d8db50a1601646d380e51b66037c6d081f10b3e087c2248daf0b960aa46d445a1816e01546dc80df1b42035404790ed1b562fac152829f023236f46d486e70e6203946d9850b0a361d046da405980b20a846d590ed01be36841568daf03060a9c6d4806d0b49016602a8db9052a037c6d08023191e368c0be8d8301ca36cc0f88058852b008c0cc80bb1d3501562d08da700aa43b47dd405580aa0a5418f8cad1b5201b406f8da1030a16960f880d51d810a562d08da700aa0ab406f8da1030a07c406a82950d7a0efe0368da906fe1e9a14ac0e51b6616a414a40558b42369c0728db3004606642d68055017643b46d58bd705420a566de85a5077d01566d780d501be36842d6900f1dca16846d3818500aa07c435e82951b520a9c22d8eb08b5b16846d380df1b4206140728db303e20c7c4738dab1b5a43b41188d831b4a00dc6a986cf0b5a1e7c13c85931fd516862d08da301ca36cc5f28dbd0b3e037c6d081f10e7e030c6c1473f830a00422d0cbe51b7a16846d5873f05461a746d7473f81ca36cc5f28dbd0b3e037c6d0818503e2008c7078db50e5a1cfa5f2c5a11b56037c6d0818503e2035415285a91d82116e015802900da01bc6d4845b1b692ece2cf80108b4343b406f8da1030a03946d981f121e6004222dc49704c6054c22d43bf81ca36cc06f8da101aa008c0cc80bb0172123c2458db9191636d2072cbe717ca2ecc1df8da701c603942d143bf9b062ecc2c985a1063e037c6d08321077e36bc6d6808f02fa368c1e08f0d183336a48758f08877f037c6d085a1064236bc0f88bb30b263aa47a0831f033236b460c8dab077e0eba60ccd831d522ecc2c981f121da30646784f4185460aa46d58da921da3fe2754cd831d52024c0344ea981aa027c06f8da10d8a3b4408d4beb81be3684011819917d52ece0158bb297d72fac0698daf19760c846d342938526046a2d6c1f10d6e36a4036879e8b4312342d08e4b0d96360c7548dab21da01a22d0c0df1b4200ac0cc8be717ca3d046d78f83013e05f46d180e301ca0e2c2d080d10b5a36f27c1c0df1b42035408c4f4181be368406a818302313aa606f8da101aa3d0415282a105460a7c6de8da71b5e36a46dd85991f7a3aa43768c449e83066424c4eeb91ce369a758c69d1b79086619082189a97352c6dd45ad839e36ea2d4c023033202ec77545a58b2e36ea2d1c5a50b5a191a144c0d11b4507c675881f11b7a0a447dd41f189223ac414480230052066405c85a304c636a41458dab0b5207c487e45a985c218022d1c28900463ac4015801d17ce2f947c180e50c0e168c2d44eb19b4e008c688c29b1b7a06642488d109b6f06140c08da11b2f43dc6d14c6382fa035400290f900c12f5e1528eea80131c2476c82790d8a10ac00480668e770c848158ff287ff3aa47de41999b0636ec0cc80c31fb1066639d8bd71b4e05ec0cc8db30b3a004414c83fe85273ac40344199852636d4037873b17ae369c0cc8db900d233d47a083ff832636ba149cbd71b4e1cec0bd84351b6201a401c86c70d9a1bec38f8d4b1b7a365c149828d1b5236ac1ff8c629b2f2f5c6d3817b0322064c8814d4b853643621ffc593086a36c421b8db71cbe394c22e84ab110a352c0ea8d970b8a43341ff4d4b81660544131473b812606646dc84851b661cec6a5419997ae369c0bd8199033636843858daea20732dc6d7473b9db23b440508bd71b4e440c2c9821b043a004c0c88da1064236bc0c6873b1b45440e0498bd71b4e05ec8828daf220636e40cc870b1b4144160cd8db9220712043928db4a1db03146c14bd783262f5c7ecc1891b451c8614887209f77239c6d54bd791ce02cc6d58d831b5e0ed414780c314a236947ec826504ce3eec6d448e7846636b2390c60b0585073e02f80b91e4e0a2415682a31b52369c6d581cf11ce086c384872117ae172c8768db49fe3066c7f851018b5643fe24d838a9d9f034c6d54c17832e04925d7c2af09361802473c59d0b3236cc5d78dbc843f060c02a832111ce3c0435e8ecf0026087a473c00d001e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcb61b08529021613a432284cb099a429a194c5db20450c8606e8156863703740c4815681930324022c04501110c6637289e485830d84497429f9a76163214ac5d90d5a14aa144c6ad1d99093e2ed82012165087e5c08fa11a763e64858421d8a12198433e421b82460bf4850420b8ad617220f8c2f50696041c18c41cf809604fa0d3c1ff181d066602e82af0b71046624a8f36822f1a341e640e5881a3f8a050c36117d9027e29884e90872402204ac19b0a89021e1058113063501f62f0807880cb1a3c346847b019a021a02cc6430c6a0cf202ac2b11e7100460b0903e801b0a9430b82e4800b11b48268e9e800700146d3800d000601940088199014236ac145828f1b5236bc0ed837f1e76096c0ae852700f900160018065014a3442001c06501a2000c6d180551b66039487e8d83014236ac02c8065017602a40cc82470d8a1b34741871b012a36a481d80051b5d0256366871b014236ac02c800300aa36cc03280bb0dbe36f46dd860b0e421c341d986131b5d0166001809f0436368403280bb1b060c7c02c8eef1b4d01660328d8301a2034c10f8da280ab086c6d08065090a034402a8db8801f0bdc18d4003822e000a006c0d100c900160e6824e800700340018da7077e02846d5821b1b42019405d8d8300a63a540188005007200dc35e8db11b4a0c7c0e74003801a086c6d08d83001e0ecc00186cb012a1bd46d1817d02ce069a001c0650176360c6a981170006016204ac3c11b59003e006821b1b420194007809500b1045e032821b1b4202560be828880b302846d5821b1b42269c6c1400f8436368403280bb1b0601b404a8da920323bba006c21b1b42019405d8d831b5e060c02c8fbb00ca02ec6c1821b1b4236bc0c18059022e086c6d08daf0306360c02980650176003439986c5001e36c408c8031006e36940e7c1d300ca02a40528d83002208b42c9802f15160f746da87451b65046610d8da11b5e060c6c1805300ca02ec0068e94801f360c01c8118801b36bc10d8da10006003c0068da502321b1476c821914a2369a08cc0650176354c6c1400d80ca0a246c1800d0436368403280bb202e091a08bcdaf00ca3b3c08b800d063e086c6d0818300ca360c008819901a2368c1da8119159e1bb40af83710529045e18f821b1b42060c03280bb1b06014c39986ef043636840c180650176360c0298011033203440698da31b560ed463e90fb034d02860698064812313cc54b4065822e01946d9805f012202846d3828d1b0643b40298199091a073c05c82ab1b5201b40f88f0119ea321421a8db083e3073c0328db300be12340cc80b9056236bc2468199030e05fc6dc90e91b45073e6de80651b66123408b80910142369c6c190ed033207c46a58dbb0e2e073c39083911b5d045e0328db300be02440508da7051a360c876819908fa086c08b8daf1e4e36a410e8dbd086a36c401c8d530d8a36ec76c85991e11087610e8db9012202846d3828d21da360c10d81171b5e01946d9805f17a5087604880a11b4e0a348768d830436045c6d780651b66017c0cc8489090236f46da82b11dd1086e00881990439019600881990436027c032821d9e42049210dcd83012243b40508da7051a43cc3614065812202846d3828d1b0643b40cc8da100ca164c10d8dbd09221b0c2428db921d2015210dc0910142369c14690ed090e2eca032c0910142369c1468d8321da014c10d8dbd0b3e121c3f880648437368404880a11b4e0a346c190ed033236ec2ce87f11c361d143a18db51b72015460c900118da009c25687c4814302841538da9055e36f404890ed1b0636ec3058a511b4a292c04985cb0e2e36d467a8ce9190a36c2050c05d03323ba46da821b014236ca10dc05d03321092050c05d0332028474d8db8814301746dd80911b06066405c84911b7a165c1488db70e89024e14590f0812336ac6dd8eeb012206642cc859d1b7a36cc15287ce8123360c049805b00ba017c0488da71b6636b411a8da5039600dc6a986c51d963b6410d80a10851024e775829f1b7a06640498d07017236a410e8f091db21b1485b40938536360c0cc80b708fa024c36184991b65024e6c1809301210a7e0cc80de852b05541b78396843f0cd418f8dab21da00440cc90ef1b5e0ed410f8dad065e0cc41948da121ea318c7a7421f866a0c7c876801106de0bf41cb871d06e233d476d90f5067236820eec1dd066608b20f8d0ed10a5045e6d08183196d024e0618d96812336848768dab0332087424c8db30126023c04881171b72108402e8da70b3a3ad4396842a822f36848768dab0332087424c8db3012607c408b842900ba16746d341f18e5609e472586cf03e2404210ecd830186368c87b8da121da36ac1508da7054636bc19082a51b7a166414f8da91e123b6436287051c96023c08c81f1800a019a08bc199017643b46d58bd71b7a126405c8db309163c541ed8db481cb10d46d88d8300a6017c0cc8da71a2203946da81171b7a037c6d5823f190a1b1476c81f11b5e08746d190011b521c0c190812d1b4108768768011033205fc6238cb683e3066402f80df1b5643b424682b116fe02e43ee8e2f1b4612ec0f887271b7107c60c08f42822f03946da805f1b4e34446c184351b6212340cc8483022e02e424c80bb01a208fc6a58da302fe05f46d7832d1b41) (ReplayFast.packedGroup 6 0xd7a3c5c01513611dd600a87dc874b00541d24709802a35fa31fc0151f31156600a8fa688eb00546834473802a3c9a22dc0150e110b6e00a82da836300540d84421802a323a1e4c01517a50efe00a84208173005405c4387802a38ba017c015005d0da600a8e28853f193c14a40fb85ee0d8476f40b1874e25a477c40af8486338202fc1ed077d01762f080850509016e1c38bc0804f03dc012c0151025008e00a829e8037005408680fa802b005400d8369140a006e01187a1002a0b443ba836700ba08f400d82070f160794159826f04860094073830f08b60ba43d68eff0f39009600a836700ba08f400d820719e202c200dc023015e006c00a836700ba08f43d082d1004a084c327805b00bd008e3d0801500b639ec01180270c9e017e1ae863f02820054802805f087611d423983c8804f008c3d0801500ba006c01282d106ce084c11e40239cf6009c00a805b0046006c1b38e3d193206e42ac8114804f005402e835d004d1ec61ae86b11eed1e8600a805d1bb91e560888d230c8a13a23bdc5ed0fe51d962918e988e9f07fc69146519c3a37dc2ce8e18815b04446334015802a0d54056455980be13fc7c443a7810a178414340ad815a12dc00a8361016102b60569013002902be28487fa815b1e5432b87b10fee02b43f7838d00be01747b885b2815b1e5432b8f8a811f023c6a940a582062aea013c2070479005600a80270fa602b4052805b09fe32640a08105038d009e3d8805d00b614140a0819d19be009c05785051932039c66440af8a0a3264085877a804f1f4c00aca050f62016c00a8027015e14148628140815f1ec450280150f421e2c013805b015e040c862813a815f28143f487b1002a009c3b283b8804f017402d838506760e343ce40158ca21fa426a874f0a0a32644d3810300b6050473e805f00ba016c0138ddf1c0a37ac6cd84f51b9a2fd400a8e06804f193c05780ad074e1b4c802805f004e006c21d84ab0ab2161c20f474f80b619443f4850509aa269c02e833b1ac20e143f7874f096e1fda328ccad0f421dec7e686511d151e8602d83090f42039c68887ed027e13c46758b0900ba016c1a082e70fca0c2a656ccad1d1534460738cf18a0a32623d0c30909aa28143d08ceb1ece1fa44d3c05b134d33ae50287fa934f269c0a047a189e21e8266fcceb067532de08890090c8a0c5a4d3c1bb134d28167ea8cb7015a029402d8509140a1b7a65bcef3016132b632b8794995313fc31f437186ce0dc231fc10b06ba18fc64cc05b027d18fe76e864506ba326465442a9855218fa3bcc19d0ef132a62d48ed708063af264cc2f91db9322e2ee900698fb103c1924c6d882613f472e868d0d1e3b0a633c53109dd246631a863709fa38c2438c8711231318e3d3828098b73ff44cd4c4f89ee311e29484ee986338a42764c19971e2e8c5d08fa516f919b6217866c89d7042427543eb87d60d2a5f6c7a705052bbe340864709a31344267802e87d70fac5774beb831a071a5f3c35d07952f967168b6a97af354c5e6803500052ece24b8454975f064c1be90a880030a3406280011e090bce0628fd71909070e17983d3038601525c0c0510e152cd649f89450b7624ea58cc18b02492ade0bc8527156d2a7e2428a9e959f01b41458f00953f2f8c01c856691cf177c47381a51f312a2e32284cb099a0e946914a518c72190c2d8449589fe1252527c4ff01c9293610182d5164e135c14348e791ce1622525c02b004204524d3c01b0046269a473cd3b041e1642129c8e704a5269e08a813e921707cc100802e91cf0e241c988548e77030c805418383061cea469ca9d0bda2a7a429c1a31ea91f3e1c48f168c7f18e4318863f0c8a3c3a0efc6430c7218fc32281df0f4e3f942d8450b81c6056a084c0f9021200ba24ac5230a150cc60688494853300e41984219853208623e2c44f1f6d1d1606280688aef07147dc40bf8aee02fa2d4c4ff0b51150635885408e87178485243298d5e0ca210ec35904391d062d58bae801b034c00644078a5e101a39fc36121111cc658c8b348e5b0a8c6f84721891638e238ec49720c51c5e1a88eb68e17148c69840c982ee032218dc16b063518ce319863b0bfa16d424d86811ca61c6401d40e186020382384c4fb19bd1c16082890a8e070314649451d85fe1472377ca4d047d1bb60258e6886730ce4611407784d201da373c1931e4d1b861558cda821f043c07e8a068dbf313c5ee46c38bb630c235ec07908db178446942d988da0b6230bc64b1ee517260ea8fe48b73132473a45ad8a121e222d4c109082a13aa115c22b03c516963588ef51c85168620184e68aab13ec68a45418a5a316a295c5eb0c19146e32f8e5c8a0f141c1b6867e8a1733946748d308933192c7ef44958922015214fc1f7053d120e157823e85131934144421788a61adc1c1411d823a2ea42f68baa823b17a42f58ba6802b02f40198d530d8a3b44765806b00a6061424290111d2a005408e821708550d2e1a58ed7020e39ba23ec07504e911b624888831a8e034402a445b85d60c3a229c2ad045911260c983ae885308bc30c44258ac63dd21b8c1c306e10ffe73b8d6d0783152c1dc43bf993216021cbc0590b610b8e1718e6286e30b741e9433582fa06a2199c40f202905560aa815b032a147a198cd3d1d021dfa197cc671bc1)) (q (ReplayFast.packedGroup 6 0x2b1c5488ab5144e2b22080c5d51091016602c84b702010a7e341829e867b2ddc5ce41dd89e62c52080c1dd02022d3a110c4ff1d3a222c672410182020d5419e839f0b46041432a84f11a2a319c31b84cb082a16a411087a08cab04042d1835503ba13fc2dc853f103e38322d1c39f02020d54730833d03ba016444a81a30aa214dc5c0881e873f0cf41aa810103ba0e7c02c85a3020a35b42788e9d14d214fc40f83891c0e2e0c3e481428b470cf40ee8895104629a219ec1dd073e2aa2080c1dd0202076432a410183ba04045ac41dd82020e7c0ee85bd1ada2aac5a884f109e62c5419e8897029a39d45a384bf1eb10cf60d183550aa20ef429b853905662d1c11f824119ca054c3858221126d07761cf85bd020235b45558b5106aa1b742788059170616f41cf810109e629ac58a83890c9a399444b810514be39d409f8143082a18dc32284cd03ba1f2419e439f80b20e7c1ccc39911b10e7e02c85a3073e016416f871706a22e0c3f483ca873f211c1d0839f00b20b7c3578e8f069e0f4c068896908421a540dc8c3890f32d3c40f86a2908f0d3c02c82df0f171abc08b86188ddb03740aa45a387420e7c20841f9810e07e2276c4ff0b6216cc32085730ae210d427544d589fe105421d44d388060fba087c641021e027a208c4a7097602e21ddc51f0d26191a089c42f09a6168a041c4590822020c65140ff822603fa170c57305c10e5e0ca8544867314c4320810f09d10b863208571021213a213ed02109d1075e34a868f0c3104ee37684ec8203016409d84b7020104ee1a783968203040415d82290cc60d541808bf503ad040615d82e102760164331822906aa0c0419c83851706424411e82b305aa07941d2810104fa0eec423898d118a11f426a897e87770eec0d1884485c30c2417081d780b20ce41c283550276198c11482bb1706424411e82b305aa0794080827d1ada075c43c8a9911ea11f454784d58bb21e04206852f1945075e329809104ee2a9426481d685c3016419c838506aa0b8209dc05906aa04ec1cbc2df21210ce61aa82290cc624f46c7833b14a2126c0918097212104ee09d805885c339cc848413b89aa0aec114866306aa0c045c19091047a0b5417083a506720e140809039027613c45f5814282770acc09d8e7312d904ee1db8f9d10ed040633180790e5a0eb40918341027604043c5433986aa08a43318d8f067610c464742a3833602e2112c0dd02b501661cb85bd0b8201645b141dd844a08840ee802f08060ce421d40598cc608a415d83550602424411e82a31216016406982e480b3198c1aa8229212224ac32180591e160e8421880df163924b6611843a872f0e5c5ae40ff81fe00ba1cbc5bf072e2d6241bc34f038a20da2d4c23f21aa41121cbc5a9072e198c114834f0602071415d892b0a0a190431d862d047a1bb40a14397872e16a2445c40302110e5e15d82290cc60d541809091047a242c15184b905c90a8e33182a3054a0e5a180c301168520de35883cf07420e7c1c345a9969e2d742d48fa9111620dc2df85a9125a2d620ebc64d0d023a840eb492d8452198c0dc8351212208f4168892b0c8218ec321862d0ae601641a081d720ae04840808ab692570d4484882cb04522c02445c5bf16b20d5411488370b52222c4958d6d09e213cc68a8b12911734748484837906e16fc55c483786aa2c24445838504522aa433182fd0682048415d823d12163cc448d45a9906e16a45c685bf171224b4598c399069e222a496c5bf17120d5455f82290cc60aec17e888b06820e14090823d12163cc449645a98b522d7255cc399069e222c5ac45a98b7e2d641aa883711160e8c33182fd04520d040908229160219044c985a916fd20de44a8b730452198c15d8ab914ea20dc4d982f5069230c41a04ab997820d3c114866305760d1c534834f04522cc4848823d13420acc16881e51572231a618c1f118610d1e17a834717a6036c1a04b3185d608a43319091047a0b4416581e5061e03bc58086410c7618b402c81d7070a16a45e4890d04962cc2580c6630b622c042188602986330c4090802e991f048c05c4c31844207d411e41f1840a07c25fac3a504792f4e1d28e88978329a44118aa8906f3bdc0f2883696ff434c5894b7396ba2c262df8b5895df22bc599907113812a2e34a84e68a830d9c2a044a189421fb22d2c3670b49298617b835b1dbd116e1b3845a940f0e4c5b94a05838a34b22d2c6b11ef915060e085a50a810b661b382d8936f0e145f8432d89f60cb2169c2c505a602e22aec0a90ab907e60fc8368824b050c09f81af0249026e16e809a802b00546184379802a0de24d8c01515dd134600a84d087d700541f544eb802a13aa0e1c01503851bb600a86ec934f0054545490b802a242a084c0150211239e00a88e6821f00540874331802a0cc2373c0150dcd0d2e00a834a8b4b00542d242d9802a0b6204bc015012d0cb600a832c8233005408c4993802a281a171c01505c525a600a8ee887c300541f04937802a390206fc01501bd015600a8054909b00547b54813802a264a3fdc0151a75026e00a809a8fef005475d47ef802a41d23f6c01520e51fa600a8b7e8fcb005470743e3802a0f8a3eec0151dad087e00a821e8fa7005442647ad802a2982250c01509411e8600a89368f3b00544db435f802a) (ReplayFast.packedGroup 6 0x1bdc67a87350e461d142e185f719a213bc5dd81e50dba1f5a277c2b3047639646c982671b31043618a831d021a1e7200dc01b0f3a0c5a263c46500ad05960b285b287630b7c357888307a606341d88227047d0b8e28f8637106909d652b8a5d14ea40cc53c41bd8152029c05581bd07620b8a02bc4b70e1609d4263805700b2194c6b684ef04a7094c1dc86a30a96217441988a51ef621aa385c275098e015c02c887d105621547bd84ef10d1131e25b827500ae016426384ef86c213ba263c70b04ea131c02b470b8e1609d402b80590e6e38ac1d483c70cae18247e9838d07821a847ca84890522031c0cf84ad011a1e4c3b687691d2d1e4e1b082b5856a2fcc6fc473780b235b44918e6513ae28b457488da8e1709d402b80590e02131e1b084c6838f0d840e347018d72195c048866e8d7327a486989e289df1b4c55d844901ba17ec1138ff70749131e25d81c7821613fc0a1813f0316071a224c44905ee1b4c66d838285c313fc0eb84e909de0b8431b908c873b042c73542b58c9e2af44b2427580ae23841ad9061031a0b7c11f8165844e1042074d0d313ed015e02c8057110a400c1f880e902ca09d425b8657114219bc547896a84eb015c0749003080a105c253905309760c9c2fd8cdb0942228402c888520060fc40b283270bca12dc4bf8657215d05964a3883f1e0e22ea074c05720a6079402c80e90e8e216a074c05720a6079480183f1110a22843a381e500b21f6446a8f0713e5015e15a805702ca03a425b86570cde09d445e83c1118909d64d0827512de3dec7e9895d0a6e01443858c5a84eb195c33783c112d9059602b884500ae0ad44d084ad01d2230c0b28f7b17e20e744af416581d212dc0b28f7b0e0225720b2c6570cde059403a84f1154e3ccc72d83f10f2233947fe8fe882cb3dec5f8839d12b103a602c894a80af015c44a805701d23efc41840e980ae016442d405782ca0ad4256827505d2164c30483bd0b861cdc715830d09e2039c07480ed06163a7425b80570396079c83c838d11ed015e174865700ae0c8c56487bd15222ad455f86b9088a14e4263850e877b3efc47e8fbf05d2195c715830d09e2039c1858e9d0af2189c25f902f064623d447c8b6d11e509d616f816503870ba455b830a82cb070c256805904ea27e446e89eb00ea05940d184b7145109d602c88d700b212b415a81c303da389c188830b09e219a4073862305ce3a742c183f1189e13bc13a82b303ae17ec2f284f10d423fa41c289e7126210ec1c185ab19b608ea13ac27508fa05841de89e083870ad42568059142e01640e18aa71dee1c0446841c380b207b40e189fd1cb6090c77b830b13ba0b9c1ce8382838707b416f86af1e660fc41888e2701ce13c427781d70bf20d9c0e147918b96118a380c39d17e10ad62568893056a210c46089a112f601644a48f7b12b61c046b684b712d51c0603a86af05be0e7467c83d0873b0e741cd8410856b224c02c82b510b222247df882e856b224c25685930c12016415a85c315be2434504872900ea0ba4367830d01da023403383231b1a0d9c54d42b5912612b42c9805915720ad43a3832311dd0ad617788d513e6278c50687930f2207b403a8ea304ea0ad415b8f330486092415983f707e6023479187011b0e36341188d849573224c16f8ab70e8e01645014ab783ca2a62553c1e511d92a661b38240951f13cc4cd4893912635b42798a8e91db0d9c16f8240912723b46b684f3096e224a476ca8501de01644768a1691df23bc0f68a9a92d725ac1e0898c951f12dc4cd43e385f60f8a545c2e91f0a12fc4c2413b883204ea526c5db14991a6e34d856f8ade0a023e4cb390f922e4a535c0e702cd0f067e9838d0781260e27d81051306319a528c207058126be4f5885f1cca28a24d5cb710761260e0dd878f18e121be1f886c8898703bc261886e89c7138c077894a92ff3dbc4ad436381660e741b1496583be0c5249bc135026e0f3a495c2a5047d24762048324916726843f485bf130611144d5488b84820cac11d44b58bba12d2424c4130a5213dc31dc63b1166139a090c1e50c750166445812100b2212444b413b8a621774645901501fa04ea459c4cb099a1e8244bc41309fe3eb42b684cb1cad222e02c908f112e222c45985bf133d23a61c28ec6912f225c45985bf11162c5244bc8b3111623a42df805916c20d5441b85050bd22aac48e83f11f62424c07388970376050a48ecfad0ada41643ed891c91d322cc44586530b7e3a2c5a848d98a5a3eba459c88b1166048446c8b67106e17b474688471fc123660908b62916704841a6488b82420164424c6630452294c7e3849b0e32198c1148b751279211e17e8a929047190c2b085d104962a4c4b247e9930e268422289ae8f9341c445947a1841207dc017463b8b1a16443208a8a8b1702a405b84bc883b007420e858b02772c8c32585890c8218ec31a813a8e2f03f4804470989e62baa090c0590bae087c1aa81211cf6037409f44eb882613fc27546d7897610e40a1813f0aba1b5a1d0c3510742048c19d46dd89e6299c77b899a8cab13cc44987d9133502460488aa68bab064c474456fa1720a0a275cb230b1219042b784ea8b1716442c5841d0ff516a620c8ebf209512d62c884090e11128e25a84a30171168e05580b5038d0cc6198813c873f))) (q (q (ReplayFast.packedGroup 6 0x39d2043c00f0bb6011416a84ad010e12ec253869a810f003c256804509760b5400085db00b2075c08981250402021a022c4ad0089021e1b480a0808b003c02282d50002176c043807f03ba194c0f98369013e03f448584031a4e1fda043c045001e12ec0008087040242e40f983690111028657c84ff0b420422044c4bb05aa176c0a7856f03ae1e9c2d99081086a139a043c2d50bb60772022c00f09760b5400085db008a07fc17b8087050e1d3c0444045801e129c25d8001008a01fc08780a103d6095c0f982230606078a0f5c7ad06d210bc20190c907dd0116000800f0bb612ec16a8125008a0804253856f03d6156412a8c030822066c028836909fe04f407c8109132610bc26941eb84020da4074890b132610bc20183ef044201ca022c2d50bb60a1c11d8089008a13542d582e0800312b400041a9903e2d3a038d05b028a385405c4001801e01c439f800f00b206a425d800083530b542ed8b970406044a000c00f05b212dc0008d6d0352079e33485bd136613cc4c741a9801e12dc6b6800100b2176c16a811303ca01640ec85bd0e8e17fa089c23b0d6e0a02000cd6d09e2003c253807100fe12dc16a85db02d2000408981dd03e613441cb850c822705440504001801e35b425b81d90b260b542ed82650c12016429f81130752077449181e5000225f4279870920662d4a000ce031c0e367411880011be5044e00784a700e2044c050416589e62852089c14500e1028616a80b90bf6089c0b2823b085e0524485407f80fe093a038c4bb094e003c526800f096e0b542ed8059014206a425681250ade0954038822d047607946b681d90b7a195458a4071801e176c16a84ad0ade090c25b80a105b2016403881e5022617946b6809103b219543f9888d141a42f4594411380e2079400782d90352194c2ed82d5095a15bc12a80b9096e0284089890b02a203a41c28d6d0caa25f435141138ae210bc52585af0b6618dc11881950dae288a038c00f05b206a432985db05aa12b42b782550172028411d82870112007401880710b5607aa038c00f0bb60b541438071047612dc34186190d16054429f8d6d09e202440ec84f502260b9c1bd800f05aa08ec10a84b704ca18240f3865512fa36546f38de3071e3c120f3c0590afa119c3848e5513e506a600782d90352003c25b86530142079a0d4c00f096e12b402c865305b2028416a85db03ba04942b781e515ee098c3d381d7016615140d48d6d0caa25f449186a283d7349c27a41dd98c608ea0a7c2d50bb60a1c14181f315ed049600f81f31c1503a6015801d0fda09540a780b8808f07745a8400f801e03a4023810d8bae14c47268413083a190438b87fa808f12dc074800f14a2011a076cb470a722d42023c0e90c96003c2eb893500b2011c32984151ada248c35081eb0bda16644d0907912ea0ffc51640e9896e003c09280471ada043403c80ed0ca616e407488791cea16f455589a7049103a602c80e904ee284a086c125095a043400740e980b203a2092c00f00b2094c081821106c20bec13a84f1024909d6007805904a60b0402384ad04e6067425b807903ca0844173846501da154c1ba827484e70d840818b2084a7003c25b8079008e194c23281e781da35b402c86a103d616f42f6859903ce28d20f5c5ff049213ba0b4ce5f19d210ea076c05913b216f44ed400f896e003c07685d709d503b625d800f082a071c20a8047001e12b46b680ed02d201642de81eb0bee25c41cf8523151505a6023800f095a35b420a80ed049205a4563424987820c8c4da4169808e12b41de897281db011c02c80ed0b7a217c46e8a2913f2330c4f540ed8fe228cc4a889ed13f628ec46f8a2b0f3621841ff82ef00ea07b423e81a307220e3c13981691e660adc2a8824901da0fcc29d872e81d328ac2de8a28801f094c36e85d7043e003c02384151ada12b436e83e304a6175c10f805901d202440f5c38d210617b42cc81e7a0f22682074c30501aa1ae40748a93141903a627980e90f3228b44a6885d0f2e236c45f85170fb23d2c0f581e71b22061c2408443071e068439743e38bae087c02c85ff07c619a41748323061a439c54e46dd9ada10541298059008e194c36e85bd0bee17b42b488bf0d4217441c2824320b61bcc4518b2514522a144d946f389e6152c5048f95153517de2fb890115911b763338c9b0bfe1bcc33483610db91bce3338fbf06464392007c20701ba003a36ec2f708921b4c16681f5042e08fa334d0d7132117fe51584f31415094e6b68667082a01640238653124e1a8412985bd0bda16642fb85d7043e17fc83c83e3134117fe35c88631cca28b22fbc9af17160f0456442538cce194c49386a109de094c7328a2b00b629da277cac109e6234a20ac04700b20d9c0dec2df048208fc2ff82af055a1e2a02bcbaf03263b2418b4047808e015c52f8e75082a18dc1b484351359043603c8059037a0432263c111196e0c5c171c41508061e7215ac10509fe39d42668124821b14c452f810503723d340bc401b821a08140fa801a835316cc72f82e2808f12dc0d484c700b21c042638667095a35b402b807900b20ea449383b710e20b041b08047056906a602c805700f235b426383a90c121c04334807902be164c02c8667124e39dc35083b9076e12242a581810522031c43881a90de6) (ReplayFast.packedGroup 6 0x389407390430121070e0dc8b20808f04940398047082614c40cbc67b0c75011e04385bf020e011c715411389fe042c34a8e7e820f0494039852d010e016428281bb02ca039c07a821f0d1a157c29b8441210e2682043c00100b228740898197020e195c00080871cea12fc4d182e916ba189c2bc830a8227065c083811300020d8426380e8832f041c8238087822600040434107822601cc08384ff021632a41b081c701a2050a0b9c7dd00520092089c0590002287402c8001022601cc4d182e91ec605960dd8505029f3c4c09e41138a0a016408981031e263e5a089c125065a027c0008112824b081c762864305f20bec31f853c813f01cc07c809e821305040878c16813f01cc04f810900b7141402c81210b820d8402c8a171552016c53480fb12363c4c806819d0281042604f850500b201cc0908108804f0d840138aba82430d840e287b117ba065c71e410980022d741b0800100b228745b38aaf00b629b455d86d301ee07941d28f33085e091204fc073013e03e62b5836101f214f467684050f39041e000834c820308140838cce81fb0fc484940f98412082a079ca1509e6280a074c00f1c550396073876481130224547898c811313cc4c540879c5a38aa039c087011217740398e7b0b5101ce0438089081e0c942b685610666079400084ab110a12bc24f807300b2082407285bf01d226844649095203e1f6c1218961094225ca074c74710c2282c2ff84c281cb079407288cd1342271c84a882281cb039444788a71ea62192072c747145e283c27984c281130004043808901e603a420980f901ca2684843884918b503e642480591436194c2df8413210e03b468c86951a4e18ea074c001010e0224079807301d223344c3884f0fd2258a079c413099212547b6872681d300042098059143a039671582e909e204841854089811203a40728059129626842f48611056626843298ec7070a17a48418a0512d903a607280890b7e01cc043865301d203cc71584410e8e22640f285e91d8e1844841839505660d0c07c8a9910e903e626d8467110103ce174886d0e8e07940798b3715c624444378f0681e717a4763861121060e141598a05152d03a602c80e5011201cc42d80590ca6286c02c85e91d8e18441c282b301e623543ed80e881e721b43ec862311ae099c80f40e9940a278a072c0e501d2195c857898a81d30ba432b8e2b0e8e110427881e501ce0c8c0488367047a03cc09f40e580b2252c04485bf010e0164501885b02ca138c26183f103ca1b2450c408980b2000403980870112129450e89a31c561d1c0f2889b09e2192c3338a8512262cf45728f7b1e0e298c1f886830d92163421d86650c861ed2044c08d0b16359c04480e5132a3d4c4dc40e59c5618f43a381e51c562a144898b3d15ca2cac783807507820fc455086c906ce42646e7408992aa28bc07e8a0e810f016404385c1011203a450b899d1c5613c407240e9811201cc04385c100b203a44d0894f1302040469a84630a6e111424a89a881d3022407c8529094a021c2e0800100b2285c4c284410992039c62783f1086a15dc08480e881f3022404385c100021c9c24a8125169d022603980870b82016404f8089118e26844a786570bd23b1c3ed8611070a25c41598a048113027c04385c100b2285c22080e70a0a000402281c515b9021e0448087000214bc20680590ca628744d18b5d05d21d1c42b909c8113021c000865300e6022446689a1130e27044278f0700ea15f42318e5b0fd2172c724849481130004039808700b2194c0448e2b08821d1c27880e71d3a03e42be8b5c81f303e47df8941120a22b449440f99606053c457408991c628dc43289ff148207b403a8e5b08c6172c222869f144a14dc24a4087800201cc04384ab013d021e0438089119a261c4e080f9132902261748747011207b42be883b2126244a043c059146e0164471808710ca40c44ff414f9e0e24e2072c3ed01c903e6818884e81132ccc43688ae80e701cc04482d10b4901ce04480730f0a135c339407380e617042df809f0112000402c814f01f22d620a7c727092a049416889b30386285a092cb5b15da2bfc5a24073813e0224000811301f21c9c24a807316aa2d9c5788b4b06ce24940b9411396c616f45ae40fda0e2219204fc001001e35b2044c09f011212ac07e840d09fe39e42658fac81fb1d0c3298667000219bc0f38b2f0f9216f40924089811203f4209878481fb027c07e40e98002199c5838461000203a402c88b3067a17045688323147903f600080e916c617045ac40e980b216f42df80fd1381022604f80590112080c3c284d701d2053c1598001022607720a7c27f0d6e08ea089c05913b616fc7f040e9829e129425c80890f0a027c0d2863f0bbe080c02c80e902260e1415981dd80020edc55585bf155d053e0448785013e135c20284170bbe080c0d2864b0cce000402c86b30b1608b411d8f47016a0ebc0a781e10509053e42685351f6504965778b8c821f050c06d8140821318dc320902481f3127c27f8a4f1cf203e4265890b0c6e04241118fc320c613b207ecacb064628da04fcb9701130004022408780b2283c2e08a08808b016402285c1155e287419189a2808b26745548323142d003e71685c103b1000600782d5008a00042ed8059010e01fc08981f306d2)) (q (ReplayFast.packedGroup 6 0x20e4284878901222f7406886de81470904105823c810f003c0ad81f5040a021c022891f037a0cb2043c08702b6081c10281f5001e04d43ee8045123e053c0f280a3065a04842f2810916ca158c2f6858301ee2cfa084c4cf005610bc2d98169045e075c0aa40a3808a247c08480a283c3011408e8ad3210628fa09ac00f02b6081c0438045123e053c10281e509e204845b48f330bda40b402d800f02421794336831701ce04d431284df1635053e53f8a3917420bc40a741bd83d61f720adc31505ce003c022891f02b505ce7bd8ba082b729bc57a8920829f29fc7a4893a80cb019448a413586ea29ec4398c1b14a9021e0858f1d062e07d432282fb010e142c0f0852302aa114482a412189661a82080c2d50481027e15082e4812302cc02b86ee80cb2cfc7a48a6480af02cc05382e4801f003c41b800f0a0a0482007c35b00ae03ec013802d001e045c77f400f9952015c28c8829001e03ec080835b004e1b4c55d836300560bdc0ab8065005a039c04f8091000203b408b8383070a04262598108822f3b4c72c823e82133b1c5b440ed97ca2d045d1906d1619027e1ad809f03790246022805706b6146441480ed0da6079404840ed86b63e4402280570a320d6c36981e501da2d7a07bc3f5161503b67b48b68812304743068bab1ed22e8a032c44f08021dd4032839b0ead015e080835b00ae069c7598c0f1f5239bc17a8f7f03ca07d407b81090d0201140768135022e024408e8b07163e1a841c282890566184416b411780ae3ea40808c0f03ea0d6c73780f7021204d40768f7f008a32a434082f51d66024408e8116826b07ac01741178c1a0c12048c2df1a8e0244441410986b6015c73780f71f52056a076c35b0cc608a415d8346812308fc09a83370645015e02b82d103fe042202bc0ed0122040402d805704fe1b8c01580450146047425986a1070a0cf2084c0ed0202016c016805704fe00ac1ad823708a60a22076c10100b6015c13f80ed03d600b4268802b01220d6c039831702d205543478c41021103b604880570dc632a4092810100b6045c0f281ff029e03b405181e305820b147b440ed8002194c3358be503b203b43118580829f10bc022843b03c63ed4160411780ae040402d802d01220d6c7288073022e114c11b83c50786042208bce5106b60c74080805b005a05cc168814f022e0b1c0648be682e70244080805b00ae394403982e70dc632a4092817300020b84051417384922f94076811d0c1903b60ec865310e2183c0b98b4901da25f42608ef0849314fc2fe8fa3064901ce3218639085e01ca0b9d0871fba2e442798b3680af0d6c0b980570122142412481ff02e6040402d82c309e235b4051802b04ea047419ecf51051338245f3427582e6040402d802d09a202441ad842f0ae20a2418b86390cda09d4820902518a62dc40cc849d0d1e30e2144c135126e0f2c34782cb045e1bb41ef82888493040402d802d05861344048835b063a3944497824903d604d449b83cb0d1e1bb42288f46858705cc161407380e619b2161c10100b600ac0ad424984921c6433684530479093e161824e81230d6c04881bc865b291c19642758c8618e421785af208209d411783cc865b12cc3514325948e047470f432383ea193c5e983e112590c165868ba3175210945a042e1858a0b0216bc8b908fa2512162c5bb0b8228fc78d8a8285870b0c07685bb103d0b0e07685bb169d002e217872507d219940058646822f1a3408b40a3928a2eac5448f7b1489002e01d800b192e08bc05142c194fe3c6c51c41e383c6290a13fc1032085078e78d8a86822f045c1e980c903c609fa04fcbf106ba0b7c11f82ad11c206cc0fa86af06e2012c07b83a5017217e418d81d7013d0aa606282c30756354a14dc04516d1042608483ce851315c42d990ad07dd0a16331893c84eb0ac44d54253818606b2127c92516a9092605b8ba4848b034425e42238cbe0d92110c811198a1d8a10ac24b0ef5082e150822c8403175c71d403f817a00fa013c2f7004d077e31881de80ef02f403b41f38a621e520f5c5250f89079e2b6891c83c70dec15441e18996101a01fc03f17f5077601c832e838f00dc62541c5818e425a0d5c0c70355070e14d8fec832f1ab416b4173820603a20b2c5db0511053e1b080fb03fe0b4421981138f4e08da07fc3ef0c6e16d207cc287050a0b1413140f588aa02d4764404d809a107a079c2e50481027e26884510842147a048c3610761021e07f83a5063901ce248902480b70d843ce8172808f112c812404580023a12007ca6100f1000602c80870b7e000450c8047001e011404f805901f214b40dd80010a0a2e5c0b280f5043e1a342af84a5032a151c0a68a1b1296235c55989d2808f0164022800101e635b2022c00f208e13ac0898072801f016404385c1142e0006000800f00e6297c1f880470fc216e404385c116b62bb44568b44801f00040858ca909fe003c1b08f970122131c0c58e70801f000402c84f7065a01cc08281bb029d00060008e2b008e003c71584f100b601cc02380010a820112074c3670385016e023800100b603a2083c7d304e502461b0814280b7011c02d8086808f02440238d190d2a104c0cb4091820e011c5cb812500e601e471588710122296c7bd8b16812313cc278807910e22a3c5a98a670882) (ReplayFast.packedGroup 6 0xeb44c982b10b61003602480f8800b001404880fa800b003407d81a7000a027c14f807901f60d2400681a7013e001414f8c0f040a07d473782f70206040429284d101ba00942278154813f003417b8211029e03ec84781a7181e07941a48e6f01ce003c083809f0149041e00680fb181e07d40d382f7000a040408383a306bd041e00680fb0692069c60781f5022e416a076c2550ee9027e5af889d18362e6c7768b94807b16ec3b5400d801a12b4002400d829e003c07d81a702b60794103811d014a003458f8b6e801b2a0c53f8eed1511001600683611f520012006c361000a003455d80e705ee053c00780ed007a40a40838a9316c900f601e80ed001a0d8436982f71dbe2aec00280e7040e07940a78091023a027c58f8eaa81db0d8400686d3000a0bdc76f80ed02a207d408b838307460e1a076c361001a0bdc76f86d303ea040c55d409f813e03b48708eed16bd027e0b98b051162396c49d403d86c23984006c361001a0244002400d8212003c1b08005034e0bd40a7815701ce042c34a868f0a46423c60781e503ea04d45af817307e200f421e834b0242027c21d800d025610a41a04121970612ec3478695085a181c05c842903ae10dc091833b0e5a0502085c15702120d8400282f50c9e042c0ad81f5040e0814090410b829e0d8400281a702ae18dc31a86ed087a03d41ef853d021600f601e8b650a2e2cfc45b876f161503d607a86ec8243134409089b082170e74084403d97422e7c01e881682130d84002810901231984048410982ae039c007814f0216056c0f28207021204d20adc361181e0012085c10b02af0d847378004821312dc523810921c222fc5b4410982ae042209ac13502b605ce2c186210ac6138459d415ba1c23bb45d58b0d20662d0201ec03d1741055e2c18f330ac62e9a052cad9159a029456941558b4e147a0a7c0fb024b016474241218aea1bb2089c5eb0ed5002e024800a82132e845828b9f144e2df2083cad7116e306c5cc410386420406059825d217d03ee1b08004814b2b5c1b588fa80b7011448f40478a021c3a01eca7f049624ea005cc9f0116029c0ae4005800a002c08181bb1641001600580a50009006e05b8a72800b002c00d805b000a07fc16a81131379001602d803d000a1424387403d880a0802002c00b001e0ea4002805b005a09840808047008a12ec07d803d07e20f7c1ee84011e9a041c4a981090ac615fc2c185971c2637fc6e985cb04d6250a083c3a91c3a3864090859b0d4100f6005800f000a016c02284c7020200b4130804709760f5401084ad075203ec045812512a6041c0848563029e0fd42bf8dfd0b0637440f2803c829f2a5450089071c4a2c2a092ce111d1a40b2090ca83021324fc5d38f7b147d041e59f85ed16750406007802680b7002c080812100b6040428481208203002c002804681ff16642cb8dee813f18dc31a83ee80cb1a047e7405b813e19f2023c66d1dc10016005801b00160014023849b005a3cac02d80651cda197c495860680cb003c02283e7123e0194196405b800a10bc2fe404787ca006a002c00f0752002c02d80050076011c2ec86150f8503ee53f8a3902e624ea023c00b008e17f432f85fd003612442b89024808f003c1d480050076002c02d85330d661f0c2fe804708f23b8408186450c72190c17d8c9f0a1a1274812404780163b84322864301f50016005801b005a3f9402d8047137a113c01585330206001464f40478016006c227802b092e180c2fe82af01fe040432f80468203003c35986330f8503fe29984710206327a04fc6391dc50196286849d072d016e02d800b1dc218e4048405b801e002c77086430e7e016c0228a510c8a24bc0f2809f01f60fc403240fb87de006a07bc57101fd021e15282e4801b129c00684830c0d016e0058ee10e7e125c007805b010e003425d8273047e06bc0cc4087892e162c302405ba082089c083402786320e4c3728a488017002c25580f70016016c01380fb001e021c01581570a4a133c28f81010a8903de005805b004e00ac07d800f089e03da005c00b0a0a016c28c80fb0d06193c25b85e31e263fea07bc157010f02cc224400b80b6009c01680fb05ee003c07b800b1cda197c084400b80b61b4c01382f70c9e021c1f3800a810f03dc02d8027005a03ec17b800f010e042610b8124810f016c07b800f01f6042404385b2824b08fc1668448821317ec2244101816e112207bc05b01f6003c2c58448810f089c224405b8212021c02d8f8d1dbe0be40de822480b7021c0ff8edf00b6042407b81ff04461a340ef80ca8123142443d40738bd22d0202dc08703fe040404381ff04ca003c1d48309008a247c0488edf021201cc02d40cb81960a02048c11d0bfa37a46cf803700ce1b1c36081ef1e7e07346fb86b71c01021e04884b7010d01967998b68807b0114035891f07520c2418a8de505ce15e401e826b039a01943b988e503de196c37c8627098a1ad2090c00f024102460928090826b29fc5d18acd09522e7a048c0871de6003c048809f93b201140a74091810e003c04f80910cfe0486022811d123e3a340f04091813e0424043800f0de2011425c809103ca016c217843b07e23ccc0f1409f8a0a021a048c241013e08f2043c00f0122021a084c2051e7903de17c80a2808f15c472980468123)))) (q (q (q (ReplayFast.packedGroup 6 0x1c4041807d01521e1c4068521062a430a054ccd7198a1d5203ec0830ffa00ec0ac80a90ec22084756852100f902a604787fd015200ec0ac806f00d601b408b8ead0bb61484291875d1622340465f88171336202410687f0822f0564037806d1022148465f8499103502a635386a91021023e01d8cc50eb1020e03287b280e31ff401d815900ca01bc03685250ffe01c43df8e450f8101c63fe8525007605642f090c30ffe01c43c3876100fb33144064071844200ee01d8825007609c401d8313007601c43bb803b00de01b44128cbf103a03e466b87d080e300ec0368307062d00ee0328507007601e43d181ef00da0dda01dc0a90076020c035806f00da3714038807d1baa2f14373407d80de020c035803b011e376c03e81e0811f00ec035806f010601c42ea808e815301c401d808300d601bc05b8c09011f07bc6ea408380e200ec041808f00d601b42ea81ef1b85023e01d806b00da2fdc03881170c92023c68e83a903d63e6c3308172811f01ac01d806d1b9201f46e3869d1b85020e038811702b901f608b853e80e30514047803b00e20dfc7cd82db103101c6095803b022e023c0b780f90a6601f40ba80a9016e3854038805d1f36020c81b41758eea023a0b7c06f00d601b46e28255028a1dd2047c1170a7e05d4037806b007637640368dc504ae023c6ea826302dd05d673381170f7201440ba42db80d601b41ac8dc084c701bc035869d0922376a0b7c03b00d601bc0368dc506fe37540a28683022e150c1318dd91d5a0b6c0b78dcb1b7e0ed43db85390f75098e035806f00da371483185431bb6078634e8dd8822f0534002826303c200ec08b41e180da1ea467089a0822f1a042938ead022e178407c814703c201bc035806d03de375c2f48cbf1035098e34085271d5a05d20f7c7b307121e8a01dc03b0d4e02140baccd700de01b43e3403b82ea192401d83150d2d057653e86ff02b900ee037806b00da1a0c340803b17ee07bc606403b94e21a0434180850d7e023c131803b016e115a0f7c6ff03dd09c625b8787104d0396035806d04e1019603287fd0fce1b8c280806f19661f52032c0e5000a1aac3248319062a01943ac43198d561dc4811877d17fe1f5218ac0050ee10396002878d062a03940a6876681cb0394189c0050f19039603583190eee34043f181670626039218ccbff0fc601bc0368329104e3914412431799c21eba18ad0490f5d0c4e1f8806f00d601b4751881d218e10643e8430784ca01e2182ccc50e990c064438a9503462bf217fc6af0d8509766158c2d0d2d063e0c7825c85f743747d642f987e2039c62342f58b822d92178cef714cd0b861a8815485af0a2c0e68f2c859f0edc77b82b303ca3ae4140426f871a0f1c1dc82bd058508de0bf826e810314cc04041ef8d0208da071c0e303dd0b361aa908a80c715ac82740298ca6018a00fc029003d0b2602289ce83d7064c0f542c781de1f647d881e507e24052162cfb107e220b418842c385d2420c7e987471caa12240c08fc4858306cc3f740e186ae038215dc4051f3d0a962f489a084470b2411142a383da2102012c02511390a8605e8f2917ad0a7e2db90a284b30c4c81c420f841e255a0dfc259037d0a2634b863107050a1612a84a284ff29142dd8a38815f02bc02e402d805a00841094009859e0022128c0c504a200dc3a4427597562c3471a8b8684e702a41528ea4811f0dfc76a404180822f8c39582791c961b3c0478a80838b1c340e2871284df031c383414f80721dfa044c089029d097624e80b8849330fc61e86968373192c0dc4117822e0e9c2e48f9a8103020420d847a83bf079c3d084b481f3092404285df040606940ef814901f10926204856d1ead08de3418a7d1d0d08ae222861a833b0ee41db819d05663be445583a6844b3bdc0f283b717920acc1218f2e8447095414142178bfa37ea108c8070ba1083e43380ef1421055e24782a2802f0cac35b400982ae270a003c4870b3e00247e08017000e159c215420b9e5600b48804207808a29120ccc199119d0816781826e83e3083c0fd802e809f12140f8400d809e0032005c5311d3a07f463384cd001508060228a4683ff0754002821283eb0d9c77341f1818a0a347e841ef86fa0c1a0f5c37d1e49078e7688ecb090a4304808401d8052007410941e19a8633f4141409f813e3062080c2570201077e0d2802f041e12d20ebc641101e0da20dec243204d06ee2098f6c81c3198433c868d1f3e3fbc342856b0c9208a47e380e107ba1e820dcc533088d069e12188ca83332454077883c82e731e422c415b82da0a0a0abc9cf0b7627220aac22921220e8416f82cb013610c46b38b1c829f26ec4bb899682871c2456d41358096084a095c257207904867278bcc822f2dc406f410385a20d9c081410b9c2e167c6fa4023897e1b6200fc01f004504062b98100808f0db40234109923231b2041c0210105041e34083ba820706e41e9410185fe08aa07dc195017103de0a18b19027d036e1fa891a814b029c26e409f960a2df42228ba080c7018c32e8b64804b248403a8af2801f2e3c45881a3159900163278005001e1a0c17b80fb0692198c11490691cde303c06d81f507c200941f58c2301ed024659683f515f9002e0058c9e801f0014007836101f60bd4331822920d20a140f883010246) (ReplayFast.packedGroup 6 0x192432680bb086e10bc11885b1000604a40998013178634346288c7b1982030c8058cff0096157c0418d0e802700c400380bb086e10bc1188003026604a431686290b62164c349864b0d161924326801317b22ee403b804b0abe2f6c041cbe50156152c2e08b5680ef2efc5da81831795012e158819b070e020a009c031017610dc2178231000604cc094804b0c5a18a42d8859303ca03143a286c50d961b3476c86f50e3601dc044801303aa03740174013818a32f46268c770b0a05f400982928113099404386930d16192432686910c9e090c1458f0905060afc6698c73019a0ed466383c90abe0c440444077818a04cc094804b0c961924326864f003a0d5410982590392057c2c28cd3189231cc19a8549011201142208a1e800718b431485b10b26021c5d88c291866308464286c50d8e3b647888f09184a1b840438c2904ca09ec001873918ea11745d98c36800f00c404386930d161a4400381e917be344c01c80d70492320436286c71e220d9c76880871a2604a4634823119b204cc64a8099063e03148058d4502fa193408d80d504b205c4786815f182201dc67940d7800e10dc0788d76800f00c4349868b0d222f7c21d81370492001c0988c68800f358c05d800704623362003c0871a2603144e686c503c635ec76880d7000e31146c08bb71a8902ee3168629144100c60188bc71a3e063469784351a4202ec2c985971a66071624881b5855e180205dcd1f086a34840438cfb0c96193405d90dd07be34947e48279034b1b3c3a240bb810e33ec0628d1f08d202ec7af8d24831b021c11f4161851a3abc64041358c920472018c031010e1a4c325868b0c921934348864f19f62f1c6998291007208fc69781d30c16321478286c504ca3b2c09a90e304ba348421b8d2909b6037e0228b408063021c11f80df09220abc0188161031a18020b0c3f10e42141421d4031855e074c06f83f1010e1a4c325868b0c921934348864f02c2069410986e1026a00c467d8bc717fa338c12e8269054210ec0af84f11ada06620d2c0870d221c74141416182c208b40c6c593010e33ec5e38d211a4a00e4381416187e21a4c348847b0c9619241148d2f17fa349422f8b0681bf021c3a0823e81a7011449040bb9a3e11dc5fe40b5807200dc65240ab83b22d7a053c6930d161a445ef8c95182234bc39e813702c2092204fca890bd22a1a04dcbdf0e72304204bca471af5021e04384a5016a02ac05b86930c961924326862f094e123c04b877501be25a43d2851f008a027c5b289d5148e06342dd8274812f1a4c324862f0862124c24d851f008a291c08e8d7c810f011404b8505096e12e404d86930d16021c16981950369021e31686290c62192402b82e5184e021c65d847504e6047449e8383123e352204bc09b014e02ec02280970c922dac325864916be19241698097034a0d5469785bb01a62d920d2c6290c6218bc31685370c92291c083843d05661a4c315868b0d2220640d28289048632fc5b441a58c9e192448f83b712f206944f840bb808a026c05380ba834b3efc47d40bb8c921a4c315868b0d2215145ed81231032350448f828908ea3c4c05d8c65201633541198d2a82470d5469540a7813618a431880b3014e0d5410d812318120cfa053c09b014e08cc11a8193034a06546a08bdb19aa32c401b81cb00ce3c4c3628c651db208620d2c2b30c9206940a88045123e0edc55840a7814e02cc1bc8bc718fe097c36281951a5606440a08c55086e078c69041b39a422a7c68f409b81360b2c05a838706ce02d469782dd05960b7c349864b0c5e06cc4b483bf0a3e093c69541b3816a10c406f87a481370d9c345809b0366064c1e741a58c920802069c0570c5a18a406980df13a20b920c6c6490bfa04746c0417587120b3a06cc683122e01e2054c6590ac640748418441071a27d41dc83c701b217d42f980a882e7141c03c403b9ffe00ea0b7c1a30aa105764db82768183030413682be82b300b417d414382862bca087c367021e1e82095c5f5015103fe07280ff0ca104960c68818801b15b40d285df03e200bc006859080ff4164526856d034a01fc3d640e5825603940928b6481cb087409540c7a1063f4c244838d05d20edc1dc87471caa031c0c080e4825705645558a19071a00144cf83b70772031c09541599052042e0228b6481ff03fc085409582fe0a3c11b86f5012904060eb81fb020100ee01d826e825700ec16141178076071207dc03b0f3d039601d8fc4815300ec80d409580761a22047c03b0e65006601d801880fb01f46944083893a025203ec0f1185501c6067847480df1824036c5930002171a035c48f01f5019645c85e9116d011e4c4885100ea233a01dc04501060194038803b00de33143b6403b80d601b4685806f000a00ec02383051335011e3fe836d00de0194047881100fa011c3c48e6d1f7e2c44278863518021b6c404407d902240a43cc406f8a0e1ff2032c03b00de1d44032875300e21d2c3fe902900f901be01d80050e9a01943a980710e9602a43a382b90ec601bc03681e503da1d7c56a88150ec102a601d807101ca1d2a03ece910ec501c603e87eb0ffa1aa4038806f00da1fd472288170fe212dc28d880309f232cc3ef407d80e200ec037807d1ae61d6a03eccc500e201940378d730f6d01c63fe803b02b2)) (q (ReplayFast.packedGroup 6 0x1924326864f195634246058c3704da0662041c04b010e057c0418cab1a12302c1238e4f0139020e349864b0c9a0f7c02680828023000c0038435006201ac349864b0c9a00445ea83df08de11a4026808901071f940bc406b8c5a18a415785af00d500460418087178600fc21a80110d261a2c04b80cd09ea1e3c25e80b902be09942a481b11772157c0d5819b1795025e04186d1086a2f440018bbd010e2f0c0188bad0112057c04e86d51dfa3f24046c593161e08b2044cbbd010e2f0c5d6826d0d220a1c325864d0dd2192432790db008a06645d84083886a2f441ed801100062ef40438bc30062001c22e8477175a01ec36a8efd1e2a3f245f08593036901865de857d179d00fe018803f086e00c400180870c5a18a434885af00c201cc14040618006001c21b80310c5218b42d7806080e72c3c35b4061810e192c32480011cb20182035c6490c96021c34882a705020004030cb35026a345c65c826719ed00fe1578d668063000c0184007807e2f7c00184390026021c6898cb519021b1476580c5086e358c00380611fe236040e18cd9055a10840ab80cd014e09b46084061886e358c21c8d5507ae35ec2428422807f18b431486310c9218bc01f848b091e12940838045012d00fe6bb8bdf000600fc03080871a2632d421d8d63018a00dc6a986c51d963f246748d6e80c300fc5ef80070006021c21a8d13196a004c0628d530d8a1b1c76c8f110e2a33640358cf304a21d040308d810b9635ba035c0870d22076c37380cd050e096a030c0871a2605a4865845d00f6304201fcbdf000e000c04386930d161a442c98061086a07a46898013018a354c36386fb0e4a0e2c6b7802107aa00fc12484db07f6117422f8c11019a3a7c0c98473050100fe6b7864d0c9e292c0af803f02e23042030c0030b26001c21d8cb5010e344c348888b04761adc229828119e61b443c7826708ba026a008c62d0c5218c4324862f0916123c24f8bd5020e003e022855a800f2f7c00780070006021c1208139010e344c6a2803709e21a4c34586490c9a1a4432783d1192a05fc1da813700c209240af86711545003e0018cb4800f000c65a8bdf001e358c01b8011001e164c043862d0c5201cc6898d450b6a1e94062828f000e0abc6a9806b01a21b146bd8ecb02323f246b74073801e10ea035c1870105003e0088003001d00a60398b3e801f021c5ef8d13196a35146bb80c5006e10d40f48d530d961b3437a871b00522a6411d800f044e3a4c64a842100d500a665a8037010e344c0628d530d9a1c6c36586f50d8e3c442558cb5006e021c6898d450d261a2c34880f10492022406483d100523252044ccb5010e344c325864d0d220a1c608826d00f6036c4844083890a03ea03bc087018a012c06480f11851004600885fd000601ae0438bdf1a2632d46a28d7b1b02031401b828f030e122407d4055824201ea025c087018a02f45fc4031810e08ea008c48f0006021c00880131aaa2f7c6898cb5018a00c406884210aae12f422e8d530d8e3c4437d807b18221c846b783d907f6012c21b81dd1ac5012e04386930d161a446bb84db049205dc2ae8133079900c60438d1317be000c65a80c50022004c64a8d530d9a1c6c11d80871a2635141da828f207603046798c11054e0334035400f818a192c324864d0c9e05fc1da8427189606b454b815f09e6003c0f689788053031432586490c9a0a3c0bf83b5189606b454b80c102be15242798029001e0c042bd8f74805334dc6028c4b084e057c132808c802702d45e780431779004621a8003010e2f7c6898cb51a8a358c0628037000e10842ab858b1aa6117423b86c718223c4403d400797be00dc0438d13051e1a4c325868b0c9a1a4464a817f000e11fc6b7846f07be11a4608804d00220922003cbdf010e344c06280fa8007000c21a803104621924314862d0b6a01145b285fd1aca437a001c007000200c41aa804b0052000c003864b0c5a18a4324864f00aa10dc09881390b6a00243988b6501de020c009907680ab001c21d848d00620d541b3804b0052000c07381e50c961924327805500ee2d9404187470011020e325864904fd01de1c286930c5a18a4315868b0c921a442d8891f05120aac78987d30279015602a835503ca1924326864f041e1d1c428405586aa0d9c324864d0c9e057c551838d041d012e1188030805300c411880311c8e000c003802901ce021c6608ccb177e312466387450d8a3b2c025873109b6334c21b8ccd03c6438c66a8bb719b9012e3168629010500a600180e7000e18b4314802918b2020c0438c51051a2ed401a8c590c921cc4025843718be167460e8b6502c207447ad40298006001c01880870c9618a431886490c9e01dc1a28cff179634dc3a286c51da23b6404480090e62136c69f843702720154014866f16c90226073862d0c52164c2da85b11e1210dc673813d055637b4068818f1a8101de00180e70c5a18a403b80838b6a16c421b833080ef000c00380310c96192432780090e62012c21b8139021601562ce859517a2353464484d908d61baa025c0e70c9210ec09e848d01a201540008b650b3235e426d8d568027021c0098c5118f61cec6604013818a1d1436586f5046e310c8058c728007001c00186490c96193c82f80088007001c01880870d26192c31686290d16) (ReplayFast.packedGroup 6 0x144cc80390076000a01cc039142501061c482248007000c00b4039843a005a01ac2cd006d00ce0f688fe806317640428223028a128a00fc0010bb203e449a4017808a2d32008c0a9018d001e077830f03ca1b2400f80a2800716b45a540018006065400084b70b4d000e018801100021824043868b0d2212ec00184390c32001c6878d51190a1b143668ed10e36005c6328137027230ec62b8c90802f021c68786871a821c340978c90800f021c348868b0c3210e421b8609026204dc09c8035000e1d14366871b0e3e01bc00b8c890e1a00cc69c40178e8a1b3438d8cf50d8a03140298485009e078c6248c4303021c345678c59002e3132003c6930d161a446b18d5518d2001c1244035810e340c6828c511852001e24280408007000400384b70c921a2c01a84ad0062004404386930c561a4421d836706aa011401c854f148e343c6af8d7b1a8235ac062828f123e11fc7e880030512335403786b6807300043178629095a18b43188169020d00d601a8000800f0004043868b0d2218640198006806b021c348868b0c3200ce15881930821001e21a8001095a12dc32586490c9a001c69b80491a7d001e0038001010e1a443458619086a00c4008803318ba340c062900b06aa082c66540338002004421a8033030e12b425b8053010e192c324864d007200d46bb8d130156050c062828f07ea354c58886c50a76023a01ac001095a12dc043864b0c92193401a8d0d009302ac0a183f5007f011458d4035802200e400084350066061c31784ad096e1824349864b0c9a193c062828f190a0bcc07d86cd04ca120438f806f02b21c94655851f0afa06a2019c64d096e12b430480870c9619246878d751aa2350414780ab00720aa4022809102460f0450f40078002021c348868b0c3210d425d80310022182434380071a1e35446a08c850d9a1c6c386812d1921001e0008609002200c425d84b7010e1a443458619000e00cc0968c82806700043048011006212ec25b80870d221a2c30c8007006600c401a812d192900d60088001010e00c401a812d18f500d601c8187018a0a3c64280fb0d9a120438f806f025a1c946464033886a04b46434007886a021c06180071a061a1c0348d371f021b32003c087000e343464286870d9a3e0469f4007810e1934327854b029e0a64588899b0d9603bc37a8007025230a41da8687185d00c60088001006234ac0198c7f096e12b401a8d290a96193c4cd864d162234a432586490156050c07885d2806b12ec0438cfb00a618243458691086e186469084850d0e045c68d4033806204bc093807c806334ac000862d0c5218c4327862f006213c40a0813f063631040288106806300446948437087206ca008cbdb00222f640788bb10002192425b8bc702662ee42a58013808a2d5a008cbdb00222ed40c2843708722f445e7848517c61cac7258a81219e2ec2008cbc7026204a45ec80f11761001e0c0825280071ca40d24001810e192c0018007007e00440098bc300c208ec0008e9317c2182c5ae40018006021c003801100262f0c030823b0c9619240008ba30c1607145f04013807e001c008843b0006004c04380311a1a3274681857d00ce1b3438f823b0066021c64e857d091a192c324864d0d221c941c580ab1a12008425584b907fa2fe401a8281011500ce2c980328063000c043823b0006004400980c5000e354c366871f007e00c42c98e9300da182c65c8d570afa00ce00085c4806300c400180110026001c32586490c9e002439880010066182c1488ba31e0a07b40244033800e000c324864b0e62193c0048031002200cc024c353194900de2dd82f48067001c324864b0e62193c0048031007e004421d8033006e1d046ab403789b6047a01ac08700e500ce00180870022004c0628d530d8a3a0c16b8073038a33da018c0030022004c06280071aa61b3438f871b007e10ec6578d4f0afa00c401980350c161d046bc40358c9619245d1809300b21adc67740338b263a4c2e1860b1af1004601f801119d235a401f801117b2021c6868003195e00dc64086c51d9610d46ae8031000e0f6c3818f150b2607146bc4011886a021c008804900aa00cc03d80c300ee31ea019c0030066001c21a803f09ea01543688049002200c40358035006e320404186cb0dea43440af80cd02ee32240e38d3d1a72055c6af4035818a057c0668053086a01ac653847f010600d460f817718de1d1404a86cb19421bd40ab8d3d196100ce02a86d1009200440018007086a00c4035804b00f602246538bef0066020a044c691010e0a1c325864d0dd21b4403586490c9e00dc64086c71e22020c603826d013a057c86d8045033230d2041c087011a1c0a03dc003010e341464e8037065d015602480110006001c21a803100d6021c32586490c9a1174255849f08ee012c02a8d05193a00dc6498be50b7602aa02ac04b00aa329c5f78033065d015601b8c810d8e3c4403d8c070e06164c2cb8601182901260088003010e012422e846908ee32ac6848055181501260088003000e10d4018806b007e021c325864d0106033427a846f0092057c6ac8cab1a12107c01b8c8107aa1b143658ecb0dea3c546b88491097a02e42a481b102f6417464640838c96193437480110006001c21a803100d6193c04190db008a33a43488087050e))) (q (q (ReplayFast.packedGroup 6 0x2fa00fc149028a04ec01e814d001e02fc34180590372007c2a686b3196610f4040802f037e0d7a02cc00500a7003c029868300f201b414d814d027600f426080c51c6603ec07f805901e104ee0c3813b017d061e0a680bf021a0a6c07e8903023502fe00780bf00f1044e06a838d01b102fe05d80be80130b240858009022505660f68110817f05340c38159018a003c09980bf030e07b40c78107121e0c420c7c00f1305061e099829b018a173408e4181800a0362062c00f01a502f604785548177003c226406b87ea23fa02cc2fd05723cc41c2838304863e1c09980590216409c14d40598dfa388201ec00f0d06031400280cd00ee037c033806d152e0ae401e813303da1d1c06482fd040a003c79880c4807b1a0c01e810b000a03342b58fef03ca07dc2c4874701920bf4331814900b100f600780c500ee037c34186590bd601ac0368a97007a04cc0a4821e80ef003c029406b9622053429c8fda80cf003c03c403183021392007c29b000a04440188385029a1a0c007806b00ee008c08d822b033a03f2018c00f017a00c425f8554806302ec099803107060b9c17e84b3100a0a6a018c00f029a0514341806b017604cc121829b0aca00c403340bd817a0e0c1218255017604cc341800f00d605340c7829b028a38cc3f9835f030d063e14d84c11196037a05ec14d001e01dc341806b05ee0bf408880bd09822a5c06f803b019102f605d82f702220e0417e82e7029a04cc14d8565061638cc0f2805d01071aec08140698236008c4df811880cf17447b08186806309541af400f829a00c4034806700620b4400780bd017604cc7cd81a70535019e018800f0d66019c034c18f01d900c6007803100d21acc007803105a2020a018c29b02362bfc07e400f8062063c0768539001e3cd4083418f853611146b98012823b001408841098536042c08e8296817705343c2829b01f20fc445680fc8143042400880ba80a30144050418d9ef6045a0abc1570619061e2f480f0830b055c7b1407d82fa01f204dc09b1e0e0262007c005001d060e78380c2828f023c0be84e88007051c001415182a2000a0a9c153000505360a6800282ff149c001417d8a46000a0bdc521000505de340800282e716b401f412587860492040c5dd010105c601b90b482df2a4c0854169a03e3c0c7634161888203fa0acc00501fd055e17582e90159055601181190026214c08b412f81fe07b40804093812612dc00282d90247052c037409386fe176c85d82d9070a12dc25681e5053601fc049814d0245024e099812f2066024a091c003096e0804091851081272c4454b8e65012504be09783b901f5052e00783b30296053e29b8b810401052e037807b802605bc04b400f895a003a039c0730221003e2ed807b022201bc0ba8117029a000c100800f0a25050e01b852a827b07b418882f911fd04e64428132826f068c14f4135972e042a022c04520f504ce0228b5e813f011404f4047808a011a098c045041d01960228064825f01141804025808a009208ec045023904b60228aa2825301144e54127808a254a091c04507f10486022889e823f01143fc411b808a2daa08cc045143d045e0228a6e822301144d2410f808a2952084c0451589041e0228ae6820701145004101808a241a07fc045131103f60228af281f7011454a40f1808a2c32076c04515f903a602287cc81cb011444340e1808a22a206ec0451171036e022883c81b301144bc40d7808a259a06ac04512ad033602289968193011450840c5808a2452061c0451265030602288fa817b01145cd40bb808a28c205cc04514b102d602288ea815f011454440ad808a277a055c04514c902a602287aa814f011447240a3808a21fa04ec04510e5026e02288ce813301144284097808a227204ac04510cd024e0228890800f3c1c1f880068053011416f8029000a024c08e80950ad60b1402282df023a179452980050126039c07780e900c90256022800505be024c014811d012a039c077806506ce05540744095808a2d7c168892103da0d9c0aa830f05d2287a049c2a5059102460a58002811f1324001408d8582043a045c0e716f5022607380878eca000a03dc07b05fd021616a8b0e810705140768f9a80fb147c001400b89ee002a03dc6850205013e2ec86af009d01de35881c103e9002e08880ad03e607f400582e303f1009e17e868302023c62011c023155e16b4037402380de008c55480770b76009a03bc06f0a56009e40080e4804701bc0138a8d000a25b4556807710ee008c5cb80e111e227941748f7902e62922011c06f0b5a2abc55685e901ca289c00185690cb21a7c29b8517029a10f452480230a1901de037800512da01dc47881090f0a03f454b4077804e2a3403a806f000a25b40848d01152d009e002896d03be009c43b82c7152e0374645402780de16b45578aad0bd217747d080f901b223c4524826104960bac7a4802706ae038410b40739dee0794057406f808a2ac2000c001032d01b600088d880d700047fa406980021af2033c00108d90186000829480b300041f040558002204a029c00112690146000851c809f000434b404b8752009c07f4049809213f47d586370cfa0db4024c4ab008a1e045238003081a14bc27f84e7097e144201cc5250005005e635826706e5000e00b8829154a) (ReplayFast.packedGroup 6 0x2f742468244802b0064003856b109600542c483f101fa019c01ac02508cd005600c8007007207dc10480350ad600c4259868d0d2a161c14d85e906d2005472b90ab126d00e600c8d8b000d00d6014811a80630b8400c4029800e012400c82df00520d3c8484029800e00a4018800508ca0b7c14d8035029e12cc099803b133603b407081ed00ea00e434f403b8d5e1a8c1c288b507a100e63c88e5a806b0a6c2328005006204cc01480fd022207b401a80ad13de025201ac029031a0a6a018c00711420062014c2d901a5006601882d901a600a400280190062042c14d8133000e19642f6869f042a053c08b40318052005c0994029912e001a00fc049000d006622d8006802f042c0a1811a801f023c03e400d82fa023c07a4007823a007c14d8007002e003c037803f01de0c3c0f28010800f034c00f802903ca07b40998019002e00fc14d800d0c12025c077810916623fbc03785dd06ce001c07e4029807e00643ec8096803f045c00c82eb007e21b404b4019801a00642d282b30052184400b40198032079400b800d06ce090415980290c2100660338082802f005c1b3800c802f007c00b8019023a079401e401f8236003400b82d9003e04cc00c811d03ca0e6484280a700720114035803e803f003408d8017064e124416f85d7047e0abc3039003057610e40464019801a119408d4017823623b4006c0170236008c006803f003e047414d80310bd203bc188803507120e3c054886d21260bbc4e282110c46010c2e783d900321c4478f8d00806b1a8430f886c80631f3c04e401f802e0034018801f01b601943ed401f800a00fc14d803b2106044407780f102310036002829b00c6016c062805900d201cc0068133008217a400f90330c1a079401a407380b6031406680ab02523c5a006c04100c6016c0628059001a01a607f87cf017100362f4800d07121a8430f8ac2801b031405a82030019018e02d80c500b2010406080fb021e001406c8ef703ca0a6c2f48063001b177c8278591001a0fc4456809080c7036477b815f00c604ca02dc05b004501767ae829a80b70a6c7ae804080b3001402c80730536016402080d300b601742b2813880bb016402085e91b11016e14d85e70215016600280bb021e005c0208059016a0ae404f861080b3010407c813300b2042c01b85eb1dda07947c983a680b302ec06b80830176035c087801f03ca017460980b101ce388c2814041802e046a00fc0170236007c14d80c50bd21f6c011403b8bd20a6a00fc05b00763c5c00f403b803e005c057810f007602b200fc181002e0014164805901a9005e00281110046007c0208ef705d6005c069401f80d2007c03b811680d301a401f9093012d010601184b70002010403f8a67010202b402d8fd3210611044fa80c7078e0ee429d80eb02550206000808303ca021203fc081004501060008023008202aa034c02302e60474034801f00ee024c2ed84ad0142176c1f883f50266400c2c8810b206a0a6c0938f6500fd02860ba80b8812701a4049801f00ee028425b82f0814301a404983f103ca2c9c09983f503da040425880c28127034c2a4806707e2020c0f281ed164e04ca041cef7022d01a6041803f096e0fc40698005012604440348096812700144cd80e1018641443ec813303ca2c9a041c001022e02060028041022101de3418077017e1a3430b407f949a0244473406981de04da01ecef7007a0c42031c7f30c1a1844126857d0686119a030c08f02fa13fc0a384e7080603d2027c0e709fe051a013c19103120502007c00f012d0046002800100220b4417e80010606009c34680e320fd009e1c082808023004400082d90235004614d801100c604cc2b285e900021fcc12181691dfe12ca008c29b001e042c0b881330bbe0ccc7e58417037a032a000c005004e04cc007803100220004088804f0126018405080e116220bf484d838302a20a140764061801e025c01181110346419401f404f806200440008005024500060bd8000802300c425680310126004417e83830486009c099829b001e0994341851501f61fcc2f785f1000a044402781650295013e07480e50102041c33a816302ce0c44021819f03420a72008c005004e04cc14d8031001e1a0c088804f002201a403080a10a722bea034c56520ce38cc041404f80621a0c0b28122802304c4008812c8063046c0138133053601a417e80050bd21594132836f02223a9c3f9824302d20e0c30f83850616008c08f86a5076e0ee40e68481057a00c2013c11d004e013c14d88470269013e14d830900fe013c064402780fe0a6c03482fd004e05ba034c0690535032606f8a97137e0322027c00f0222013c0778441061a081c037829a809f028c06e4045861202040b040398d06013c01c8441008a196c0ae40a7812a032405384ad0205029e05387791b210426084826b02cd03c6186861f0422090c4748efa8147025401d80a28103041c07780e480df188c173861f02d101b6799829a80b326fc14d4053830603b201ec09d01de02aa00fc695003e045c0bf805300b200f41c4802280b3001434a801f0a6603fc05c80fb1dee0bac34a837318d605d41338100807b1a8c30e803c80a714b4090817e807b38d414d401f8d06003c03c806d053601dc00f8068805f01bc798811a803f0014029801f03ce)) (q (ReplayFast.packedGroup 5 0x18e400c802f0026000400e83830d6e3c4c0c48023047200240384023839e07fa00ec019005e004c0008005003a008c00480cf197600a41c5802d0479007600c802f000a090400e8b19000a00bc0e7821303a608fa017c0130002006400580150c6a416463e802e8063004c00085fc805f162c01786ee8007000c5f5402f80061a62014c003009500960018be88047000c02b401b8006006a000c70f0001007e00185a280332e1400040178006184a00ac67f0001004e378800080231424000400f9c7e0002006c0030751002e33e80008013000c2c7400786da0002001c82900030014008802300060044000800a8007004401180090006001c006808f0375000e006801f0006001c07e80d3001e006407083f100ea29ac043400f800e00d4012809707e202248514003801a000c00f8007002a004c082800702fa021c0bc8f8f001d004e006800700220024047810d002a000c009816b02da021c38281b7001e02dc079400f8012001c5bc8545001d0056003800d0179004e003800d011e0024009840b0f05004e00680910f420022006c00d096e04840038009021a12dc03d400d81a6017408d400b801a045a004c005002a002405f813301a6045c08881591ded00260148013071e0e4400a81330016007c08f80fd01a6025c0048005022207b4177803308fa0c2c1fb84b7056e18941768121087e143a009c013002b00440008005022200a43e781168017005c00580110002001c00f80608017001c0478e75001612dc0698133000e023c0be880b000a001c047817d0052007c0998099005e011c02790a28017002c00a8017800e023c73a400b80220004003808f002e00c4533808b001500c60148005001b1f3c088400b802e04cc0088001000e023c00f8a67015e2dec7b683f1080641bc085800d000e023c7b6840302fa13dc13e8011000205dc00f800b0672044402a8156802f152409980110002001c047817d02ee005c73a805102aa025a017c02f1335005606980098052002400a402f800e202c06140298022008a004c00500220e14099800901ba02641c4805f0146027471b8036801304cc00482a3023500261c48011070a044c06b8e370011004e06980110046025c09980071cca004c00284fb027a044200ac02f0023001c22d8031002a00440098a07023100460088116802b001c0088031000a044427f8185028d004614d8005002a044401880290236001c25985e900de1a7c29b812102fa003c0a98011087a0794753830f0266039c57081f08033014c0704015803e0054033801907e2034c002813300da04cc0f6809b025d00660148031000e0d9c05284ff0876) (ReplayFast.packedGroup 3 0x700220064000802717b9000600c80150002000c15a8049003e0912001c0190002004c00a8003000a00243928435091a3eb4122802b004219dc08a80f68013005400c8001002600bc004843b0016162c3748c6101ee00a43e5804c8017006400080130006002421d80d1000a127c23b85fd001602cc0c581af027e00a483590da80170004009800f0d1a17f483e800b045e2fb2005c019002600a2004c0150032003c346800b0c72000c004801307061adc84f4009802e006c2ac812502b60092001c019002a0024006801700f2000a004c0310016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29751 : (runProg 6 (evenMask 217) (s29751,get4 s29751 0) p29751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h76 h77 h84 h94 h100 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u13 := (R u77 Z599 77)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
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
  have u191 := (R Z3882 u208 208)
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s29751 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4623,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z902 84),Z5462,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1739 100),Z6066,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2874 u117 117),Z7659,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z291,(R (R Z5003 u43 43) u107 107),Z291,Z291⟩,⟨(R Z1124 u94 94),(R Z5577 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1992 7),(R Z6312 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u76 Z477 76),Z5262,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1277 121),(R Z5739 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2284 76),Z6500,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3500⟩,⟨⟨(R u7 Z714 7),Z5367,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u77 Z1490 77),Z5829,(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6710 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4290⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4711 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z945 84),Z5481,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1765,Z6118,Z1765,Z1765⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z316 7),(R Z5032 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),Z5614,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2058 104),Z6366,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u76 Z522 76),(R (R Z5283 u43 43) u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1358,(R Z5764 u117 117),Z1358,Z1358⟩,⟨(R u126 Z2377 126),(R Z6542 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3613⟩,⟨⟨Z772,(R (R (R Z5386 u43 43) u107 107) u117 117),Z772,Z772⟩,⟨Z1585,(R Z5858 u117 117),Z1585,Z1585⟩,⟨Z2651,Z6884,Z2651,Z2651⟩,(R (R Z4386 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4941,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),(R Z5503 u117 117),(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨Z1876,Z6168,Z1876,Z1876⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z337 7),Z5198,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1205 u20 20),Z5633,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2089 57),Z6406,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3325⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R Z5307 u117 117),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1391,Z5786,Z1391,Z1391⟩,⟨(R (R Z2450 u107 107) u127 127),Z6590,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3824⟩,⟨⟨Z800,Z5405,Z800,Z800⟩,⟨Z1638,(R Z5984 u68 68),Z1638,Z1638⟩,⟨Z2677,(R Z6972 u28 28),Z2677,Z2677⟩,Z4459⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4961,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5547 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6208,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u65 Z428 65),(R Z5218 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1227 84),Z5712,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6452,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3388⟩,⟨⟨Z663,Z5335,Z663,Z663⟩,⟨(R u84 (R u76 Z1434 76) 84),(R (R (R Z5807 u43 43) u107 107) u117 117),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2507,Z6644,Z2507,Z2507⟩,(R Z4107 u117 117)⟩,⟨⟨(R u65 Z856 65),Z5432,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1694 65),(R Z6026 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2818 126),(R Z7254 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4651,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z906 84),Z5467,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1744,Z6076,Z1744,Z1744⟩,⟨Z2878,(R Z7751 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R Z295 u69 69),Z5015,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1129,Z5584,Z1129,Z1129⟩,⟨(R u7 Z1997 7),Z6322,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u76 Z481 76),(R (R Z5268 u43 43) u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1288,Z5745,Z1288,Z1288⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6510,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3506⟩,⟨⟨(R u77 (R u71 Z733 71) 77),Z5371,(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨(R u63 Z1557 63),Z5838,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2607 u116 116),(R Z6719 u68 68),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4303⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4921,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z952 84),Z5488,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1790 u36 36) u43 43),Z6126,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z321 71),Z5040,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R (R Z5619 u43 43) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 Z2064 104),Z6376,(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u76 Z575 76),Z5289,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1369,(R Z5770 u117 117),Z1369,Z1369⟩,⟨(R u126 Z2386 126),(R Z6554 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3645⟩,⟨⟨(R Z780 u12 12),Z5391,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1601 u127 127),Z5866,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2657,Z6889,Z2657,Z2657⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4946,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1030,(R (R Z5512 u43 43) u107 107),Z1030,Z1030⟩,⟨Z1897,Z6182,Z1897,Z1897⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z362 71),Z5203,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1212,(R Z5639 u117 117),Z1212,Z1212⟩,⟨(R u121 Z2115 121),Z6416,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3353⟩,⟨⟨(R u77 Z631 77),Z5317,(R u77 Z631 77),(R u77 Z631 77)⟩,⟨(R u84 Z1422 84),(R (R (R Z5792 u43 43) u107 107) u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2454,Z6598,Z2454,Z2454⟩,Z3868⟩,⟨⟨Z811,Z5410,Z811,Z811⟩,⟨Z1652,(R (R Z5992 u28 28) u68 68),Z1652,Z1652⟩,⟨Z2731,Z6981,Z2731,Z2731⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4966,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1079,(R (R Z5553 u43 43) u107 107),Z1079,Z1079⟩,⟨(R u104 Z1951 104),(R Z6226 u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3079⟩,⟨⟨Z446,(R Z5231 u117 117),Z446,Z446⟩,⟨(R u57 Z1239 57),(R (R Z5717 u43 43) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2185,Z6460,Z2185,Z2185⟩,Z3425⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5341,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1438 84),(R (R (R Z5812 u43 43) u107 107) u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z2518 57),Z6658,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4225⟩,⟨⟨Z873,Z5436,Z873,Z873⟩,⟨(R u65 Z1701 65),Z6034,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2827 63),Z7538,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R (R Z4594 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4663,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z910,Z5471,Z910,Z910⟩,⟨(R u100 Z1751 100),(R Z6094 u116 116),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z7775,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z305 7),Z5019,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),Z5602,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6338,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u126 Z3204 126)⟩,⟨⟨Z485,(R Z5273 u117 117),Z485,Z485⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5754 u43 43) u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),Z6524,(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173)⟩,Z3524⟩,⟨⟨(R u77 (R u71 Z742 71) 77),Z5377,(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨(R u63 Z1563 63),(R Z5843 u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2612 u116 116),(R Z6795 u68 68),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4329⟩⟩,⟨⟨⟨Z35,(R (R Z4928 u43 43) u107 107),Z35,Z35⟩,⟨(R u84 Z998 84),Z5492,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u100 Z1797 100),Z6136,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z329 71),Z5045,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R (R Z5623 u43 43) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 Z2070 104),Z6390,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u76 Z582 76),Z5295,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1376,(R Z5775 u117 117),Z1376,Z1376⟩,⟨(R u126 Z2393 126),(R (R Z6564 u28 28) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3663⟩,⟨⟨Z788,Z5395,Z788,Z788⟩,⟨(R Z1605 u127 127),(R Z5958 u68 68),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2661 u116 116),Z6893,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4434 u43 43) u107 107)⟩⟩,⟨⟨⟨Z88,Z4950,Z88,Z88⟩,⟨Z1046,Z5516,Z1046,Z1046⟩,⟨Z1908,Z6190,Z1908,Z1908⟩,Z3018⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5208,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u84 Z1219 84),Z5644,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2128 121),Z6428,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3372⟩,⟨⟨(R u77 Z641 77),Z5322,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R u76 Z1426 76),(R (R Z5797 u43 43) u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6618,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,Z4063⟩,⟨⟨(R u1 Z825 1),Z5421,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1656 u94 94),(R Z6002 u68 68),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7001,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4547⟩⟩,⟨⟨⟨Z247,Z4976,Z247,Z247⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5560,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1960,Z6296,Z1960,Z1960⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z460,(R (R Z5238 u43 43) u107 107),Z460,Z460⟩,⟨(R u57 Z1248 57),(R (R Z5722 u43 43) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,Z6484,Z2242,Z2242⟩,Z3470⟩,⟨⟨(R u77 Z683 77),Z5346,(R u77 Z683 77),(R u77 Z683 77)⟩,⟨Z1458,(R Z5819 u117 117),Z1458,Z1458⟩,⟨(R u121 Z2547 121),Z6670,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4239 u117 117)⟩,⟨⟨(R Z887 u20 20),Z5441,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1712,Z6048,Z1712,Z1712⟩,⟨(R u63 Z2840 63),Z7601,(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R (R Z4603 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4682,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z938 u20 20),(R (R Z5476 u43 43) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1755,Z6104,Z1755,Z1755⟩,⟨(R Z2926 u116 116),Z7781,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z5025 u43 43) u107 107) u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1146 7),Z5610,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),Z6348,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u63 Z3228 63)⟩,⟨⟨(R Z514 u12 12),(R (R Z5278 u43 43) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1338,(R (R Z5758 u43 43) u107 107),Z1338,Z1338⟩,⟨(R u77 Z2330 77),Z6532,(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3548⟩,⟨⟨(R u71 Z749 71),(R (R Z5382 u43 43) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1580,(R Z5848 u117 117),Z1580,Z1580⟩,⟨Z2620,(R Z6820 u68 68),Z2620,Z2620⟩,Z4343⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4933 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5497,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6148,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5054,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1197,(R Z5628 u117 117),Z1197,Z1197⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6398,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,Z3319⟩,⟨⟨(R u76 Z591 76),Z5300,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1387,Z5780,Z1387,Z1387⟩,⟨(R u63 Z2404 63),Z6574,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3795⟩,⟨⟨(R u76 Z796 76),Z5400,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5970 u68 68),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2665,Z6898,Z2665,Z2665⟩,Z4442⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4956,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1060,Z5540,Z1060,Z1060⟩,⟨(R (R Z1922 u69 69) u117 117),Z6198,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u1 Z396 1),Z5214,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1223,Z5650,Z1223,Z1223⟩,⟨Z2145,(R Z6442 u116 116),Z2145,Z2145⟩,Z3382⟩,⟨⟨(R u77 (R Z649 u69 69) 77),Z5329,(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨(R u76 Z1430 76),(R (R Z5802 u43 43) u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u104 Z2495 104),Z6630,(R u104 Z2495 104),(R u104 Z2495 104)⟩,(R (R Z4087 u43 43) u107 107)⟩,⟨⟨(R u65 Z847 65),Z5425,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),(R Z6014 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2812 126),Z7024,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4566⟩⟩,⟨⟨⟨Z269,Z4984,Z269,Z269⟩,⟨Z1105,(R Z5568 u117 117),Z1105,Z1105⟩,⟨Z1969,Z6304,Z1969,Z1969⟩,(R Z3119 u116 116)⟩,⟨⟨(R u76 Z470 76),(R Z5243 u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1270 121),Z5732,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2280,Z6492,Z2280,Z2280⟩,Z3488⟩,⟨⟨(R Z704 u94 94),Z5350,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R Z5824 u117 117),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157)⟩,⟨Z2564,Z6698,Z2564,Z2564⟩,Z4262⟩,⟨⟨Z895,Z5458,Z895,Z895⟩,⟨Z1732,Z6058,Z1732,Z1732⟩,⟨Z2857,(R Z7643 u28 28),Z2857,Z2857⟩,(R (R Z4613 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4639,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z903 84),(R (R Z5464 u43 43) u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1740 100),Z6068,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2875 u117 117) u127 127),Z7702,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z292,Z5006,Z292,Z292⟩,⟨(R Z1126 u94 94),Z5579,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1993 7),Z6314,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u76 Z478 76),Z5263,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1279 121),Z5740,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u100 Z2285 100),Z6502,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3501⟩,⟨⟨(R u7 Z722 7),Z5368,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1495 u94 94),(R Z5832 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6713 u68 68),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4291⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4714 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z947 84),(R Z5484 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1787 u36 36) u43 43),Z6120,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z317 7),Z5036,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),Z5615,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z2059 104),Z6368,(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u76 Z525 76),Z5285,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5765,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u126 Z2380 126),(R Z6544 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3633⟩,⟨⟨Z774,(R (R Z5387 u43 43) u107 107),Z774,Z774⟩,⟨Z1590,Z5860,Z1590,Z1590⟩,⟨Z2652,Z6886,Z2652,Z2652⟩,(R (R Z4387 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4942,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R Z5504 u117 117),Z1023,Z1023⟩,⟨Z1877,Z6174,Z1877,Z1877⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z339 7),(R (R Z5199 u43 43) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1207 u20 20),(R Z5634 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2091 57),Z6408,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3326⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z5308 u117 117),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1392,(R (R Z5789 u43 43) u107 107),Z1392,Z1392⟩,⟨(R Z2451 u127 127),Z6592,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3825⟩,⟨⟨(R u76 Z801 76),Z5406,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1640,(R Z5986 u68 68),Z1640,Z1640⟩,⟨(R (R Z2689 u20 20) u36 36),Z6973,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z4462⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4962 u117 117),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5548,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6212,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z5219,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1228,(R Z5713 u117 117),Z1228,Z1228⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6454 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3413⟩,⟨⟨(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R Z5336 u117 117),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1435 84),(R (R Z5808 u43 43) u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2509 57),(R Z6646 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4111⟩,⟨⟨Z859,Z5433,Z859,Z859⟩,⟨(R u65 Z1695 65),(R Z6028 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2821 u117 117),Z7519,(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4658 u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z907,Z5468,Z907,Z907⟩,⟨Z1746,Z6078,Z1746,Z1746⟩,⟨Z2885,(R Z7756 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R Z296 u69 69),Z5016,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1132 7),Z5598,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6324,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u76 Z482 76),Z5270,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5748 u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2295,Z6512,Z2295,Z2295⟩,Z3517⟩,⟨⟨(R u71 Z736 71),(R (R Z5373 u43 43) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1558,(R Z5839 u117 117),Z1558,Z1558⟩,⟨(R Z2608 u116 116),(R Z6720 u68 68),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4306⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4924,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,Z5489,Z958,Z958⟩,⟨(R Z1791 u43 43),(R Z6130 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u121 Z2950 121)⟩,⟨⟨(R u71 Z322 71),Z5042,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R (R Z5620 u43 43) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6378,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u76 Z576 76),Z5290,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1372,Z5771,Z1372,Z1372⟩,⟨(R u126 Z2388 126),(R Z6558 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3647⟩,⟨⟨Z782,Z5392,Z782,Z782⟩,⟨(R Z1602 u127 127),(R Z5869 u117 117),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2658,Z6890,Z2658,Z2658⟩,Z4413⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4947,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,Z5513,Z1032,Z1032⟩,⟨Z1898,Z6184,Z1898,Z1898⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z363 71),(R Z5204 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1213 84),Z5640,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2117 121),Z6418,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3355⟩,⟨⟨(R u77 Z632 77),(R (R Z5318 u43 43) u107 107),(R u77 Z632 77),(R u77 Z632 77)⟩,⟨(R u76 Z1423 76),(R (R Z5793 u43 43) u107 107),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2461,Z6600,Z2461,Z2461⟩,Z4055⟩,⟨⟨(R u1 Z814 1),(R Z5412 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1653 u94 94),(R Z5994 u68 68),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2735,Z6986,Z2735,Z2735⟩,Z4543⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4972,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R (R Z5554 u43 43) u107 107),Z1082,Z1082⟩,⟨(R u104 Z1952 104),(R Z6228 u116 116),(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z450,Z5233,Z450,Z450⟩,⟨(R u57 Z1242 57),(R (R Z5718 u43 43) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2186,Z6468,Z2186,Z2186⟩,Z3427⟩,⟨⟨(R u77 Z679 77),Z5342,(R u77 Z679 77),(R u77 Z679 77)⟩,⟨(R u76 Z1439 76),(R (R Z5814 u43 43) u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2535 121),Z6662,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4226⟩,⟨⟨Z881,Z5437,Z881,Z881⟩,⟨(R u65 Z1703 65),Z6036,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2830 63),(R Z7588 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R (R Z4595 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4666,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z915,(R (R Z5473 u43 43) u107 107),Z915,Z915⟩,⟨(R u100 Z1752 100),(R Z6096 u116 116),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u104 Z2907 104),Z7776,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z5022 u43 43) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),(R Z5604 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),Z6340,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3205 126)⟩,⟨⟨Z486,Z5274,Z486,Z486⟩,⟨Z1328,(R (R Z5755 u43 43) u107 107),Z1328,Z1328⟩,⟨(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),(R Z6526 u116 116),(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173)⟩,Z3545⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R Z5378 u117 117),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨(R u63 Z1566 63),Z5844,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2613,(R Z6797 u68 68),Z2613,Z2613⟩,Z4331⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4930,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1001 84),Z5494,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1817 u107 107),Z6138,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u71 Z330 71),Z5048,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,Z5625,Z1182,Z1182⟩,⟨(R u104 Z2071 104),Z6392,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u76 Z584 76),Z5296,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1381,Z5776,Z1381,Z1381⟩,⟨(R u126 Z2394 126),(R Z6566 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3729⟩,⟨⟨(R u76 Z790 76),Z5397,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1606,(R Z5960 u68 68),Z1606,Z1606⟩,⟨(R Z2662 u116 116),Z6894,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4435 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4952,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,(R Z5517 u117 117),Z1049,Z1049⟩,⟨(R Z1919 u69 69),Z6192,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5211,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u84 Z1220 84),Z5645,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2131 u107 107),Z6434,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3373⟩,⟨⟨(R u77 Z644 77),(R Z5323 u117 117),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1427,(R (R (R Z5798 u43 43) u107 107) u117 117),Z1427,Z1427⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6620,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,Z4071⟩,⟨⟨(R u65 Z840 65),(R (R Z5422 u43 43) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1658 u94 94),(R Z6004 u68 68),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7002,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R (R Z4554 u43 43) u107 107)⟩⟩,⟨⟨⟨Z265,Z4977,Z265,Z265⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5562 u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z1961 104),Z6298,(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z3103⟩,⟨⟨(R Z461 u12 12),Z5239,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1254 57),(R (R Z5723 u43 43) u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2254,(R Z6486 u116 116),Z2254,Z2254⟩,Z3471⟩,⟨⟨(R u77 Z685 77),Z5347,(R u77 Z685 77),(R u77 Z685 77)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5820,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2548 121),Z6672,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4245⟩,⟨⟨(R u84 Z891 84),Z5454,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1718,Z6050,Z1718,Z1718⟩,⟨(R u63 Z2842 63),Z7602,(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R (R (R Z4606 u43 43) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4683,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5477 u43 43) u107 107) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1757,Z6110,Z1757,Z1757⟩,⟨(R u57 Z2939 57),(R Z7792 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z313 7),(R (R Z5026 u43 43) u107 107),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u7 Z1148 7),Z5611,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),Z6356,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u63 Z3230 63)⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R Z5279 u43 43) u107 107),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R Z1339 u94 94),(R (R Z5759 u43 43) u107 107),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u77 Z2336 77),(R Z6534 u28 28),(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3550⟩,⟨⟨(R u71 Z751 71),(R (R Z5383 u43 43) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1581,Z5850,Z1581,Z1581⟩,⟨Z2621,(R (R Z6839 u28 28) u68 68),Z2621,Z2621⟩,Z4349⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4934,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),(R Z5499 u117 117),(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),Z6158,(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,(R u121 Z2958 121)⟩,⟨⟨Z334,Z5193,Z334,Z334⟩,⟨Z1198,Z5629,Z1198,Z1198⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6400,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,Z3320⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z5301,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1388,Z5781,Z1388,Z1388⟩,⟨(R u63 Z2409 63),Z6576,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3799⟩,⟨⟨(R u76 Z797 76),Z5401,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5972 u68 68),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2667,(R Z6899 u116 116),Z2667,Z2667⟩,Z4443⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4957 u43 43) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1070 u69 69),(R (R Z5542 u43 43) u107 107),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6200,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u65 Z415 65),Z5215,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1224,(R (R Z5708 u43 43) u107 107),Z1224,Z1224⟩,⟨Z2151,(R Z6444 u116 116),Z2151,Z2151⟩,Z3384⟩,⟨⟨(R u77 (R Z650 u69 69) 77),Z5330,(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨(R u84 Z1431 84),(R (R (R Z5803 u43 43) u107 107) u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2499,Z6632,Z2499,Z2499⟩,Z4091⟩,⟨⟨(R u65 Z849 65),Z5426,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),(R Z6018 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2813 126),Z7026,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4570⟩⟩,⟨⟨⟨Z270,Z4985,Z270,Z270⟩,⟨Z1108,Z5570,Z1108,Z1108⟩,⟨Z1975,Z6306,Z1975,Z1975⟩,Z3120⟩,⟨⟨Z472,Z5245,Z472,Z472⟩,⟨(R u121 Z1271 121),(R Z5734 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u76 Z2281 76),(R Z6494 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3489⟩,⟨⟨Z705,Z5363,Z705,Z705⟩,⟨Z1484,Z5825,Z1484,Z1484⟩,⟨Z2570,(R Z6702 u116 116),Z2570,Z2570⟩,(R (R Z4278 u43 43) u107 107)⟩,⟨⟨Z897,Z5459,Z897,Z897⟩,⟨(R Z1734 u36 36),Z6060,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2858,(R Z7651 u28 28),Z2858,Z2858⟩,(R (R Z4614 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4642,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z904 84),Z5465,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1741 100),Z6070,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2876 u127 127),(R Z7734 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z293,Z5007,Z293,Z293⟩,⟨(R Z1127 u94 94),(R Z5581 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1995 7),Z6316,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u76 Z479 76),Z5265,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1280 121),Z5741,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6506,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3503⟩,⟨⟨(R u7 Z723 7),(R Z5369 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1553,(R Z5833 u117 117),Z1553,Z1553⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6717 u68 68),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4298 u117 117)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4715 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z948 84),Z5485,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1788 u36 36),Z6122,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z319 71),(R Z5038 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),(R (R Z5617 u43 43) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6370,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R Z545 u107 107),Z5287,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5768,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u126 Z2382 126),(R Z6546 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3642⟩,⟨⟨Z778,(R (R Z5388 u43 43) u107 107),Z778,Z778⟩,⟨Z1591,(R Z5863 u117 117),Z1591,Z1591⟩,⟨Z2655,Z6887,Z2655,Z2655⟩,(R Z4405 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4943 u43 43) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1025,Z5506,Z1025,Z1025⟩,⟨Z1879,Z6176,Z1879,Z1879⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z340 7),Z5201,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1209 84),Z5636,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2093 57),(R Z6412 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3351⟩,⟨⟨(R u77 Z628 77),Z5310,(R u77 Z628 77),(R u77 Z628 77)⟩,⟨Z1393,(R (R Z5790 u43 43) u107 107),Z1393,Z1393⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6594 u116 116),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3854⟩,⟨⟨(R u76 Z803 76),(R Z5408 u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1641,(R Z5988 u68 68),Z1641,Z1641⟩,⟨(R (R Z2690 u20 20) u36 36),Z6976,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z4514⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4963,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1076,Z5549,Z1076,Z1076⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6222,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z5220,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1232,Z5714,Z1232,Z1232⟩,⟨Z2164,(R Z6456 u28 28),Z2164,Z2164⟩,Z3422⟩,⟨⟨(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),Z5337,(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R u76 Z1436 76),(R (R Z5809 u43 43) u107 107),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u57 Z2512 57),Z6650,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4114⟩,⟨⟨Z864,(R (R Z5434 u43 43) u107 107),Z864,Z864⟩,⟨(R u65 Z1698 65),Z6030,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2825,Z7531,Z2825,Z2825⟩,(R (R Z4590 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4659 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z908,(R Z5469 u117 117),Z908,Z908⟩,⟨(R u100 Z1749 100),Z6080,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z7763 u28 28),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z297 u69 69),(R Z5017 u117 117),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u7 Z1135 7),(R (R Z5599 u43 43) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6326,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u126 Z3201 126)⟩,⟨⟨Z483,Z5271,Z483,Z483⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5750,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2306,Z6518,Z2306,Z2306⟩,Z3519⟩,⟨⟨(R u71 Z739 71),Z5375,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u63 Z1560 63),Z5840,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2610 u116 116),(R (R Z6721 u28 28) u68 68),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4307⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4926,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,(R Z5490 u117 117),Z969,Z969⟩,⟨(R u100 Z1792 100),(R Z6132 u28 28),(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z327 71),(R Z5043 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5621 u43 43) u107 107) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6380,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u76 Z578 76),Z5292,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1373,Z5772,Z1373,Z1373⟩,⟨(R u126 Z2390 126),(R Z6560 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3649⟩,⟨⟨(R Z783 u12 12),(R Z5393 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1603 u127 127),(R Z5954 u68 68),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2659,(R Z6891 u28 28),Z2659,Z2659⟩,Z4414⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4948 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1038,Z5514,Z1038,Z1038⟩,⟨Z1899,Z6186,Z1899,Z1899⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5205,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u84 Z1215 84),Z5641,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2119 121),Z6422,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3357⟩,⟨⟨(R u77 Z635 77),Z5320,(R u77 Z635 77),(R u77 Z635 77)⟩,⟨Z1424,(R (R Z5794 u43 43) u107 107),Z1424,Z1424⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6602,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z4059⟩,⟨⟨(R u1 Z817 1),(R Z5413 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1654 u94 94),(R Z5996 u68 68),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2738,(R Z6992 u28 28),Z2738,Z2738⟩,Z4545⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4973,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R (R Z5556 u43 43) u107 107),Z1088,Z1088⟩,⟨(R u104 Z1954 104),Z6232,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z457,Z5236,Z457,Z457⟩,⟨(R u57 Z1244 57),(R (R Z5719 u43 43) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2187,Z6472,Z2187,Z2187⟩,Z3428⟩,⟨⟨(R u77 Z680 77),(R (R Z5343 u43 43) u107 107),(R u77 Z680 77),(R u77 Z680 77)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5817,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u121 Z2541 121),Z6664,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4227⟩,⟨⟨Z882,Z5438,Z882,Z882⟩,⟨(R u65 Z1704 65),Z6044,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2836 63),(R Z7594 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4598 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4678 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,(R (R Z5474 u43 43) u107 107),Z917,Z917⟩,⟨(R u100 Z1753 100),Z6098,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u104 Z2912 104),Z7778,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z5023 u43 43) u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),Z5606,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),(R Z6342 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3207 126)⟩,⟨⟨Z491,Z5275,Z491,Z491⟩,⟨(R Z1336 u94 94),(R (R Z5756 u43 43) u107 107),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R Z6528 u116 116),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173)⟩,Z3546⟩,⟨⟨(R u77 (R u71 Z746 71) 77),Z5379,(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R u63 Z1571 63),Z5845,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2617,(R Z6803 u68 68),Z2617,Z2617⟩,(R (R Z4334 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4931,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1007 84),(R Z5495 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6142,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z331 71),Z5049,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1184,Z5626,Z1184,Z1184⟩,⟨(R u104 Z2072 104),(R Z6394 u116 116),(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3317⟩,⟨⟨(R u76 Z585 76),Z5298,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1384,Z5777,Z1384,Z1384⟩,⟨Z2396,(R Z6568 u28 28),Z2396,Z2396⟩,Z3756⟩,⟨⟨(R u76 Z791 76),Z5398,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1614,(R Z5962 u68 68),Z1614,Z1614⟩,⟨(R Z2663 u116 116),Z6895,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4437⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4953,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1051,Z5519,Z1051,Z1051⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6194 u28 28),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u57 Z3020 57)⟩,⟨⟨Z387,Z5212,Z387,Z387⟩,⟨(R u84 Z1221 84),(R Z5647 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2136,Z6438,Z2136,Z2136⟩,Z3375⟩,⟨⟨(R u77 (R Z646 u69 69) 77),Z5324,(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5799 u43 43) u107 107),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u104 Z2485 104),(R Z6622 u116 116),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z4079⟩,⟨⟨(R u65 Z843 65),Z5423,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,(R Z6006 u68 68),Z1659,Z1659⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7003,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R (R Z4555 u43 43) u107 107)⟩⟩,⟨⟨⟨Z267,Z4981,Z267,Z267⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5566,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z1962 104),Z6300,(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3116⟩,⟨⟨(R u76 Z467 76),Z5240,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1265 121),Z5727,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u43 43),(R Z6488 u116 116),(R (R (R Z2264 u12 12) u36 36) u43 43),(R (R (R Z2264 u12 12) u36 36) u43 43)⟩,Z3472⟩,⟨⟨(R u77 Z687 77),(R Z5348 u117 117),(R u77 Z687 77),(R u77 Z687 77)⟩,⟨(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),Z5821,(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R Z2556 u117 117),Z6690,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4246⟩,⟨⟨(R u84 Z892 84),(R (R Z5455 u43 43) u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1729,Z6052,Z1729,Z1729⟩,⟨(R u63 Z2843 63),(R Z7603 u116 116),(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R (R (R Z4607 u43 43) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4687,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z942 u20 20),(R (R Z5478 u43 43) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1758,Z6112,Z1758,Z1758⟩,⟨(R u57 Z2940 57),(R Z7796 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z5027 u43 43) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),Z5612,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z6358,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u63 Z3231 63)⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R Z5280 u43 43) u107 107),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R Z1340 u94 94),Z5762,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u77 Z2339 77),(R Z6536 u28 28),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3609⟩,⟨⟨Z758,(R (R Z5384 u43 43) u107 107),Z758,Z758⟩,⟨Z1582,(R Z5853 u117 117),Z1582,Z1582⟩,⟨Z2623,(R Z6853 u68 68),Z2623,Z2623⟩,Z4362⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4935,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z5500,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1871,(R Z6162 u116 116),Z1871,Z1871⟩,(R u121 Z2959 121)⟩,⟨⟨(R u7 Z335 7),Z5195,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1202,Z5630,Z1202,Z1202⟩,⟨(R u104 Z2080 104),Z6402,(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3322⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z5303 u117 117),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1389,(R Z5783 u117 117),Z1389,Z1389⟩,⟨(R u63 Z2411 63),Z6580,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3800⟩,⟨⟨Z798,Z5403,Z798,Z798⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5974 u68 68),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2668,Z6900,Z2668,Z2668⟩,Z4447⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4959,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5544,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1924,Z6202,Z1924,Z1924⟩,(R u57 Z3033 57)⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z5216,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u84 Z1225 84),Z5710,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6446,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3385⟩,⟨⟨(R u77 (R Z651 u69 69) 77),Z5333,(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨(R u76 Z1432 76),(R (R Z5804 u43 43) u107 107),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u104 Z2500 104),Z6638,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z4095⟩,⟨⟨(R u65 Z851 65),(R Z5427 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),(R Z6020 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2815 126),Z7078,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4574 u117 117)⟩⟩,⟨⟨⟨Z287,(R Z4987 u117 117),Z287,Z287⟩,⟨Z1114,(R Z5573 u117 117),Z1114,Z1114⟩,⟨Z1977,Z6308,Z1977,Z1977⟩,(R Z3121 u116 116)⟩,⟨⟨Z473,(R (R Z5259 u43 43) u107 107),Z473,Z473⟩,⟨(R u121 Z1274 121),Z5736,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u100 Z2282 100),(R Z6496 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3491⟩,⟨⟨(R u7 Z710 7),(R (R Z5364 u43 43) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u77 Z1485 77),Z5826,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2576,Z6706,Z2576,Z2576⟩,(R (R Z4279 u43 43) u107 107)⟩,⟨⟨Z899,(R Z5460 u117 117),Z899,Z899⟩,⟨(R Z1735 u36 36),(R Z6062 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7652,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R (R Z4615 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4650,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z905 84),Z5466,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1743,Z6074,Z1743,Z1743⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7738 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z294 u69 69),Z5010,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1128 u94 94),(R Z5582 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1996 7),Z6318,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u76 Z480 76),Z5266,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1282,Z5744,Z1282,Z1282⟩,⟨(R u76 Z2287 76),Z6508,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3505⟩,⟨⟨(R u7 Z725 7),Z5370,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1554,Z5835,Z1554,Z1554⟩,⟨Z2605,(R Z6718 u68 68),Z2605,Z2605⟩,(R Z4299 u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4723,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z950 84),Z5486,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1789 u36 36) u43 43),Z6124,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u71 Z320 71),Z5039,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R (R Z5618 u43 43) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6374,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u76 Z573 76),(R Z5288 u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1365 u28 28) u155 155),Z5769,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u126 Z2384 126),(R Z6548 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3644⟩,⟨⟨(R Z779 u12 12),Z5390,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1600,(R Z5864 u117 117),Z1600,Z1600⟩,⟨Z2656,Z6888,Z2656,Z2656⟩,(R Z4406 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4945,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1027,Z5511,Z1027,Z1027⟩,⟨Z1885,Z6180,Z1885,Z1885⟩,(R u121 Z2964 121)⟩,⟨⟨(R u7 Z342 7),Z5202,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1210,Z5638,Z1210,Z1210⟩,⟨(R u57 Z2100 57),Z6414,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3352⟩,⟨⟨(R u77 Z629 77),Z5316,(R u77 Z629 77),(R u77 Z629 77)⟩,⟨Z1421,(R (R Z5791 u43 43) u107 107),Z1421,Z1421⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6596 u116 116),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3866⟩,⟨⟨Z808,Z5409,Z808,Z808⟩,⟨Z1649,(R (R Z5990 u28 28) u68 68),Z1649,Z1649⟩,⟨(R (R Z2691 u20 20) u36 36),Z6979,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z4531⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4964,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1077,(R (R Z5552 u43 43) u107 107),Z1077,Z1077⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6224,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,Z3071⟩,⟨⟨Z440,Z5222,Z440,Z440⟩,⟨Z1235,Z5715,Z1235,Z1235⟩,⟨Z2183,Z6458,Z2183,Z2183⟩,Z3424⟩,⟨⟨(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),Z5338,(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R (R Z5811 u43 43) u107 107) u117 117),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u57 Z2515 57),Z6652,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z4115⟩,⟨⟨Z869,Z5435,Z869,Z869⟩,⟨(R u65 Z1700 65),Z6032,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2826,Z7536,Z2826,Z2826⟩,(R (R Z4591 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4662,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z909,Z5470,Z909,Z909⟩,⟨(R u100 Z1750 100),Z6092,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z7766 u28 28) u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z304 7),Z5018,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),Z5601,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6328,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u126 Z3202 126)⟩,⟨⟨Z484,Z5272,Z484,Z484⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5753 u43 43) u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6522,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3521⟩,⟨⟨(R u71 Z740 71),Z5376,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u63 Z1562 63),Z5841,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2611,(R Z6794 u68 68),Z2611,Z2611⟩,Z4319⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4927,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z997 84),Z5491,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u100 Z1794 100),Z6134,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z328 71),Z5044,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R (R Z5622 u43 43) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6386,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u76 Z579 76),(R Z5294 u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1375,Z5774,Z1375,Z1375⟩,⟨(R u126 Z2391 126),(R (R Z6562 u28 28) u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3651⟩,⟨⟨(R u76 Z785 76),Z5394,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1604 u127 127),(R Z5956 u68 68),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2660 u116 116),Z6892,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4415⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4949,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1044,Z5515,Z1044,Z1044⟩,⟨Z1902,Z6188,Z1902,Z1902⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z368 71),Z5206,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1217,(R Z5643 u117 117),Z1217,Z1217⟩,⟨(R u121 Z2126 121),Z6424,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3359⟩,⟨⟨(R u77 Z637 77),Z5321,(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R u84 Z1425 84),(R (R Z5796 u43 43) u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6614,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4062⟩,⟨⟨(R u1 Z823 1),Z5415,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1655 u94 94),(R Z5998 u68 68),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7000 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4546⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4975 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5557 u43 43) u107 107),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1957,Z6294,Z1957,Z1957⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z459,Z5237,Z459,Z459⟩,⟨(R u57 Z1245 57),(R (R (R Z5721 u43 43) u107 107) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2188,Z6478,Z2188,Z2188⟩,Z3469⟩,⟨⟨(R u77 Z682 77),Z5345,(R u77 Z682 77),(R u77 Z682 77)⟩,⟨Z1447,Z5818,Z1447,Z1447⟩,⟨(R u121 Z2542 121),(R Z6666 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4233⟩,⟨⟨(R Z885 u20 20),(R Z5439 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1706,Z6046,Z1706,Z1706⟩,⟨(R u63 Z2839 63),Z7598,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R Z4602 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4679 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z935,(R (R Z5475 u43 43) u107 107),Z935,Z935⟩,⟨(R u100 Z1754 100),Z6100,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u104 Z2914 104),(R Z7780 u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z5024 u43 43) u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),(R (R Z5608 u43 43) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),(R Z6344 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z493,(R (R Z5277 u43 43) u107 107),Z493,Z493⟩,⟨(R Z1337 u94 94),(R (R (R Z5757 u43 43) u107 107) u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2326,Z6530,Z2326,Z2326⟩,Z3547⟩,⟨⟨(R u71 Z748 71),Z5380,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1574,(R Z5847 u117 117),Z1574,Z1574⟩,⟨Z2619,(R Z6818 u68 68),Z2619,Z2619⟩,Z4341⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4932,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z5496,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6146,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z332 71),(R Z5052 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1196,Z5627,Z1196,Z1196⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6396 u116 116),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,Z3318⟩,⟨⟨(R u76 Z588 76),(R Z5299 u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1385,(R Z5779 u117 117),Z1385,Z1385⟩,⟨Z2401,Z6570,Z2401,Z2401⟩,Z3794⟩,⟨⟨(R u76 Z795 76),(R Z5399 u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5964 u68 68),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2664 u116 116),Z6897,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4439⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4955,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,Z5535,Z1054,Z1054⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z6196 u28 28),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z5213 u43 43) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1222,(R Z5648 u117 117),Z1222,Z1222⟩,⟨Z2140,Z6440,Z2140,Z2140⟩,Z3376⟩,⟨⟨(R u77 (R Z647 u69 69) 77),Z5325,(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨(R u84 Z1429 84),(R (R Z5800 u43 43) u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u104 Z2489 104),Z6626,(R u104 Z2489 104),(R u104 Z2489 104)⟩,(R (R Z4086 u43 43) u107 107)⟩,⟨⟨(R u65 Z845 65),Z5424,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R Z6008 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2809 126),Z7008,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4561⟩⟩,⟨⟨⟨Z268,(R (R Z4982 u43 43) u107 107),Z268,Z268⟩,⟨Z1103,Z5567,Z1103,Z1103⟩,⟨(R u104 Z1963 104),Z6302,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R Z3118 u116 116)⟩,⟨⟨(R u76 Z469 76),Z5241,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1268 121),(R Z5728 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u100 Z2279 100),Z6490,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3473⟩,⟨⟨Z689,Z5349,Z689,Z689⟩,⟨(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),Z5823,(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157)⟩,⟨Z2560,(R Z6694 u116 116),Z2560,Z2560⟩,Z4247⟩,⟨⟨(R u84 Z894 84),Z5457,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1731,Z6056,Z1731,Z1731⟩,⟨Z2848,Z7604,Z2848,Z2848⟩,(R (R Z4610 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4710 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,(R (R Z5479 u43 43) u107 107),Z943,Z943⟩,⟨Z1763,Z6114,Z1763,Z1763⟩,⟨(R u57 Z2941 57),Z7850,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z315 7),Z5030,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),(R Z5613 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6360,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R Z519 u43 43),(R (R (R Z5281 u43 43) u107 107) u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1341,Z5763,Z1341,Z1341⟩,⟨Z2342,(R Z6538 u28 28),Z2342,Z2342⟩,Z3611⟩,⟨⟨Z761,(R (R Z5385 u43 43) u107 107),Z761,Z761⟩,⟨Z1584,Z5855,Z1584,Z1584⟩,⟨Z2632,(R Z6855 u68 68),Z2632,Z2632⟩,Z4371⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4937,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),Z5501,(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨Z1873,(R Z6164 u116 116),Z1873,Z1873⟩,(R u121 Z2960 121)⟩,⟨⟨(R u7 Z336 7),Z5197,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1203 u20 20),Z5632,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2083,Z6404,Z2083,Z2083⟩,Z3324⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z5305,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1390,(R Z5784 u117 117),Z1390,Z1390⟩,⟨(R (R Z2448 u107 107) u127 127),Z6586,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3823⟩,⟨⟨Z799,(R Z5404 u117 117),Z799,Z799⟩,⟨Z1637,(R Z5978 u68 68),Z1637,Z1637⟩,⟨Z2671,Z6940,Z2671,Z2671⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4960,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5545,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1931,Z6206,Z1931,Z1931⟩,(R u121 Z3046 121)⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z5217,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u84 Z1226 84),Z5711,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6448,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3386⟩,⟨⟨Z652,Z5334,Z652,Z652⟩,⟨Z1433,(R (R Z5805 u43 43) u107 107),Z1433,Z1433⟩,⟨Z2503,Z6642,Z2503,Z2503⟩,Z4099⟩,⟨⟨(R u65 Z854 65),Z5429,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),(R (R Z6022 u68 68) u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2816 126),(R Z7248 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4579⟩⟩,⟨⟨⟨Z290,Z4989,Z290,Z290⟩,⟨(R Z1123 u94 94),Z5575,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1990 7),(R Z6310 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z3123 u116 116)⟩,⟨⟨Z476,Z5261,Z476,Z476⟩,⟨(R u121 Z1276 121),Z5738,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6498,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3498⟩,⟨⟨(R u7 Z713 7),Z5366,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u77 Z1487 77),(R Z5828 u117 117),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6708,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4286⟩,⟨⟨(R u84 Z901 84),Z5461,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1738 u36 36),(R Z6064 u28 28),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R Z2873 u117 117) u127 127),Z7653,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4622⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29751 ok29751)
